import Target
import Tripod.Count

theorem wishpool_solution : wishpool_target_prop := by
  intro degree
  exact ordinaryCount_eq_source degree
