/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Norm
import TauCeti.Analysis.Complex.SlitPlane

/-!
# The factor `1 - z / w` on a disc with `w` on its boundary

On the closed disc `|z| ≤ |w|` the factor `1 - z / w` has positive real part except at `z = w`. In
particular it lies in the slit plane, so its principal powers are analytic there.

## Main results

* `Complex.re_one_sub_div_pos`: `0 < Re (1 - z / w)` for `|z| ≤ |w|`, `z ≠ w`.
-/

public section

namespace Complex

/-- If `|z| ≤ |w|` and `z ≠ w`, then `1 - z / w` has positive real part. -/
theorem re_one_sub_div_pos {w z : ℂ} (hz : ‖z‖ ≤ ‖w‖) (hzw : z ≠ w) : 0 < (1 - z / w).re := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · exact re_one_sub_pos (by rw [norm_div]; exact div_le_one_of_le₀ hz (norm_nonneg w))
      fun h ↦ hzw ((div_eq_one_iff_eq hw).1 h)

end Complex
