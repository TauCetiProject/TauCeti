/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Geometry.Euclidean.Circle
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Normed.MulAction

/-!
# Angular modes on the Euclidean plane

On the Euclidean plane, with `x` read as the complex number `x₀ + x₁ i`, the angular mode of order
`n` is the function `x ↦ (x / |x|) ^ n`. At the point of radius `r > 0` and angle `θ` it is the
Fourier monomial of order `n` at `θ`.

## Main statements

* `TauCeti.div_norm_smul_circleSphereHomeomorph_zpow`: the angular mode in polar coordinates.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- On the Euclidean plane, with `x` read as the complex number `x₀ + x₁ i`, the angular factor
`(x / |x|) ^ n` at the point of radius `r > 0` and angle `θ` is the Fourier monomial of order `n`
at `θ`. -/
theorem div_norm_smul_circleSphereHomeomorph_zpow (n : ℤ) {r : ℝ} (hr : 0 < r)
    (θ : AddCircle (2 * π)) :
    (((r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))) 0 +
        (r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))) 1 * I) /
        ‖r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))‖) ^ n =
      AddCircle.fourier n θ := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [← Complex.orthonormalBasisOneI_repr_symm_apply, norm_smul_of_mem_sphere hr.le,
    map_smul, coe_circleSphereHomeomorph, LinearIsometryEquiv.symm_apply_apply, real_smul,
    mul_div_cancel_left₀ _ hr']
  induction θ using QuotientAddGroup.induction_on with | H θ =>
  rw [AddCircle.fourier_coe_two_pi, mul_assoc, Complex.exp_intCast_mul]
  exact congrArg (· ^ n) ((congrArg _ (Real.Angle.toCircle_coe θ)).trans (Circle.coe_exp θ))

end TauCeti
