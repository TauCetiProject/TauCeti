/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Absolute real projections on the unit circle

`Complex.angularProfile z` is the continuous function `u ↦ |(u * z).re|`.
Its supremum norm is `‖z‖`, and it depends contractively on `z`. This places
angular projection averages in the real Banach space `C(Circle, ℝ)`.
-/

public noncomputable section

namespace Complex

/-- The absolute real projections of a complex number, indexed by unit rotations. -/
def angularProfile (z : ℂ) : C(Circle, ℝ) :=
  ⟨fun u ↦ |((u : ℂ) * z).re|, by fun_prop⟩

/-- Evaluation of the angular profile at a unit rotation. -/
@[simp]
theorem angularProfile_apply (z : ℂ) (u : Circle) :
    angularProfile z u = |((u : ℂ) * z).re| := (rfl)

/-- The largest absolute real projection of a complex number is its modulus. -/
@[simp]
theorem norm_angularProfile (z : ℂ) : ‖angularProfile z‖ = ‖z‖ := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun u ↦ ?_
    simpa using (Complex.abs_re_le_norm ((u : ℂ) * z)).trans_eq
      (by simp : ‖(u : ℂ) * z‖ = ‖z‖)
  · have h := (angularProfile z).norm_coe_le_norm (Circle.exp (-z.arg))
    simpa only [angularProfile_apply, Circle.exp_neg_arg_mul_self, Complex.ofReal_re,
      Real.norm_eq_abs, abs_abs, abs_norm] using h

/-- Absolute projection profiles depend contractively on the complex number. -/
theorem lipschitzWith_angularProfile : LipschitzWith 1 angularProfile := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [dist_eq_norm, NNReal.coe_one, one_mul]
  refine (ContinuousMap.norm_le _ (dist_nonneg : 0 ≤ dist z w)).2 fun u ↦ ?_
  calc
    ‖(angularProfile z - angularProfile w) u‖
        ≤ |((u : ℂ) * z).re - ((u : ℂ) * w).re| := by
      simpa only [sub_apply, angularProfile_apply, Real.norm_eq_abs] using
        abs_abs_sub_abs_le_abs_sub (((u : ℂ) * z).re) (((u : ℂ) * w).re)
    _ ≤ ‖(u : ℂ) * (z - w)‖ := by
      simpa only [mul_sub, Complex.sub_re] using
        Complex.abs_re_le_norm ((u : ℂ) * (z - w))
    _ = dist z w := by simp [dist_eq_norm]

end Complex
