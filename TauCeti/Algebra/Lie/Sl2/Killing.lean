/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.CartanCriterion
public import TauCeti.Algebra.Lie.Killing.DualBasis
public import TauCeti.Algebra.Lie.GeneralLinear.Radical
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
public import TauCeti.Algebra.Lie.SpecialLinear.TraceForm
public import TauCeti.Algebra.Lie.Weights.InvariantForm

import TauCeti.Algebra.Lie.SpecialLinear.Killing

/-!
# The Killing form of `sl₂`

The Killing form of `sl (Fin 2) R` is four times the trace form of the standard representation, so
on the standard basis `e = E₀₁`, `f = E₁₀`, `h = E₀₀ - E₁₁` its nonzero values are `κ(e, f) = 4` and
`κ(h, h) = 8`. Over a field for which the Killing form is nondegenerate, the basis dual to
`(e, f, h)` is therefore `(f / 4, e / 4, h / 8)`; this fixes the normalization of the Casimir
element of `sl₂`. In characteristic zero the Killing form identifies `h`, on the diagonal Cartan,
with the weight `8`, so in the coordinate `t = λ(h)` the invariant form on weights is
`⟨s, t⟩ = s t / 8`.

## Main results

* `TauCeti.traceForm_slFinTwoBasis`: the values of the trace form on the standard basis.
* `TauCeti.killingForm_slFinTwo_apply`: `κ(x, y) = 4 tr(x y)`.
* `TauCeti.killingForm_slFinTwoBasis`: the values of the Killing form on the standard basis.
* `TauCeti.neZero_two_of_isKilling_slFinTwo`: a nondegenerate Killing form excludes characteristic
  two.
* `TauCeti.killingDualBasis_slFinTwoBasis`: the Killing-dual of the standard basis.
* `TauCeti.cartanEquivDual_slTwoCartanGenerator`: the Killing form identifies `h` with the
  weight `8`.
* `TauCeti.invForm_slTwoWeight`: the invariant form on weights is `⟨s, t⟩ = s t / 8`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §5.1.
-/

public section

open LieAlgebra LieModule

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRing

variable {R : Type*} [CommRing R]

/-- The trace form on the standard basis `(e, f, h)` of `sl₂`: `tr(e f) = tr(f e) = 1`,
`tr(h h) = 2`, and all other pairings vanish. -/
theorem traceForm_slFinTwoBasis (i j : Fin 3) :
    SpecialLinear.traceForm R (Fin 2) (slFinTwoBasis R i) (slFinTwoBasis R j) =
      ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2]] i j := by
  rw [SpecialLinear.traceForm_apply, slFinTwoBasis_apply, slFinTwoBasis_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The Killing form of `sl₂`** is four times the trace form of the standard representation. -/
theorem killingForm_slFinTwo_apply (x y : SpecialLinear.sl (Fin 2) R) :
    killingForm R (SpecialLinear.sl (Fin 2) R) x y = 4 * (x.val * y.val).trace := by
  rw [LieAlgebra.SpecialLinear.killingForm_apply, Fintype.card_fin]
  norm_num

/-- The Killing form on the standard basis `(e, f, h)` of `sl₂`: `κ(e, f) = κ(f, e) = 4`,
`κ(h, h) = 8`, and all other pairings vanish. -/
theorem killingForm_slFinTwoBasis (i j : Fin 3) :
    killingForm R (SpecialLinear.sl (Fin 2) R) (slFinTwoBasis R i) (slFinTwoBasis R j) =
      ![![0, 4, 0], ![4, 0, 0], ![0, 0, 8]] i j := by
  rw [killingForm_slFinTwo_apply, slFinTwoBasis_apply, slFinTwoBasis_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

end CommRing

section Field

variable {K : Type*} [Field K]

variable (K) in
/-- If the Killing form of `sl₂` over a field is nondegenerate, the characteristic is not two. -/
theorem neZero_two_of_isKilling_slFinTwo [IsKilling K (SpecialLinear.sl (Fin 2) K)] :
    NeZero (2 : K) := by
  refine ⟨fun h2 ↦ (slFinTwoBasis K).ne_zero 0 ?_⟩
  have h4 : (4 : K) = 0 := by linear_combination 2 * h2
  exact (LieAlgebra.IsKilling.killingForm_nondegenerate K _).1 _ fun y ↦ by
    rw [killingForm_slFinTwo_apply, h4, zero_mul]

/-- The Killing-dual of the standard basis `(e, f, h)` of `sl₂` is `(f / 4, e / 4, h / 8)`. -/
theorem killingDualBasis_slFinTwoBasis [IsKilling K (SpecialLinear.sl (Fin 2) K)] :
    ⇑(killingDualBasis (slFinTwoBasis K)) = ![(4 : K)⁻¹ • slFinTwoBasis K 1,
      (4 : K)⁻¹ • slFinTwoBasis K 0, (8 : K)⁻¹ • slFinTwoBasis K 2] := by
  have h2 := (neZero_two_of_isKilling_slFinTwo K).ne
  have h8 : (8 : K) ≠ 0 := by simpa using (show (2 : K) ^ 3 = 8 by norm_num) ▸ pow_ne_zero 3 h2
  have h4 : (4 : K) ≠ 0 := by grind
  have key (j : Fin 3) := LinearMap.BilinForm.sum_apply_smul_dualBasis
    (LieAlgebra.IsKilling.killingForm_nondegenerate K _) (slFinTwoBasis K) (slFinTwoBasis K j)
  simp only [Fin.sum_univ_three, killingForm_slFinTwoBasis] at key
  have h₀ := key 1
  have h₁ := key 0
  have h₂ := key 2
  simp only [Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val, zero_smul, zero_add, add_zero] at h₀ h₁ h₂
  funext i
  fin_cases i
  · simpa using (eq_inv_smul_iff₀ h4).mpr h₀
  · simpa using (eq_inv_smul_iff₀ h4).mpr h₁
  · simpa using (eq_inv_smul_iff₀ h8).mpr h₂

variable [CharZero K]

/-! ### The invariant form on the weights of the diagonal Cartan -/

/-- **The Killing form identifies `h` with the weight `8`**: `κ(h, x) = 8 · x₀₀` on the diagonal
Cartan, since `κ(h, h) = 8`. -/
theorem cartanEquivDual_slTwoCartanGenerator :
    IsKilling.cartanEquivDual (slTwoDiagonalCartan K) (slTwoCartanGenerator K) =
      slTwoWeight 8 := by
  refine dual_ext_slTwoCartanGenerator ?_
  rw [cartanEquivDual_apply_apply_eq_killingForm, coe_slTwoCartanGenerator, ← slFinTwoBasis_two,
    killingForm_slFinTwoBasis, slTwoWeight_slTwoCartanGenerator]
  simp

/-- **The invariant form on the weights of `sl₂`** is `⟨s, t⟩ = s t / 8` in the coordinate
`t = λ(h)`. In particular the simple root, the weight `2`, has `⟨α, α⟩ = 1/2`. -/
@[simp]
theorem invForm_slTwoWeight (s t : K) :
    invForm (slTwoWeight s) (slTwoWeight t) = s * t / 8 := by
  have hs : slTwoWeight s =
      (s / 8) • IsKilling.cartanEquivDual (slTwoDiagonalCartan K) (slTwoCartanGenerator K) := by
    rw [cartanEquivDual_slTwoCartanGenerator]
    refine dual_ext_slTwoCartanGenerator ?_
    simp
  rw [hs, map_smul, LinearMap.smul_apply, invForm_cartanEquivDual_left,
    slTwoWeight_slTwoCartanGenerator, smul_eq_mul]
  ring

end Field

end TauCeti
