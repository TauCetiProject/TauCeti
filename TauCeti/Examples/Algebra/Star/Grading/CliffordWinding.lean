/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Grading.Clifford
public import TauCeti.Analysis.Fourier.Winding

/-!
# Winding numbers of the off-diagonal blocks of the `Cl₂` comparison cycles

In the matrix model of `Cl₂` in `M₂(ℂ)` (`TauCeti.Clifford₂`), graded by `diag(1, -1)`, let the
point `(s, t)` run once around the unit circle, `z = s + i t = exp (2 π i x)` for `x` in
`UnitAddCircle`. Under the pinned period reduction the two-suspension comparison cycle is
`s e₂ + t e₁`, whose even-to-odd block `t - i s = -i z` winds once positively around `0`; the
unswapped reduction gives `s e₁ + t e₂`, whose block `s - i t = conj z` has winding number `-1`
(OperatorKTheory K5.1, second Check). The block formulas are in
`TauCeti/Examples/Algebra/Star/Grading/Clifford.lean`; here they are read along the circle and the
winding numbers are computed with `ContinuousMap.windingNumber`.
-/

public section

noncomputable section

open Complex Matrix

namespace TauCeti.Clifford₂

/-- Along the unit circle, the even-to-odd block of `s e₂ + t e₁` is `-i z`. -/
example (x : UnitAddCircle) :
    (((AddCircle.fourier 1 x).re : ℂ) • e₂ + ((AddCircle.fourier 1 x).im : ℂ) • e₁) 1 0 =
      ((-I) • AddCircle.fourier 1 : C(UnitAddCircle, ℂ)) x := by
  have h (s t : ℂ) : (s • e₂ + t • e₁) 1 0 = t - I * s := by
    simp [e₁_def, e₂_def]
    ring
  rw [h, ContinuousMap.smul_apply, smul_eq_mul]
  conv_rhs => rw [← re_add_im (AddCircle.fourier 1 x)]
  linear_combination ((AddCircle.fourier 1 x).im : ℂ) * I_mul_I

/-- The block `-i z` of `s e₂ + t e₁` has winding number `1`. -/
example (h : ∀ x, ((-I) • AddCircle.fourier 1 : C(UnitAddCircle, ℂ)) x ≠ 0) :
    ((-I) • AddCircle.fourier 1 : C(UnitAddCircle, ℂ)).windingNumber h = 1 := by
  rw [ContinuousMap.windingNumber_smul (neg_ne_zero.2 I_ne_zero) _ (fourier_apply_ne_zero 1),
    ContinuousMap.windingNumber_fourier]

/-- Along the unit circle, the even-to-odd block of `s e₁ + t e₂` is `conj z = z⁻¹`, the Fourier
monomial of degree `-1`. -/
example (x : UnitAddCircle) :
    (((AddCircle.fourier 1 x).re : ℂ) • e₁ + ((AddCircle.fourier 1 x).im : ℂ) • e₂) 1 0 =
      AddCircle.fourier (-1) x := by
  have h (s t : ℂ) : (s • e₁ + t • e₂) 1 0 = s - t * I := by
    simp [e₁_def, e₂_def]
    ring
  rw [h, AddCircle.fourier_neg]
  conv_rhs => rw [← re_add_im (AddCircle.fourier 1 x)]
  rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
  ring

/-- The block `conj z` of `s e₁ + t e₂` has winding number `-1`. -/
example (h : ∀ x, (AddCircle.fourier (-1) : C(UnitAddCircle, ℂ)) x ≠ 0) :
    (AddCircle.fourier (-1) : C(UnitAddCircle, ℂ)).windingNumber h = -1 :=
  ContinuousMap.windingNumber_fourier (-1) h

end TauCeti.Clifford₂
