/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Weight
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Fricke.Marking
import TauCeti.NumberTheory.ModularForms.Basic

/-!
# The Fricke weight factor on the quotient with its multiplicative marking

For `N ≥ 1`, `z ∈ ℍ` and an integer weight `k`, `UpperHalfPlane.apply_quotientMarkingExactOrder`
evaluates a weight-`k` rule `s` on the quotient of `(E_z, 1/N)` with its multiplicative marking
evaluated at `exp(2πi/N)`. The result is `(-z)^(-k)` times its value on `(E_w, 1/N)`
for `w = -1/(Nz)`.

Let `f(τ)` be the value of `s` on `(E_τ, 1/N)`. The Fricke matrix has determinant `N`
and denominator `Nz`, so its unnormalized weight-`k` slash sends `f` to
`z ↦ N⁻¹ z^(-k) f(-1/(Nz))`. Thus
`UpperHalfPlane.apply_quotientMarkingExactOrder_eq_mul_slash_frickeGL` expresses the quotient
value as `(-1)^k N` times this slash at `z`.

The quotient isogeny pulls the quotient's invariant differential back to `du`.
The composite with the marked comparison to `E_w` pulls the standard differential
back to `-z⁻¹ du`. Thus, if `W_N^*` is defined by quotient-isogeny pullback and
`s^an` denotes evaluation on the standard marked model, the formula reads
`(W_N^*s)^an(z) = (-z)^(-k) s^an(w)`. This file does not define that operator.

## References

* M. Fütterer, *Motivic p-adic L-functions for families of modular forms*, doctoral thesis,
  Heidelberg, 2018, Chapter II §3.4, pp. 95–96, for the quotient-isogeny construction of `W_N`.
* The sign convention follows the unpublished note
  *The quotient isogeny between point and multiplicative level structures* (2026).
-/

public section

open TauCeti TauCeti.Isogeny TauCeti.PointedWeierstrassCurve WeierstrassCurve.Affine

namespace UpperHalfPlane

variable (N : ℕ) [NeZero N] (z : ℍ)

/-- The composite of the quotient and the marked change of variables pulls the standard
differential at `-1/(Nz)` back to `-z⁻¹ du`. -/
theorem pullbackDifferential_variableChangeIsogeny_comp_quotientIsogeny_invariantDifferential :
    ((variableChangeIsogeny z.frickeVariableChange
        (z.frickeVariableChange_smul_weierstrassCurve_quotientPeriodPair N)).comp
      (z.quotientIsogeny N)).pullbackDifferential
        (invariantDifferential (frickeGL ℝ N • z).periodPair.weierstrassCurve.toAffine) =
      (-(z : ℂ)⁻¹) • invariantDifferential z.periodPair.weierstrassCurve.toAffine := by
  simp [pullbackDifferential_variableChangeIsogeny_invariantDifferential]

variable {N} in
/-- On the quotient of `(E_z, 1/N)` with its multiplicative marking, a weight-`k` rule takes
`(-z)^(-k)` times its value on `(E_{-1/(Nz)}, 1/N)`. With `W_N^*` defined by quotient-isogeny
pullback, this reads `(W_N^*s)^an(z) = (-z)^(-k) s^an(-1/(Nz))`.
The operator is not defined here. -/
theorem apply_quotientMarkingExactOrder {k : ℤ} {s : exactOrder ℂ N → ℂ}
    (hs : TauCeti.WeierstrassCurve.HasWeight k s) :
    s (z.quotientMarkingExactOrder N) = (-(z : ℂ)) ^ (-k) *
      s ⟨(frickeGL ℝ N • z).pointedWeierstrassCurve N,
        (frickeGL ℝ N • z).pointedWeierstrassCurve_mem_exactOrder⟩ := by
  simpa only [Units.val_zpow_eq_zpow_val, val_frickeVariableChange_u, ← inv_neg, inv_zpow']
    using hs.apply_of_smul_eq (z.frickeVariableChange_smul_quotientMarkingExactOrder N)

open scoped ModularForm in
variable {N} in
/-- For `N ≥ 1` and `k ∈ ℤ`, the value of a weight-`k` rule on the quotient of `(E_z, 1/N)`
marked by the image of `exp(2πi/N)` under the multiplicative marking is `(-1)^k N` times
the unnormalized Fricke slash of `τ ↦ s(E_τ, 1/N)` at `z`. -/
theorem apply_quotientMarkingExactOrder_eq_mul_slash_frickeGL {k : ℤ} {s : exactOrder ℂ N → ℂ}
    (hs : TauCeti.WeierstrassCurve.HasWeight k s) :
    s (z.quotientMarkingExactOrder N) = (-1 : ℂ) ^ k * N *
      ((fun τ : ℍ ↦ s ⟨τ.pointedWeierstrassCurve N, τ.pointedWeierstrassCurve_mem_exactOrder⟩)
        ∣[k] frickeGL ℝ N) z := by
  rw [z.apply_quotientMarkingExactOrder hs, ModularForm.slash_apply_of_det_pos k
    (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact val_det_frickeGL_pos),
    abs_of_pos val_det_frickeGL_pos, val_det_frickeGL]
  rw [neg_eq_neg_one_mul (z : ℂ), mul_zpow, ← inv_zpow' (-1 : ℂ), inv_neg_one]
  simp only [denom, coe_frickeGL, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Complex.ofReal_zero, add_zero, Complex.ofReal_natCast, mul_zpow,
    zpow_sub_one₀ (NeZero.ne (N : ℂ)), zpow_neg]
  field_simp [NeZero.ne (N : ℂ)]

end UpperHalfPlane
