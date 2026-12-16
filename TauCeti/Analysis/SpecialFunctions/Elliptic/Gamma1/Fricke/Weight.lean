/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Weight
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Fricke.Marking

/-!
# The Fricke weight factor on the Weil-marked quotient

For `N ≥ 1`, `z ∈ ℍ` and an integer weight `k`, `UpperHalfPlane.apply_quotientWeilMarked`
evaluates a weight-`k` rule `s` on the Weil-marked quotient of `(E_z, 1/N)`. The result is
`(-z)^(-k)` times its value on `(E_w, 1/N)` for `w = -1/(Nz)`. Over `ℂ` we record the
multiplicative marking by its value at `exp(2πi/N)`.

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
        (z.frickeVariableChange_smul_weierstrassCurve N)).comp
      (z.quotientIsogeny N)).pullbackDifferential
        (invariantDifferential (frickeGL ℝ N • z).periodPair.weierstrassCurve.toAffine) =
      (-(z : ℂ)⁻¹) • invariantDifferential z.periodPair.weierstrassCurve.toAffine := by
  simp [pullbackDifferential_variableChangeIsogeny_invariantDifferential]

variable {N} in
/-- A weight-`k` rule on the Weil-marked quotient of `(E_z, 1/N)` takes `(-z)^(-k)` times
its value on `(E_{-1/(Nz)}, 1/N)`. With `W_N^*` defined by quotient-isogeny pullback,
this reads `(W_N^*s)^an(z) = (-z)^(-k) s^an(-1/(Nz))`. The operator is not defined here. -/
theorem apply_quotientWeilMarked {k : ℤ} {s : exactOrder ℂ N → ℂ} (hs : HasWeight k s) :
    s (z.quotientWeilMarked N) = (-(z : ℂ)) ^ (-k) *
      s ⟨(frickeGL ℝ N • z).pointedWeierstrassCurve N,
        (frickeGL ℝ N • z).pointedWeierstrassCurve_mem_exactOrder⟩ := by
  rw [eq_inv_smul_iff.mpr (z.frickeVariableChange_smul_quotientWeilMarked N), hs.apply_smul]
  simp [WeierstrassCurve.VariableChange.inv_def]

end UpperHalfPlane
