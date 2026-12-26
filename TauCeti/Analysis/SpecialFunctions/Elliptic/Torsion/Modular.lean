/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Isogeny
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic

/-!
# Modular substitutions on division points

For `τ ∈ ℍ` and `N ≥ 1`, let `F_τ` be the column of points on the Weierstrass curve
represented by `τ/N` and `1/N`. In the coordinates of `PeriodPair.torsionEquivCoordinates`,
an integer row `y = (m, n)` represents the point `y F_τ` of argument `(mτ + n)/N`.

For `γ ∈ SL(2, ℤ)` with bottom row `(c, d)`, the classical left action sends the frame
`γ F_τ` to `F_(γτ)` by dividing each argument by `cτ + d`.
`UpperHalfPlane.toPointHom_scalarIsogeny_torsionEquivCoordinates_symm` gives this
identity on each fibre for every linear combination `y (γ F_τ) = (y γ) F_τ`.
-/

public section

open Matrix PeriodPair
open scoped MatrixGroups UpperHalfPlane

namespace UpperHalfPlane

/-- For `τ ∈ ℍ` and `γ ∈ SL(2, ℤ)` with bottom row `(c, d)`, the scalar isogeny with
multiplier `(cτ + d)⁻¹` sends the division point with coordinates `y γ` at `τ` to the
one with coordinates `y` at `γ τ`. The row product is taken over `ℤ` before reduction
modulo the positive level `N`. -/
@[simp↓]
theorem toPointHom_scalarIsogeny_torsionEquivCoordinates_symm
    (τ : ℍ) (γ : SL(2, ℤ)) (N : ℕ) [NeZero N] (y : Fin 2 → ℤ) :
    (scalarIsogeny (L := τ.periodPair) (L' := (γ • τ).periodPair)
      (Units.mk0 _ (denom_ne_zero γ τ))⁻¹
      (fun z hz ↦ by rwa [lattice_periodPair_smul, mul_mem_lattice_smul_iff])).toPointHom
        ((τ.periodPair.torsionEquivCoordinates N).symm
          ![(y ᵥ* γ) (0 : Fin 2), (y ᵥ* γ) (1 : Fin 2)]) =
      (((γ • τ).periodPair.torsionEquivCoordinates N).symm ![y 0, y 1] :
        (γ • τ).periodPair.weierstrassCurve.toAffine.Point) := by
  simp only [torsionEquivCoordinates_symm_intCast, coe_torsionEquivLatticeQuotient_symm_mk,
    Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul, latticeBasis_zero,
    latticeBasis_one, periodPair_ω₁, periodPair_ω₂, mul_one]
  rw [toPointHom_scalarIsogeny, scalarPointHom_weierstrassPoint]
  apply congrArg (γ • τ).periodPair.weierstrassPoint
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, mul_div_assoc', inv_mul_eq_div]
  exact congrArg (fun z : ℂ ↦ z / N) (intCast_mul_smul_add_intCast γ τ y).symm

end UpperHalfPlane
