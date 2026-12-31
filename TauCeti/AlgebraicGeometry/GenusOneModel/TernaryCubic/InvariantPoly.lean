/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GenusOneModel.TernaryCubic.Invariants
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Scaling

/-!
# The invariants of a ternary cubic as polynomials in its coefficients

The invariants `c₄`, `c₆` and `Δ` of a ternary cubic are the values at its ten coefficients of three
polynomials `c₄Poly ℤ`, `c₆Poly ℤ` and `ΔPoly ℤ` in `ℤ[X₀, …, X₉]`, the invariants of the generic
ternary cubic. They are homogeneous of degrees `4`, `6` and `12`, and primitive. The polynomials are
defined over every commutative ring `R`, as the images of those over `ℤ`, and are homogeneous and
primitive there too.

## Main definitions

* `TauCeti.GenusOneModel.TernaryCubic.c₄Poly`, `TauCeti.GenusOneModel.TernaryCubic.c₆Poly`,
  `TauCeti.GenusOneModel.TernaryCubic.ΔPoly`: the invariants of the generic ternary cubic.

## Main results

* `TauCeti.GenusOneModel.TernaryCubic.aeval_c₄Poly`,
  `TauCeti.GenusOneModel.TernaryCubic.aeval_c₆Poly`,
  `TauCeti.GenusOneModel.TernaryCubic.aeval_ΔPoly`: their values are the invariants of a cubic.
* `TauCeti.GenusOneModel.TernaryCubic.isHomogeneous_c₄Poly`,
  `TauCeti.GenusOneModel.TernaryCubic.isHomogeneous_c₆Poly`,
  `TauCeti.GenusOneModel.TernaryCubic.isHomogeneous_ΔPoly`: they are homogeneous of degrees `4`,
  `6` and `12`.
* `TauCeti.GenusOneModel.TernaryCubic.isUnit_of_C_dvd_c₄Poly`,
  `TauCeti.GenusOneModel.TernaryCubic.isUnit_of_C_dvd_c₆Poly`,
  `TauCeti.GenusOneModel.TernaryCubic.isUnit_of_C_dvd_ΔPoly`: they are primitive.

## References

* T. Fisher, *The invariants of a genus one curve*, Proc. Lond. Math. Soc. (3) 97 (2008),
  753–782, Theorem 4.4 and §7.2.
-/

public section

open MvPolynomial

namespace TauCeti.GenusOneModel.TernaryCubic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The generic ternary cubic specialises to the cubic with coefficients `v`. -/
private theorem mapHomogeneousSubmodule_aeval_symm_X [Algebra R S] (v : Fin 10 → S) :
    mapHomogeneousSubmodule (aeval v : MvPolynomial (Fin 10) R →ₐ[R] S).toRingHom 3
      ((coeffEquiv _).symm X) = (coeffEquiv S).symm v := by
  rw [mapHomogeneousSubmodule_coeffEquiv_symm]
  exact congrArg _ (funext (aeval_X v))

/-- Base change of the generic ternary cubic. -/
private theorem mapHomogeneousSubmodule_map_symm_X (φ : R →+* S) :
    mapHomogeneousSubmodule (map φ : MvPolynomial (Fin 10) R →+* MvPolynomial (Fin 10) S) 3
      ((coeffEquiv _).symm X) = (coeffEquiv _).symm X := by
  rw [mapHomogeneousSubmodule_coeffEquiv_symm]
  exact congrArg _ (funext (map_X φ))

/-- Doubling the ten variables doubles the generic ternary cubic. -/
private theorem coeffEquiv_symm_two_smul_X :
    (coeffEquiv (MvPolynomial (Fin 10) ℤ)).symm (fun i ↦ (2 : ℤ) • X i) =
      (2 : MvPolynomial (Fin 10) ℤ) • (coeffEquiv _).symm X := by
  rw [← map_smul]
  congr 1
  ext1 i
  simp [smul_eq_C_mul]

variable (R) in
/-- The invariant `c₄` as a polynomial in the ten coefficients of a ternary cubic, in the order of
`TernaryCubic.coeffEquiv`: `c₄` of the generic ternary cubic. -/
noncomputable def c₄Poly : MvPolynomial (Fin 10) R :=
  c₄ ((coeffEquiv _).symm X)

theorem c₄Poly_def : c₄Poly R = c₄ ((coeffEquiv _).symm X) :=
  (rfl)

/-- The value of `c₄Poly` at `v` is the invariant `c₄` of the cubic with coefficients `v`. -/
@[simp]
theorem aeval_c₄Poly [Algebra R S] (v : Fin 10 → S) :
    aeval v (c₄Poly R) = c₄ ((coeffEquiv S).symm v) := by
  rw [c₄Poly_def, ← mapHomogeneousSubmodule_aeval_symm_X (R := R) v, c₄_mapHomogeneousSubmodule]
  rfl

/-- `c₄Poly` commutes with base change along a ring homomorphism. -/
@[simp]
theorem map_c₄Poly (φ : R →+* S) : map φ (c₄Poly R) = c₄Poly S := by
  rw [c₄Poly_def, ← c₄_mapHomogeneousSubmodule, mapHomogeneousSubmodule_map_symm_X, c₄Poly_def]

/-- `c₄Poly` is homogeneous of degree `4`. -/
theorem isHomogeneous_c₄Poly : (c₄Poly R).IsHomogeneous 4 := by
  rw [← map_c₄Poly (Int.castRingHom R)]
  refine (isHomogeneous_of_aeval_two_smul_X ?_).map _
  rw [aeval_c₄Poly, coeffEquiv_symm_two_smul_X, c₄_smul, c₄Poly_def, smul_eq_C_mul, C_pow,
    map_ofNat]

/-- `c₄Poly` is primitive: a constant dividing it is a unit. Its value at `xyz` is `1`. -/
theorem isUnit_of_C_dvd_c₄Poly {r : R} (h : C r ∣ c₄Poly R) : IsUnit r := by
  have h := map_dvd (aeval (![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Fin 10 → R)) h
  have hv : aeval (![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Fin 10 → R) (c₄Poly R) = 1 := by
    rw [aeval_c₄Poly]
    simp [c₄_def, aCurve_def, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  rw [hv, aeval_C, Algebra.algebraMap_self_apply] at h
  exact isUnit_of_dvd_one h

variable (R) in
/-- The invariant `c₆` as a polynomial in the ten coefficients of a ternary cubic, in the order of
`TernaryCubic.coeffEquiv`: `c₆` of the generic ternary cubic. -/
noncomputable def c₆Poly : MvPolynomial (Fin 10) R :=
  c₆ ((coeffEquiv _).symm X)

theorem c₆Poly_def : c₆Poly R = c₆ ((coeffEquiv _).symm X) :=
  (rfl)

/-- The value of `c₆Poly` at `v` is the invariant `c₆` of the cubic with coefficients `v`. -/
@[simp]
theorem aeval_c₆Poly [Algebra R S] (v : Fin 10 → S) :
    aeval v (c₆Poly R) = c₆ ((coeffEquiv S).symm v) := by
  rw [c₆Poly_def, ← mapHomogeneousSubmodule_aeval_symm_X (R := R) v, c₆_mapHomogeneousSubmodule]
  rfl

/-- `c₆Poly` commutes with base change along a ring homomorphism. -/
@[simp]
theorem map_c₆Poly (φ : R →+* S) : map φ (c₆Poly R) = c₆Poly S := by
  rw [c₆Poly_def, ← c₆_mapHomogeneousSubmodule, mapHomogeneousSubmodule_map_symm_X, c₆Poly_def]

/-- `c₆Poly` is homogeneous of degree `6`. -/
theorem isHomogeneous_c₆Poly : (c₆Poly R).IsHomogeneous 6 := by
  rw [← map_c₆Poly (Int.castRingHom R)]
  refine (isHomogeneous_of_aeval_two_smul_X ?_).map _
  rw [aeval_c₆Poly, coeffEquiv_symm_two_smul_X, c₆_smul, c₆Poly_def, smul_eq_C_mul, C_pow,
    map_ofNat]

/-- `c₆Poly` is primitive: a constant dividing it is a unit. Its value at `xyz` is `-1`. -/
theorem isUnit_of_C_dvd_c₆Poly {r : R} (h : C r ∣ c₆Poly R) : IsUnit r := by
  have h := map_dvd (aeval (![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Fin 10 → R)) h
  have hv : aeval (![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Fin 10 → R) (c₆Poly R) = (-1 : R) := by
    rw [aeval_c₆Poly]
    simp [c₆_def, aCurve_def, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
  rw [hv, aeval_C, Algebra.algebraMap_self_apply] at h
  exact isUnit_of_dvd_unit h isUnit_one.neg

variable (R) in
/-- The invariant `Δ` as a polynomial in the ten coefficients of a ternary cubic, in the order of
`TernaryCubic.coeffEquiv`: `Δ` of the generic ternary cubic. -/
noncomputable def ΔPoly : MvPolynomial (Fin 10) R :=
  Δ ((coeffEquiv _).symm X)

theorem ΔPoly_def : ΔPoly R = Δ ((coeffEquiv _).symm X) :=
  (rfl)

/-- The value of `ΔPoly` at `v` is the invariant `Δ` of the cubic with coefficients `v`. -/
@[simp]
theorem aeval_ΔPoly [Algebra R S] (v : Fin 10 → S) :
    aeval v (ΔPoly R) = Δ ((coeffEquiv S).symm v) := by
  rw [ΔPoly_def, ← mapHomogeneousSubmodule_aeval_symm_X (R := R) v, Δ_mapHomogeneousSubmodule]
  rfl

/-- `ΔPoly` commutes with base change along a ring homomorphism. -/
@[simp]
theorem map_ΔPoly (φ : R →+* S) : map φ (ΔPoly R) = ΔPoly S := by
  rw [ΔPoly_def, ← Δ_mapHomogeneousSubmodule, mapHomogeneousSubmodule_map_symm_X, ΔPoly_def]

/-- `ΔPoly` is homogeneous of degree `12`. -/
theorem isHomogeneous_ΔPoly : (ΔPoly R).IsHomogeneous 12 := by
  rw [← map_ΔPoly (Int.castRingHom R)]
  refine (isHomogeneous_of_aeval_two_smul_X ?_).map _
  rw [aeval_ΔPoly, coeffEquiv_symm_two_smul_X, Δ_smul, ΔPoly_def, smul_eq_C_mul, C_pow,
    map_ofNat]

/-- `ΔPoly` is primitive: a constant dividing it is a unit. Its values at the cubics of the curves
`y² + y = x³ - x²` and `y² + y = x³ - x` are `-11` and `37`, which are coprime. -/
theorem isUnit_of_C_dvd_ΔPoly {r : R} (h : C r ∣ ΔPoly R) : IsUnit r := by
  have hE (E : WeierstrassCurve R) : r ∣ E.Δ := by
    have h := map_dvd (aeval (coeffEquiv R E.toTernaryCubic)) h
    rwa [aeval_ΔPoly, LinearEquiv.symm_apply_apply, WeierstrassCurve.Δ_toTernaryCubic, aeval_C,
      Algebra.algebraMap_self_apply] at h
  have h₁ := (hE ⟨0, -1, 1, 0, 0⟩).mul_left 10
  have h₂ := (hE ⟨0, 0, 1, -1, 0⟩).mul_left 3
  refine isUnit_of_dvd_one ((dvd_add h₁ h₂).trans (dvd_of_eq ?_))
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

end TauCeti.GenusOneModel.TernaryCubic
