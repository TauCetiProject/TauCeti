/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GenusOneModel.TernaryCubic.ACurve
import TauCeti.RingTheory.MvPolynomial.LinearSubst.BaseChange

/-!
# The invariants of a ternary cubic

A ternary cubic `U` over a commutative ring has invariants `c₄(U)`, `c₆(U)` and `Δ(U)`, integral
polynomials of degrees `4`, `6` and `12` in its ten coefficients, related by
`c₄³ - c₆² = 1728 Δ`. They are defined here as the invariants of the Weierstrass curve
`TauCeti.GenusOneModel.TernaryCubic.aCurve U` of the `a`-invariants of Artin, Rodriguez-Villegas
and Tate. This gives them over every commutative ring, with no division by `2` or `3`, and makes
the relation Mathlib's relation for Weierstrass curves.

They are relative invariants for the action of `𝒢₃(R) = Rˣ × GL₃(R)`: `g` multiplies `c₄`, `c₆` and
`Δ` by `(det g)⁴`, `(det g)⁶` and `(det g)¹²`, where `det [μ, M] = μ det M`. More generally
`c₄(U(Mx)) = (det M)⁴ c₄(U)` for every `3 × 3` matrix `M`, invertible or not, and similarly for
`c₆` and `Δ`. On the ternary cubic of a Weierstrass curve they are the usual `c₄`, `c₆` and `Δ`,
which fixes the normalisation, signs included.

## Main definitions

* `TauCeti.GenusOneModel.TernaryCubic.c₄`, `TauCeti.GenusOneModel.TernaryCubic.c₆`,
  `TauCeti.GenusOneModel.TernaryCubic.Δ`: the invariants of a ternary cubic.

## Main results

* `TauCeti.GenusOneModel.TernaryCubic.c_relation`: `1728 Δ = c₄³ - c₆²`.
* `TauCeti.GenusOneModel.TernaryCubic.c₄_linearSubstRep`,
  `TauCeti.GenusOneModel.TernaryCubic.c₆_linearSubstRep`,
  `TauCeti.GenusOneModel.TernaryCubic.Δ_linearSubstRep`: the effect of an arbitrary linear
  substitution.
* `TauCeti.GenusOneModel.TernaryCubic.c₄_rep`, `TauCeti.GenusOneModel.TernaryCubic.c₆_rep`,
  `TauCeti.GenusOneModel.TernaryCubic.Δ_rep`: the invariants have weights `4`, `6` and `12`.
* `WeierstrassCurve.c₄_toTernaryCubic`,
  `WeierstrassCurve.c₆_toTernaryCubic`,
  `WeierstrassCurve.Δ_toTernaryCubic`: the invariants of a Weierstrass cubic.
* `TauCeti.GenusOneModel.TernaryCubic.c₄_coeffEquiv_symm`: `c₄` as a polynomial with `25` terms.

## Implementation notes

The weights are proved over a domain, where a substitution of nonzero determinant acts on
`aCurve U` over the fraction field by a change of variables with `u = (det M)⁻¹`, and are then
specialised from the generic cubic and the generic matrix.

## References

* M. Artin, F. Rodriguez-Villegas, J. Tate, *On the Jacobians of plane cubics*, Adv. Math. 198
  (2005), 366–382.
* T. Fisher, *The invariants of a genus one curve*, Proc. Lond. Math. Soc. (3) 97 (2008),
  753–782, Theorem 4.4 and §7.2.
* J. E. Cremona, T. A. Fisher, M. Stoll, *Minimisation and reduction of 2-, 3- and 4-coverings
  of elliptic curves*, Algebra Number Theory 4 (2010), 763–820, §2.
-/

public section

open MvPolynomial Matrix MulOpposite

namespace TauCeti.GenusOneModel.TernaryCubic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The **invariant `c₄`** of a ternary cubic, an integral polynomial of degree `4` in its
coefficients: the `c₄` of the Weierstrass curve of its `a`-invariants. It has weight `4` for the
action of `𝒢₃` (`TernaryCubic.c₄_rep`). -/
noncomputable def c₄ (U : homogeneousSubmodule (Fin 3) R 3) : R :=
  (aCurve U).c₄

theorem c₄_def (U : homogeneousSubmodule (Fin 3) R 3) : c₄ U = (aCurve U).c₄ :=
  (rfl)

/-- The **invariant `c₆`** of a ternary cubic, an integral polynomial of degree `6` in its
coefficients: the `c₆` of the Weierstrass curve of its `a`-invariants. It has weight `6` for the
action of `𝒢₃` (`TernaryCubic.c₆_rep`). -/
noncomputable def c₆ (U : homogeneousSubmodule (Fin 3) R 3) : R :=
  (aCurve U).c₆

theorem c₆_def (U : homogeneousSubmodule (Fin 3) R 3) : c₆ U = (aCurve U).c₆ :=
  (rfl)

/-- The **discriminant** of a ternary cubic, an integral polynomial of degree `12` in its
coefficients: the `Δ` of the Weierstrass curve of its `a`-invariants. It has weight `12` for the
action of `𝒢₃` (`TernaryCubic.Δ_rep`). -/
noncomputable def Δ (U : homogeneousSubmodule (Fin 3) R 3) : R :=
  (aCurve U).Δ

theorem Δ_def (U : homogeneousSubmodule (Fin 3) R 3) : Δ U = (aCurve U).Δ :=
  (rfl)

/-- The invariant `c₄` of the ternary cubic with coefficients `v`, a polynomial with `25` terms. -/
theorem c₄_coeffEquiv_symm (v : Fin 10 → R) :
    c₄ ((coeffEquiv R).symm v) =
      144 * v 0 * v 1 * v 7 * v 8 + 144 * v 0 * v 5 * v 6 * v 2 + 144 * v 3 * v 4 * v 1 * v 2 +
        24 * v 0 * v 6 * v 8 * v 9 + 24 * v 3 * v 5 * v 2 * v 9 + 24 * v 3 * v 6 * v 7 * v 9 +
        24 * v 4 * v 1 * v 7 * v 9 + 24 * v 4 * v 5 * v 8 * v 9 + 16 * v 3 ^ 2 * v 8 ^ 2 +
        16 * v 4 ^ 2 * v 6 ^ 2 + 16 * v 5 ^ 2 * v 7 ^ 2 + v 9 ^ 4 - 216 * v 0 * v 1 * v 2 * v 9 -
        48 * v 0 * v 5 * v 8 ^ 2 - 48 * v 0 * v 6 ^ 2 * v 7 - 48 * v 3 * v 1 * v 7 ^ 2 -
        48 * v 3 ^ 2 * v 6 * v 2 - 48 * v 4 * v 5 ^ 2 * v 2 - 48 * v 4 ^ 2 * v 1 * v 8 -
        16 * v 3 * v 4 * v 6 * v 8 - 16 * v 3 * v 5 * v 7 * v 8 - 16 * v 4 * v 5 * v 6 * v 7 -
        8 * v 3 * v 8 * v 9 ^ 2 - 8 * v 4 * v 6 * v 9 ^ 2 - 8 * v 5 * v 7 * v 9 ^ 2 := by
  simp only [c₄_def, aCurve_def, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    LinearEquiv.apply_symm_apply]
  ring

/-- **The syzygy of the invariants**: `c₄³ - c₆² = 1728 Δ`, over every commutative ring. -/
theorem c_relation (U : homogeneousSubmodule (Fin 3) R 3) : 1728 * Δ U = c₄ U ^ 3 - c₆ U ^ 2 :=
  (aCurve U).c_relation

/-- `c₄` commutes with base change along a ring homomorphism. -/
@[simp]
theorem c₄_mapHomogeneousSubmodule (φ : R →+* S) (U : homogeneousSubmodule (Fin 3) R 3) :
    c₄ (mapHomogeneousSubmodule φ 3 U) = φ (c₄ U) := by
  simp [c₄_def]

/-- `c₆` commutes with base change along a ring homomorphism. -/
@[simp]
theorem c₆_mapHomogeneousSubmodule (φ : R →+* S) (U : homogeneousSubmodule (Fin 3) R 3) :
    c₆ (mapHomogeneousSubmodule φ 3 U) = φ (c₆ U) := by
  simp [c₆_def]

/-- `Δ` commutes with base change along a ring homomorphism. -/
@[simp]
theorem Δ_mapHomogeneousSubmodule (φ : R →+* S) (U : homogeneousSubmodule (Fin 3) R 3) :
    Δ (mapHomogeneousSubmodule φ 3 U) = φ (Δ U) := by
  simp [Δ_def]

/-! ### Weights -/

/-- `c₄` is homogeneous of degree `4` in the coefficients of the cubic. -/
@[simp]
theorem c₄_smul (r : R) (U : homogeneousSubmodule (Fin 3) R 3) : c₄ (r • U) = r ^ 4 * c₄ U := by
  simp only [c₄_def, aCurve_smul, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- The zero cubic has `c₄ = 0`. -/
@[simp]
theorem c₄_zero : c₄ (0 : homogeneousSubmodule (Fin 3) R 3) = 0 := by
  simpa using c₄_smul (0 : R) 0

/-- `c₆` is homogeneous of degree `6` in the coefficients of the cubic. -/
@[simp]
theorem c₆_smul (r : R) (U : homogeneousSubmodule (Fin 3) R 3) : c₆ (r • U) = r ^ 6 * c₆ U := by
  simp only [c₆_def, aCurve_smul, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

/-- The zero cubic has `c₆ = 0`. -/
@[simp]
theorem c₆_zero : c₆ (0 : homogeneousSubmodule (Fin 3) R 3) = 0 := by
  simpa using c₆_smul (0 : R) 0

/-- `Δ` is homogeneous of degree `12` in the coefficients of the cubic. -/
@[simp]
theorem Δ_smul (r : R) (U : homogeneousSubmodule (Fin 3) R 3) : Δ (r • U) = r ^ 12 * Δ U := by
  simp only [Δ_def, aCurve_smul, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- The zero cubic has `Δ = 0`. -/
@[simp]
theorem Δ_zero : Δ (0 : homogeneousSubmodule (Fin 3) R 3) = 0 := by
  simpa using Δ_smul (0 : R) 0

/-- The weights over a domain, for a substitution with nonzero determinant. -/
private theorem weights_of_isDomain [IsDomain R] {M : Matrix (Fin 3) (Fin 3) R} (hM : M.det ≠ 0)
    (U : homogeneousSubmodule (Fin 3) R 3) :
    c₄ (linearSubstRep (Fin 3) R 3 (op M) U) = M.det ^ 4 * c₄ U ∧
      c₆ (linearSubstRep (Fin 3) R 3 (op M) U) = M.det ^ 6 * c₆ U ∧
      Δ (linearSubstRep (Fin 3) R 3 (op M) U) = M.det ^ 12 * Δ U := by
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R _
  have hdet : (M.map φ).det = φ M.det := (φ.map_det M).symm
  obtain ⟨C, hC, h⟩ := exists_smul_aCurve_eq_linearSubstRep (M := M.map φ)
    (by rwa [hdet, map_ne_zero_iff φ hφ]) (mapHomogeneousSubmodule φ 3 U)
  rw [hdet] at hC
  have hcurve : (aCurve (linearSubstRep (Fin 3) R 3 (op M) U)).map φ = C • (aCurve U).map φ := by
    rw [← aCurve_mapHomogeneousSubmodule, mapHomogeneousSubmodule_linearSubstRep, ← h,
      aCurve_mapHomogeneousSubmodule]
  refine ⟨hφ ?_, hφ ?_, hφ ?_⟩
  · simpa [c₄_def, WeierstrassCurve.variableChange_c₄, hC] using congrArg WeierstrassCurve.c₄ hcurve
  · simpa [c₆_def, WeierstrassCurve.variableChange_c₆, hC] using congrArg WeierstrassCurve.c₆ hcurve
  · simpa [Δ_def, WeierstrassCurve.variableChange_Δ, hC] using congrArg WeierstrassCurve.Δ hcurve

/-- `c₄(U(Mx)) = (det M)⁴ c₄(U)` for every matrix `M`. -/
@[simp]
theorem c₄_linearSubstRep (M : Matrix (Fin 3) (Fin 3) R) (U : homogeneousSubmodule (Fin 3) R 3) :
    c₄ (linearSubstRep (Fin 3) R 3 (op M) U) = M.det ^ 4 * c₄ U := by
  obtain ⟨A, _, _, _, φ, M₀, U₀, hM, -, hdet, rfl, hT⟩ := exists_mapHomogeneousSubmodule_eq M U
  rw [← hT, c₄_mapHomogeneousSubmodule, (weights_of_isDomain hM U₀).1, map_mul, map_pow, hdet,
    c₄_mapHomogeneousSubmodule]

/-- `c₆(U(Mx)) = (det M)⁶ c₆(U)` for every matrix `M`. -/
@[simp]
theorem c₆_linearSubstRep (M : Matrix (Fin 3) (Fin 3) R) (U : homogeneousSubmodule (Fin 3) R 3) :
    c₆ (linearSubstRep (Fin 3) R 3 (op M) U) = M.det ^ 6 * c₆ U := by
  obtain ⟨A, _, _, _, φ, M₀, U₀, hM, -, hdet, rfl, hT⟩ := exists_mapHomogeneousSubmodule_eq M U
  rw [← hT, c₆_mapHomogeneousSubmodule, (weights_of_isDomain hM U₀).2.1, map_mul, map_pow, hdet,
    c₆_mapHomogeneousSubmodule]

/-- `Δ(U(Mx)) = (det M)¹² Δ(U)` for every matrix `M`. -/
@[simp]
theorem Δ_linearSubstRep (M : Matrix (Fin 3) (Fin 3) R) (U : homogeneousSubmodule (Fin 3) R 3) :
    Δ (linearSubstRep (Fin 3) R 3 (op M) U) = M.det ^ 12 * Δ U := by
  obtain ⟨A, _, _, _, φ, M₀, U₀, hM, -, hdet, rfl, hT⟩ := exists_mapHomogeneousSubmodule_eq M U
  rw [← hT, Δ_mapHomogeneousSubmodule, (weights_of_isDomain hM U₀).2.2, map_mul, map_pow, hdet,
    Δ_mapHomogeneousSubmodule]

/-- `c₄` is a relative invariant of weight `4`: `c₄(g • U) = (det g)⁴ c₄(U)`. -/
@[simp]
theorem c₄_rep (g : Rˣ × GL (Fin 3) R) (U : homogeneousSubmodule (Fin 3) R 3) :
    c₄ (rep R g U) = (det R g : R) ^ 4 * c₄ U := by
  simp [rep_eq_smul_linearSubstRep, mul_pow, mul_assoc]

/-- `c₆` is a relative invariant of weight `6`: `c₆(g • U) = (det g)⁶ c₆(U)`. -/
@[simp]
theorem c₆_rep (g : Rˣ × GL (Fin 3) R) (U : homogeneousSubmodule (Fin 3) R 3) :
    c₆ (rep R g U) = (det R g : R) ^ 6 * c₆ U := by
  simp [rep_eq_smul_linearSubstRep, mul_pow, mul_assoc]

/-- `Δ` is a relative invariant of weight `12`: `Δ(g • U) = (det g)¹² Δ(U)`. -/
@[simp]
theorem Δ_rep (g : Rˣ × GL (Fin 3) R) (U : homogeneousSubmodule (Fin 3) R 3) :
    Δ (rep R g U) = (det R g : R) ^ 12 * Δ U := by
  simp [rep_eq_smul_linearSubstRep, mul_pow, mul_assoc]

end TauCeti.GenusOneModel.TernaryCubic

/-! ### Weierstrass cubics -/

namespace WeierstrassCurve

open TauCeti.GenusOneModel

variable {R : Type*} [CommRing R]

/-- On the ternary cubic of a Weierstrass curve, `c₄` is Mathlib's `WeierstrassCurve.c₄`. -/
@[simp]
theorem c₄_toTernaryCubic (E : WeierstrassCurve R) : TernaryCubic.c₄ E.toTernaryCubic = E.c₄ := by
  simp [TernaryCubic.c₄_def]

/-- On the ternary cubic of a Weierstrass curve, `c₆` is Mathlib's `WeierstrassCurve.c₆`. -/
@[simp]
theorem c₆_toTernaryCubic (E : WeierstrassCurve R) : TernaryCubic.c₆ E.toTernaryCubic = E.c₆ := by
  simp [TernaryCubic.c₆_def]

/-- On the ternary cubic of a Weierstrass curve, `Δ` is Mathlib's `WeierstrassCurve.Δ`. -/
@[simp]
theorem Δ_toTernaryCubic (E : WeierstrassCurve R) : TernaryCubic.Δ E.toTernaryCubic = E.Δ := by
  simp [TernaryCubic.Δ_def]

end WeierstrassCurve
