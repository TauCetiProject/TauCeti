/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.FirstCols
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.JetPairing.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Expansion
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution
import TauCeti.RingTheory.MvPowerSeries.Basic

/-!
# First-column coordinates under two-sided matrix substitutions

Let `R` be a commutative ring, `Φ` an index type of places, `N, p : ℕ`, and `L` a column index
type. A polynomial `F ∈ MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R` in the entries of a family of
`N × (p + |L|)` variable matrices can be viewed as a polynomial in the first `p` columns with
coefficients in `MvPolynomial (Φ × Fin N × L) R` via `TauCeti.inFirstCols`.

Under `TauCeti.inFirstCols`, the simultaneous two-sided matrix substitution
`TauCeti.familyMvPolynomialSubst A (fun τ ↦ Matrix.fromBlocks 1 0 0 (B τ))` (which fixes the
first `p` columns on the right and acts by `B τ` on the remaining columns `L`) factors as the
coefficient map `familyMvPolynomialSubst A B` followed by left row multiplication
`Matrix.prodMvPolynomialMulLeft (fun τ ↦ (A τ).map C)` on the first `p` columns
(`TauCeti.inFirstCols_comp_familyMvPolynomialSubst_fromBlocks`).

Taking the jet pairing (`MvPolynomial.jetPairing`) against the multi-place standard bideterminant
of weight `μ : Φ → YoungDiagram` transfers left row multiplication to its transpose adjoint
(`MvPolynomial.jetPairing_prodMvPolynomialMulLeft`, proved in
`TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution`), yielding the
Schur-matrix relation for both the unnormalized pairings
(`TauCeti.DualWeylModule.firstColsJetPairing`) over any commutative ring
and the hook-number-normalized coordinates (`TauCeti.DualWeylModule.firstColsCoord`) over any
field. The normalization multiplies by the inverse of the product of the hook numbers, with the
convention `0⁻¹ = 0`: it is division by that product when the product is nonzero, as in
characteristic zero, but the coordinates are identically zero when the product vanishes, which can
happen in positive characteristic.

## Main definitions

* `TauCeti.DualWeylModule.firstColsJetPairing`: the `R`-linear map taking `F` to the jet pairing
  of `inFirstCols F` with the multi-place standard bideterminant of `T`.
* `TauCeti.DualWeylModule.firstColsCoord`: the `K`-linear map `firstColsJetPairing` scaled by the
  inverse of the product of hook numbers `∏ τ, hookNumber K (μ τ) (hN τ) (hμ τ)`, hence zero if
  that product vanishes.

## Main results

* `TauCeti.DualWeylModule.firstColsJetPairing_familyMvPolynomialSubst_fromBlocks` and
  `TauCeti.DualWeylModule.familyMvPolynomialSubst_firstColsJetPairing`: Schur-matrix relation for
  `firstColsJetPairing` over any commutative ring.
* `TauCeti.DualWeylModule.prod_hookNumber_smul_firstColsCoord` and
  `TauCeti.DualWeylModule.prod_hookNumber_smul_firstColsCoord_of_charZero`: multiplying
  `firstColsCoord` by the product of hook numbers recovers `firstColsJetPairing` when that product
  is nonzero (in particular in characteristic zero).
* `TauCeti.DualWeylModule.familyMvPolynomialSubst_firstColsCoord`: Schur-matrix relation for
  `firstColsCoord` over any field.

## Attribution

Adapted and generalized from `New.Rows.inFirstCols`, `New.Rows.firstColsCoord`,
`New.Rows.fockPairing_inFirstCols_twoSidedSubst`, and `New.Rows.twoSidedSubst_firstColsCoord` in
`src/New/OneLift/ComparisonOperator/DeterminantProducts.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), where the results were stated over `ℂ`; here
`inFirstCols` holds over any commutative semiring,
`firstColsJetPairing` over any commutative ring, and `firstColsCoord` over any field.
The chain rule `MvPolynomial.pderiv_prodMvPolynomialMulLeft` in
`TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft` and the adjointness identity
`MvPolynomial.jetPairing_prodMvPolynomialMulLeft` in
`TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution` likewise hold over any commutative
semiring.
-/

public section

noncomputable section

open Matrix MvPolynomial Finset

namespace TauCeti

namespace DualWeylModule

/-! ### First-column jet pairings and Schur-matrix transfer -/

/-- The unnormalized first-column coordinate at a multi-place semistandard tableau `T`, as an
`R`-linear map sending `F` to the jet pairing of `inFirstCols F` with the multi-place standard
bideterminant of `T`, taking values in `MvPolynomial (Φ × Fin N × L) R`. -/
def firstColsJetPairing {R Φ L : Type*} [CommRing R] [Fintype Φ]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R →ₗ[R] MvPolynomial (Φ × Fin N × L) R where
  toFun F := MvPolynomial.jetPairing
    (∏ τ : Φ, MvPolynomial.rename (Sigma.mk τ)
      (bideterminant (MvPolynomial (Φ × Fin N × L) R) (μ τ) (hμ τ) (ssytFilling (T τ))))
    (inFirstCols F : MvPowerSeries ((_ : Φ) × Fin N × Fin p) (MvPolynomial (Φ × Fin N × L) R))
  map_add' F G := by simp
  map_smul' s F := by
    simp only [map_smul, RingHom.id_apply]
    have hsmul : (s • inFirstCols F : MvPolynomial ((_ : Φ) × Fin N × Fin p)
        (MvPolynomial (Φ × Fin N × L) R)) =
        (C s : MvPolynomial (Φ × Fin N × L) R) • inFirstCols F := by
      rw [← algebraMap_eq, IsScalarTower.algebraMap_smul]
    rw [hsmul, MvPolynomial.coe_smul, map_smul, smul_eq_mul, smul_eq_C_mul]

/-- Defining formula of `firstColsJetPairing`. -/
theorem firstColsJetPairing_apply {R Φ L : Type*} [CommRing R] [Fintype Φ]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ))
    (F : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R) :
    firstColsJetPairing μ hμ T F =
      MvPolynomial.jetPairing
        (∏ τ : Φ, MvPolynomial.rename (Sigma.mk τ)
          (bideterminant (MvPolynomial (Φ × Fin N × L) R) (μ τ) (hμ τ) (ssytFilling (T τ))))
        (inFirstCols F : MvPowerSeries ((_ : Φ) × Fin N × Fin p)
          (MvPolynomial (Φ × Fin N × L) R)) := by
  rfl

/-- Applying `familyMvPolynomialSubst A (fromBlocks 1 0 0 B)` to `F'` transforms its first-column
jet pairings by the multi-place Schur matrix `prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ)` and applies
`familyMvPolynomialSubst A B` to the remaining columns. -/
theorem firstColsJetPairing_familyMvPolynomialSubst_fromBlocks
    {R Φ L : Type*} [CommRing R] [Fintype Φ] [DecidableEq Φ] [Fintype L]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (A : Φ → Matrix (Fin N) (Fin N) R) (B : Φ → Matrix L L R)
    (F' : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R) (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    firstColsJetPairing μ hμ T
        (familyMvPolynomialSubst A (fun τ ↦ Matrix.fromBlocks 1 0 0 (B τ)) F') =
      ∑ U : ∀ τ : Φ, BoundedSSYT N (μ τ),
        prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ) T U •
          familyMvPolynomialSubst A B (firstColsJetPairing μ hμ U F') := by
  let S := MvPolynomial (Φ × Fin N × L) R
  let φ : S →+* S := (familyMvPolynomialSubst A B : S →+* S)
  let b : (∀ τ : Φ, BoundedSSYT N (μ τ)) → MvPolynomial ((_ : Φ) × Fin N × Fin p) S :=
    fun U ↦ ∏ τ : Φ, MvPolynomial.rename (Sigma.mk τ)
      (bideterminant S (μ τ) (hμ τ) (ssytFilling (U τ)))
  have hsplit := congrArg (fun f ↦ f F')
    (inFirstCols_comp_familyMvPolynomialSubst_fromBlocks (R := R) (P := Fin p) A B)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgHom.coe_restrictScalars', mapAlgHom_apply] at hsplit
  have hmap_b (U : ∀ τ : Φ, BoundedSSYT N (μ τ)) : MvPolynomial.map φ (b U) = b U := by
    simp only [b, map_prod]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [MvPolynomial.map_rename, map_bideterminant]
  have hpass (U : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
      familyMvPolynomialSubst A B (firstColsJetPairing μ hμ U F') =
        MvPolynomial.jetPairing (b U)
          (MvPolynomial.map φ (inFirstCols F') : MvPowerSeries ((_ : Φ) × Fin N × Fin p) S) := by
    rw [firstColsJetPairing_apply, ← AlgHom.coe_toRingHom (familyMvPolynomialSubst A B)]
    simpa only [hmap_b U, ← MvPolynomial.coe_map] using
      MvPolynomial.map_jetPairing φ (b U)
        (inFirstCols F' : MvPowerSeries ((_ : Φ) × Fin N × Fin p) S)
  rw [firstColsJetPairing_apply, hsplit, MvPolynomial.jetPairing_prodMvPolynomialMulLeft]
  have hA : (fun τ ↦ ((A τ).map (C : R →+* S))ᵀ) = fun τ ↦ ((A τ)ᵀ).map (C : R →+* S) :=
    funext fun _ ↦ Matrix.transpose_map.symm
  rw [hA, prodMvPolynomialMulLeft_prod_rename_bideterminant]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have hschur : prodSchurMatrix μ (fun τ ↦ ((A τ)ᵀ).map (C : R →+* S)) T U =
      C (prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ) T U) := by
    have h := congrFun (congrFun (prodSchurMatrix_map μ (C : R →+* S) (fun τ ↦ (A τ)ᵀ)) T) U
    simpa only [Matrix.map_apply] using h.symm
  rw [hschur, ← hpass U, smul_eq_mul, smul_eq_C_mul]

/-- If `familyMvPolynomialSubst A (fromBlocks 1 0 0 B) F' = s • F`, then applying
`familyMvPolynomialSubst A B` to the `T`-th Schur combination of `firstColsJetPairing μ hμ · F'`
gives `s • firstColsJetPairing μ hμ T F`. -/
theorem familyMvPolynomialSubst_firstColsJetPairing
    {R Φ L : Type*} [CommRing R] [Fintype Φ] [DecidableEq Φ] [Fintype L]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (A : Φ → Matrix (Fin N) (Fin N) R) (B : Φ → Matrix L L R)
    {F F' : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R} {s : R}
    (hsubst : familyMvPolynomialSubst A (fun τ ↦ Matrix.fromBlocks 1 0 0 (B τ)) F' = s • F)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    familyMvPolynomialSubst A B
        (∑ U : ∀ τ : Φ, BoundedSSYT N (μ τ),
          prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ) T U • firstColsJetPairing μ hμ U F') =
      s • firstColsJetPairing μ hμ T F := by
  rw [map_sum]
  simp only [map_smul]
  rw [← firstColsJetPairing_familyMvPolynomialSubst_fromBlocks μ hμ A B F' T, hsubst, map_smul]

/-! ### Hook-number-normalized first-column coordinates -/

/-- The hook-number-normalized first-column coordinate at a multi-place semistandard tableau `T`
over a field `K`, as a `K`-linear map: `firstColsJetPairing μ hμ T` scaled by the inverse of
`∏ τ, hookNumber K (μ τ) (hN τ) (hμ τ)`. This is division by the hook product when it is nonzero,
for instance in characteristic zero. If the hook product vanishes in `K`, then its inverse is `0`
by convention and every coordinate is zero. -/
def firstColsCoord {K Φ L : Type*} [Field K] [Fintype Φ]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hN : ∀ τ, (μ τ).colLen 0 ≤ N)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) K →ₗ[K] MvPolynomial (Φ × Fin N × L) K :=
  (∏ τ : Φ, hookNumber K (μ τ) (hN τ) (hμ τ))⁻¹ • firstColsJetPairing μ hμ T

/-- Defining formula of `firstColsCoord`. -/
theorem firstColsCoord_apply {K Φ L : Type*} [Field K] [Fintype Φ]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hN : ∀ τ, (μ τ).colLen 0 ≤ N)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ))
    (F : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) K) :
    firstColsCoord μ hN hμ T F =
      (∏ τ : Φ, hookNumber K (μ τ) (hN τ) (hμ τ))⁻¹ • firstColsJetPairing μ hμ T F := by
  rfl

/-- Multiplying `firstColsCoord` by the product of hook numbers recovers `firstColsJetPairing`
whenever that product is nonzero. -/
theorem prod_hookNumber_smul_firstColsCoord {K Φ L : Type*} [Field K] [Fintype Φ]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hN : ∀ τ, (μ τ).colLen 0 ≤ N)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (hprod : ∏ τ : Φ, hookNumber K (μ τ) (hN τ) (hμ τ) ≠ 0)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ))
    (F : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) K) :
    (∏ τ : Φ, hookNumber K (μ τ) (hN τ) (hμ τ)) • firstColsCoord μ hN hμ T F =
      firstColsJetPairing μ hμ T F := by
  rw [firstColsCoord_apply, smul_smul, mul_inv_cancel₀ hprod, one_smul]

/-- Over a field of characteristic zero, multiplying `firstColsCoord` by the product of hook
numbers recovers `firstColsJetPairing`. -/
theorem prod_hookNumber_smul_firstColsCoord_of_charZero {K Φ L : Type*} [Field K] [CharZero K]
    [Fintype Φ] {N p : ℕ} (μ : Φ → YoungDiagram) (hN : ∀ τ, (μ τ).colLen 0 ≤ N)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ))
    (F : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) K) :
    (∏ τ : Φ, hookNumber K (μ τ) (hN τ) (hμ τ)) • firstColsCoord μ hN hμ T F =
      firstColsJetPairing μ hμ T F :=
  prod_hookNumber_smul_firstColsCoord μ hN hμ
    (Finset.prod_ne_zero_iff.mpr fun τ _ ↦ hookNumber_ne_zero (hN τ) (hμ τ)) T F

/-- **Schur-matrix relation of first-column coordinates.** If the two-sided substitution
`X_τ ↦ A τ * X_τ * diag(1, B τ)` sends `F'` to `s • F`, then applying `X_τ ↦ A τ * X_τ * B τ` to
the `T`-th Schur combination of `firstColsCoord μ hN hμ · F'` produces
`s • firstColsCoord μ hN hμ T F`. -/
theorem familyMvPolynomialSubst_firstColsCoord
    {K Φ L : Type*} [Field K] [Fintype Φ] [DecidableEq Φ] [Fintype L]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hN : ∀ τ, (μ τ).colLen 0 ≤ N)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (A : Φ → Matrix (Fin N) (Fin N) K) (B : Φ → Matrix L L K)
    {F F' : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) K} {s : K}
    (hsubst : familyMvPolynomialSubst A (fun τ ↦ Matrix.fromBlocks 1 0 0 (B τ)) F' = s • F)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    familyMvPolynomialSubst A B
        (∑ U : ∀ τ : Φ, BoundedSSYT N (μ τ),
          prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ) T U • firstColsCoord μ hN hμ U F') =
      s • firstColsCoord μ hN hμ T F := by
  simp only [firstColsCoord_apply, smul_comm _ (∏ τ : Φ, hookNumber K (μ τ) (hN τ) (hμ τ))⁻¹,
    ← Finset.smul_sum, map_smul]
  rw [familyMvPolynomialSubst_firstColsJetPairing μ hμ A B hsubst T, smul_comm]

end DualWeylModule

end TauCeti
