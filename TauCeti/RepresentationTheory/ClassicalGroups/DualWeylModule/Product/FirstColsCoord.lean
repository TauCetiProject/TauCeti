/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.FamilySubst
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.JetPairing.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Expansion
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution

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
(`MvPolynomial.jetPairing_prodMvPolynomialMulLeft`), yielding the Schur-matrix relation for both
the unnormalized pairings (`TauCeti.DualWeylModule.firstColsJetPairing`) over any commutative ring
and the hook-number-normalized coordinates (`TauCeti.DualWeylModule.firstColsCoord`) over any
field.

## Main definitions

* `TauCeti.inFirstCols`: views a polynomial in `Φ × N × (Fin p ⊕ L)` as a polynomial in the first
  `p` columns with coefficients in `MvPolynomial (Φ × N × L) R`.
* `TauCeti.DualWeylModule.firstColsJetPairing`: the jet pairing of `inFirstCols F` with the
  multi-place standard bideterminant of `T`.
* `TauCeti.DualWeylModule.firstColsCoord`: `firstColsJetPairing` divided by the product of hook
  numbers `∏ τ, hookNumber K (μ τ) (hN τ) (hμ τ)`.

## Main results

* `MvPolynomial.jetPairing_prodMvPolynomialMulLeft`: transpose adjointness of
  `Matrix.prodMvPolynomialMulLeft` in the jet pairing.
* `TauCeti.inFirstCols_comp_familyMvPolynomialSubst_fromBlocks`: factorization of
  `familyMvPolynomialSubst A (fromBlocks 1 0 0 B)` through `inFirstCols`.
* `TauCeti.DualWeylModule.firstColsJetPairing_familyMvPolynomialSubst_fromBlocks` and
  `TauCeti.DualWeylModule.familyMvPolynomialSubst_firstColsJetPairing`: Schur-matrix relation for
  `firstColsJetPairing` over any commutative ring.
* `TauCeti.DualWeylModule.familyMvPolynomialSubst_firstColsCoord`: Schur-matrix relation for
  `firstColsCoord` over any field.

## Attribution

Adapted and generalized from `New.Rows.inFirstCols`, `New.Rows.firstColsCoord`,
`New.Rows.fockPairing_inFirstCols_twoSidedSubst`, and `New.Rows.twoSidedSubst_firstColsCoord` in
`src/New/OneLift/ComparisonOperator/DeterminantProducts.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), where the results were stated over `ℂ`; here
`inFirstCols` and `jetPairing_prodMvPolynomialMulLeft` hold over any commutative semiring,
`firstColsJetPairing` over any commutative ring, and `firstColsCoord` over any field.
-/

public section

noncomputable section

open Matrix MvPolynomial Finset

namespace MvPolynomial

/-- Partial derivative of a multi-place left matrix substitution `Matrix.prodMvPolynomialMulLeft z`
along variable `⟨τ, a, j⟩`. -/
theorem pderiv_prodMvPolynomialMulLeft {Φ : Type*} {m m' n : Φ → Type*}
    [∀ τ, Fintype (m τ)] [∀ τ, Fintype (m' τ)]
    {R : Type*} [CommSemiring R] (z : ∀ τ : Φ, Matrix (m' τ) (m τ) R)
    (q : MvPolynomial (Σ τ : Φ, m' τ × n τ) R) (τ : Φ) (a : m τ) (j : n τ) :
    pderiv ⟨τ, a, j⟩ (Matrix.prodMvPolynomialMulLeft z q) =
      ∑ b : m' τ, C (z τ b a) * Matrix.prodMvPolynomialMulLeft z (pderiv ⟨τ, b, j⟩ q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add q₁ q₂ h₁ h₂ => simp [h₁, h₂, mul_add, Finset.sum_add_distrib]
  | mul_X q p hq =>
    rcases p with ⟨τ', b', j'⟩
    rw [map_mul, Derivation.leibniz, hq, prodMvPolynomialMulLeft_X]
    simp only [smul_eq_mul]
    have hX : pderiv ⟨τ, a, j⟩ (∑ a' : m τ', C (z τ' b' a') * X ⟨τ', a', j'⟩) =
        ∑ b : m' τ, C (z τ b a) *
          Matrix.prodMvPolynomialMulLeft z (pderiv ⟨τ, b, j⟩ (X ⟨τ', b', j'⟩)) := by
      simp only [map_sum, Derivation.leibniz, pderiv_C, pderiv_X]
      by_cases hτ : τ = τ'
      · subst hτ
        by_cases hj : j = j'
        · subst hj
          simp [smul_eq_mul, Pi.single_apply]
        · simp [Sigma.ext_iff, hj]
      · simp [Sigma.ext_iff, hτ]
    rw [hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, prodMvPolynomialMulLeft_X]
    ring

/-- Multi-place left multiplication `Matrix.prodMvPolynomialMulLeft z` is adjoint in the jet
pairing to `Matrix.prodMvPolynomialMulLeft (fun τ ↦ (z τ)ᵀ)`. -/
theorem jetPairing_prodMvPolynomialMulLeft {Φ : Type*} {m m' n : Φ → Type*}
    [∀ τ, Fintype (m τ)] [∀ τ, Fintype (m' τ)]
    {R : Type*} [CommSemiring R] (p : MvPolynomial (Σ τ : Φ, m τ × n τ) R)
    (z : ∀ τ : Φ, Matrix (m' τ) (m τ) R) (q : MvPolynomial (Σ τ : Φ, m' τ × n τ) R) :
    jetPairing p (Matrix.prodMvPolynomialMulLeft z q : MvPowerSeries (Σ τ : Φ, m τ × n τ) R) =
      jetPairing (Matrix.prodMvPolynomialMulLeft (fun τ ↦ (z τ)ᵀ) p)
        (q : MvPowerSeries (Σ τ : Φ, m' τ × n τ) R) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r =>
    have h₀ : constantCoeff (Matrix.prodMvPolynomialMulLeft z q) = constantCoeff q := by
      have hev : eval (0 : (Σ τ : Φ, m τ × n τ) → R) (Matrix.prodMvPolynomialMulLeft z q) =
          eval (0 : (Σ τ : Φ, m' τ × n τ) → R) q := by
        induction q using MvPolynomial.induction_on with
        | C c => simp
        | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X q₁ i _ => simp
      simpa only [eval_zero] using hev
    rw [← algebraMap_eq (R := R), AlgHom.commutes, algebraMap_eq, algebraMap_eq,
      jetPairing_C, jetPairing_C, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
      MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.constantCoeff_eq, h₀]
  | add p₁ p₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X p idx hp =>
    rcases idx with ⟨τ, a, j⟩
    rw [jetPairing_mul_X, MvPowerSeries.pderiv_coe, pderiv_prodMvPolynomialMulLeft,
      map_mul, prodMvPolynomialMulLeft_X, Finset.mul_sum]
    simp only [Matrix.transpose_apply, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      map_sum, map_mul, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_C, ← MvPowerSeries.smul_eq_C_mul, map_smul, hp,
      smul_eq_mul, mul_left_comm, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul,
      smul_eq_C_mul, ← MvPowerSeries.pderiv_coe, ← jetPairing_mul_X]
    congr 1
    rw [mul_assoc, mul_comm (C (z τ b a)), mul_assoc]

end MvPolynomial

namespace TauCeti

/-! ### Splitting off the first `p` columns -/

/-- Views a polynomial in `Φ × N × (Fin p ⊕ L)` over a commutative semiring `R` as a polynomial in
the first `p` columns `(τ, i, a)` with coefficients in `MvPolynomial (Φ × N × L) R`. -/
def inFirstCols {R Φ N L : Type*} [CommSemiring R] {p : ℕ} :
    MvPolynomial (Φ × N × (Fin p ⊕ L)) R →ₐ[R]
      MvPolynomial ((_ : Φ) × N × Fin p) (MvPolynomial (Φ × N × L) R) :=
  aeval fun ⟨τ, i, j⟩ ↦
    Sum.elim (fun a : Fin p ↦ X ⟨τ, i, a⟩) (fun l : L ↦ C (X (τ, i, l))) j

/-- `inFirstCols` sends a variable in the first `p` columns to the corresponding outer variable. -/
@[simp]
theorem inFirstCols_X_inl {R Φ N L : Type*} [CommSemiring R] {p : ℕ}
    (τ : Φ) (i : N) (a : Fin p) :
    inFirstCols (R := R) (L := L) (X (τ, i, Sum.inl a)) = X ⟨τ, i, a⟩ :=
  aeval_X _ _

/-- `inFirstCols` sends a variable in the remaining columns `L` to a constant polynomial in the
first `p` columns. -/
@[simp]
theorem inFirstCols_X_inr {R Φ N L : Type*} [CommSemiring R] {p : ℕ}
    (τ : Φ) (i : N) (l : L) :
    inFirstCols (R := R) (p := p) (X (τ, i, Sum.inr l)) = C (X (τ, i, l)) :=
  aeval_X _ _

/-- Under `inFirstCols`, the simultaneous two-sided substitution
`familyMvPolynomialSubst A (fun τ ↦ fromBlocks 1 0 0 (B τ))` factors as
`familyMvPolynomialSubst A B` on coefficients followed by left row multiplication
`prodMvPolynomialMulLeft (fun τ ↦ (A τ).map C)` on the first `p` columns. -/
theorem inFirstCols_comp_familyMvPolynomialSubst_fromBlocks
    {R Φ N L : Type*} [CommSemiring R] [Fintype N] [Fintype L]
    {p : ℕ} (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) :
    (inFirstCols (R := R) (Φ := Φ) (N := N) (L := L) (p := p)).comp
        (familyMvPolynomialSubst A fun τ ↦ Matrix.fromBlocks 1 0 0 (B τ)) =
      ((Matrix.prodMvPolynomialMulLeft fun τ ↦ (A τ).map C).restrictScalars R).comp
        ((MvPolynomial.mapAlgHom (familyMvPolynomialSubst A B)).comp inFirstCols) := by
  classical
  refine algHom_ext fun ⟨τ, i, j⟩ ↦ ?_
  cases j with
  | inl a =>
    simp [familyMvPolynomialSubst_X, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_sum_type, mvPolynomialX_apply]
  | inr l =>
    simp [familyMvPolynomialSubst_X, Matrix.mul_apply, Fintype.sum_sum_type,
      mvPolynomialX_apply]

namespace DualWeylModule

/-! ### First-column jet pairings and Schur-matrix transfer -/

/-- The unnormalized first-column coordinate of `F` at a multi-place semistandard tableau `T`:
the jet pairing of `inFirstCols F` with the multi-place standard bideterminant of `T`, taking
values in `MvPolynomial (Φ × Fin N × L) R`. -/
def firstColsJetPairing {R Φ L : Type*} [CommRing R] [Fintype Φ]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (F : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) : MvPolynomial (Φ × Fin N × L) R :=
  MvPolynomial.jetPairing
    (∏ τ : Φ, MvPolynomial.rename (Sigma.mk τ)
      (bideterminant (MvPolynomial (Φ × Fin N × L) R) (μ τ) (hμ τ) (ssytFilling (T τ))))
    (inFirstCols F : MvPowerSeries ((_ : Φ) × Fin N × Fin p) (MvPolynomial (Φ × Fin N × L) R))

/-- Defining formula of `firstColsJetPairing`. -/
@[simp]
theorem firstColsJetPairing_def {R Φ L : Type*} [CommRing R] [Fintype Φ]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (F : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    firstColsJetPairing μ hμ F T =
      MvPolynomial.jetPairing
        (∏ τ : Φ, MvPolynomial.rename (Sigma.mk τ)
          (bideterminant (MvPolynomial (Φ × Fin N × L) R) (μ τ) (hμ τ) (ssytFilling (T τ))))
        (inFirstCols F : MvPowerSeries ((_ : Φ) × Fin N × Fin p)
          (MvPolynomial (Φ × Fin N × L) R)) := by
  rfl

/-- `firstColsJetPairing` is `R`-linear in scalar multiplication on `F`. -/
-- `nolint simpNF`: the simp normal form of the left-hand side unfolds
-- `firstColsJetPairing` (via `firstColsJetPairing_def` and `map_smul`), so the
-- characteristic smul law is deliberately stated in the folded form.
@[simp, nolint simpNF]
theorem firstColsJetPairing_smul {R Φ L : Type*} [CommRing R] [Fintype Φ]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (s : R) (F : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    firstColsJetPairing μ hμ (s • F) T = s • firstColsJetPairing μ hμ F T := by
  rw [firstColsJetPairing_def, firstColsJetPairing_def, map_smul]
  have hsmul : (s • inFirstCols F : MvPolynomial ((_ : Φ) × Fin N × Fin p)
      (MvPolynomial (Φ × Fin N × L) R)) =
      (C s : MvPolynomial (Φ × Fin N × L) R) • inFirstCols F := by
    rw [Algebra.smul_def, smul_eq_C_mul]
    rfl
  rw [hsmul, MvPolynomial.coe_smul, map_smul, smul_eq_mul, smul_eq_C_mul]

/-- Applying `familyMvPolynomialSubst A (fromBlocks 1 0 0 B)` to `F'` transforms its first-column
jet pairings by the multi-place Schur matrix `prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ)` and applies
`familyMvPolynomialSubst A B` to the remaining columns. -/
theorem firstColsJetPairing_familyMvPolynomialSubst_fromBlocks
    {R Φ L : Type*} [CommRing R] [Fintype Φ] [DecidableEq Φ] [Fintype L]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (A : Φ → Matrix (Fin N) (Fin N) R) (B : Φ → Matrix L L R)
    (F' : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R) (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    firstColsJetPairing μ hμ
        (familyMvPolynomialSubst A (fun τ ↦ Matrix.fromBlocks 1 0 0 (B τ)) F') T =
      ∑ U : ∀ τ : Φ, BoundedSSYT N (μ τ),
        prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ) T U •
          familyMvPolynomialSubst A B (firstColsJetPairing μ hμ F' U) := by
  let S := MvPolynomial (Φ × Fin N × L) R
  let φ : S →+* S := (familyMvPolynomialSubst A B).toRingHom
  let b : (∀ τ : Φ, BoundedSSYT N (μ τ)) → MvPolynomial ((_ : Φ) × Fin N × Fin p) S :=
    fun U ↦ ∏ τ : Φ, MvPolynomial.rename (Sigma.mk τ)
      (bideterminant S (μ τ) (hμ τ) (ssytFilling (U τ)))
  have hsplit := congrArg (fun f ↦ f F')
    (inFirstCols_comp_familyMvPolynomialSubst_fromBlocks (R := R) (p := p) A B)
  simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', mapAlgHom_apply] at hsplit
  have hmap_b (U : ∀ τ : Φ, BoundedSSYT N (μ τ)) : MvPolynomial.map φ (b U) = b U := by
    simp only [b, map_prod]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [MvPolynomial.map_rename, map_bideterminant]
  have hmap_coe : MvPowerSeries.map φ
      (inFirstCols F' : MvPowerSeries ((_ : Φ) × Fin N × Fin p) S) =
      (MvPolynomial.map φ (inFirstCols F') : MvPowerSeries ((_ : Φ) × Fin N × Fin p) S) := by
    ext d
    rw [MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
      MvPolynomial.coeff_map]
  have hpass (U : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
      familyMvPolynomialSubst A B (firstColsJetPairing μ hμ F' U) =
        MvPolynomial.jetPairing (b U)
          (MvPolynomial.map φ (inFirstCols F') : MvPowerSeries ((_ : Φ) × Fin N × Fin p) S) := by
    have h := MvPolynomial.map_jetPairing φ (b U)
      (inFirstCols F' : MvPowerSeries ((_ : Φ) × Fin N × Fin p) S)
    rw [hmap_b U, hmap_coe] at h
    exact h
  rw [firstColsJetPairing_def, hsplit, MvPolynomial.jetPairing_prodMvPolynomialMulLeft]
  have hA : (fun τ ↦ ((A τ).map (C : R →+* S))ᵀ) = fun τ ↦ ((A τ)ᵀ).map (C : R →+* S) :=
    funext fun τ ↦ by ext i j; rfl
  rw [hA, prodMvPolynomialMulLeft_prod_rename_bideterminant]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have hschur : prodSchurMatrix μ (fun τ ↦ ((A τ)ᵀ).map (C : R →+* S)) T U =
      C (prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ) T U) := by
    have h := congrFun (congrFun (prodSchurMatrix_map μ (C : R →+* S) (fun τ ↦ (A τ)ᵀ)) T) U
    simpa only [Matrix.map_apply] using h.symm
  dsimp only [b, φ, S] at hpass
  simp only [AlgHom.toRingHom_eq_coe] at hpass
  rw [hschur, ← hpass U, smul_eq_mul, smul_eq_C_mul]

/-- If `familyMvPolynomialSubst A (fromBlocks 1 0 0 B) F' = s • F`, then applying
`familyMvPolynomialSubst A B` to the `T`-th Schur combination of `firstColsJetPairing μ hμ F'`
gives `s • firstColsJetPairing μ hμ F T`. -/
theorem familyMvPolynomialSubst_firstColsJetPairing
    {R Φ L : Type*} [CommRing R] [Fintype Φ] [DecidableEq Φ] [Fintype L]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (A : Φ → Matrix (Fin N) (Fin N) R) (B : Φ → Matrix L L R)
    {F F' : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R} {s : R}
    (hsubst : familyMvPolynomialSubst A (fun τ ↦ Matrix.fromBlocks 1 0 0 (B τ)) F' = s • F)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    familyMvPolynomialSubst A B
        (∑ U : ∀ τ : Φ, BoundedSSYT N (μ τ),
          prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ) T U • firstColsJetPairing μ hμ F' U) =
      s • firstColsJetPairing μ hμ F T := by
  rw [map_sum]
  simp only [map_smul]
  rw [← firstColsJetPairing_familyMvPolynomialSubst_fromBlocks μ hμ A B F' T, hsubst,
    firstColsJetPairing_smul]

/-! ### Hook-number-normalized first-column coordinates -/

/-- The hook-number-normalized first-column coordinate of `F` at a multi-place semistandard
tableau `T` over a field `K`: `firstColsJetPairing μ hμ F T` divided by
`∏ τ, hookNumber K (μ τ) (hN τ) (hμ τ)`. -/
def firstColsCoord {K Φ L : Type*} [Field K] [Fintype Φ]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hN : ∀ τ, (μ τ).colLen 0 ≤ N)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (F : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) K)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) : MvPolynomial (Φ × Fin N × L) K :=
  (∏ τ : Φ, hookNumber K (μ τ) (hN τ) (hμ τ))⁻¹ • firstColsJetPairing μ hμ F T

/-- Defining formula of `firstColsCoord`. -/
@[simp]
theorem firstColsCoord_def {K Φ L : Type*} [Field K] [Fintype Φ]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hN : ∀ τ, (μ τ).colLen 0 ≤ N)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (F : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) K)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    firstColsCoord μ hN hμ F T =
      (∏ τ : Φ, hookNumber K (μ τ) (hN τ) (hμ τ))⁻¹ • firstColsJetPairing μ hμ F T := by
  rfl

/-- `firstColsCoord` is `K`-linear in scalar multiplication on `F`. -/
-- `nolint simpNF`: the simp normal form of the left-hand side unfolds
-- `firstColsCoord` (via `firstColsCoord_def`, `firstColsJetPairing_def` and
-- `map_smul`), so the characteristic smul law is deliberately stated in the
-- folded form.
@[simp, nolint simpNF]
theorem firstColsCoord_smul {K Φ L : Type*} [Field K] [Fintype Φ]
    {N p : ℕ} (μ : Φ → YoungDiagram) (hN : ∀ τ, (μ τ).colLen 0 ≤ N)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (s : K) (F : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) K)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    firstColsCoord μ hN hμ (s • F) T = s • firstColsCoord μ hN hμ F T := by
  simp only [firstColsCoord_def, firstColsJetPairing_smul, smul_comm s]

/-- **Schur-matrix relation of first-column coordinates.** If the two-sided substitution
`X_τ ↦ A τ * X_τ * diag(1, B τ)` sends `F'` to `s • F`, then applying `X_τ ↦ A τ * X_τ * B τ` to
the `T`-th Schur combination of `firstColsCoord μ hN hμ F'` produces
`s • firstColsCoord μ hN hμ F T`. -/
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
          prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ) T U • firstColsCoord μ hN hμ F' U) =
      s • firstColsCoord μ hN hμ F T := by
  simp only [firstColsCoord_def, smul_comm _ (∏ τ : Φ, hookNumber K (μ τ) (hN τ) (hμ τ))⁻¹,
    ← Finset.smul_sum, map_smul]
  rw [familyMvPolynomialSubst_firstColsJetPairing μ hμ A B hsubst T, smul_comm]

end DualWeylModule

end TauCeti
