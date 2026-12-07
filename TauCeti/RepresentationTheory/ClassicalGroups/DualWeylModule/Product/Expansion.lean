/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep

import Mathlib.Topology.Algebra.Monoid
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace

/-!
# Multi-place bideterminant expansion, uniqueness, polynomiality, and continuity

For a finite index type `Φ` of places, dimensions `N, N', n : Φ → ℕ`, and Young diagrams
`μ : Φ → YoungDiagram` with `(μ τ).colLen 0 ≤ n τ`, this file establishes the multi-place
polynomial-model properties of `TauCeti.DualWeylModule.prodSchurMatrix` over any commutative ring
`R`:

* **Multi-place bideterminants**: `prodBideterminant R μ hμ T` is the product over `τ : Φ` of the
  standard bideterminants `bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))` in disjoint sets of
  variables `Σ τ : Φ, Fin (N τ) × Fin (n τ)`.
* **Expansion and uniqueness**: left multiplication `prodMvPolynomialMulLeft z` expands
  `prodBideterminant R μ hμ T` as a linear combination of the linearly independent family
  `prodBideterminant R μ hμ` (by `linearIndependent_prod_rename_bideterminant_ssytFilling`) with
  coefficients `prodSchurMatrix μ z T U` (`prodMvPolynomialMulLeft_prodBideterminant`), and this
  expansion uniquely characterizes `prodSchurMatrix μ z` (`prodSchurMatrix_eq_iff`). Splitting off
  `d τ` full columns of height `N τ` at each place gives the determinant-normalized expansion and
  uniqueness (`prodBideterminant_eq_prod_pow_mul`, `submatrix_prodSchurMatrix_eq_iff`,
  `prodMvPolynomialMulLeft_prodBideterminant_eq_prod_pow_mul`).
* **Integer polynomiality, continuity, and conjugate transpose**: the entries of
  `prodSchurMatrix μ z` are evaluations of universal integer polynomials
  (`map_prodSchurMatrix_mvPolynomialX`), `prodSchurMatrix μ` is continuous over any topological
  commutative ring (`continuous_prodSchurMatrix`), and
  `(prodSchurMatrix μ z)ᴴ = (prodSchurMatrix μ (fun τ ↦ (z τ).map star))ᵀ`
  (`conjTranspose_prodSchurMatrix`).

## Main definitions

* `TauCeti.DualWeylModule.prodBideterminant`: product of one-place standard bideterminants in
  disjoint variable blocks indexed by `Σ τ : Φ, Fin (N τ) × Fin (n τ)`.
* `TauCeti.DualWeylModule.prodMvPolynomialMulLeft`: multi-place left matrix action
  `(z y)_{(τ, b), i} = ∑ a, z τ b a * y_{(τ, a), i}` on `MvPolynomial`.

## Main results

* `TauCeti.DualWeylModule.prodBideterminant_def`: defining product formula for
  `prodBideterminant`.
* `TauCeti.DualWeylModule.prodMvPolynomialMulLeft_X`,
  `TauCeti.DualWeylModule.prodMvPolynomialMulLeft_rename`: evaluation of `prodMvPolynomialMulLeft`
  on variables and on single-place renamed polynomials.
* `TauCeti.DualWeylModule.prodMvPolynomialMulLeft_prodBideterminant`: expansion of
  `prodMvPolynomialMulLeft z (prodBideterminant R μ hμ T)` via `prodSchurMatrix μ z`.
* `TauCeti.DualWeylModule.prodSchurMatrix_eq_iff`: uniqueness characterization of
  `prodSchurMatrix μ z`.
* `TauCeti.DualWeylModule.prodBideterminant_eq_prod_pow_mul`: factoring `d τ` full columns of
  height `N τ` out of `prodBideterminant` as a product of powers of full-row minors.
* `TauCeti.DualWeylModule.submatrix_prodSchurMatrix_eq_iff`,
  `TauCeti.DualWeylModule.prodMvPolynomialMulLeft_prodBideterminant_eq_prod_pow_mul`:
  determinant-normalized multi-place expansion and uniqueness with full columns split off.
* `TauCeti.DualWeylModule.map_prodSchurMatrix_mvPolynomialX`: `prodSchurMatrix μ z` is obtained by
  evaluating the universal integer-polynomial multi-place Schur matrix at `z`.
* `TauCeti.DualWeylModule.continuous_prodSchurMatrix`: continuity of `prodSchurMatrix μ` over any
  topological commutative ring.
* `TauCeti.DualWeylModule.conjTranspose_prodSchurMatrix`: conjugate transpose identity for
  `prodSchurMatrix μ z` over any commutative star ring.

## References

* C. De Concini, D. Eisenbud, and C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129–165.
* K. Akin, D. A. Buchsbaum, and J. Weyman, *Schur functors and Schur complexes*, Adv. Math.
  **44** (1982), 207–278.

Adapted from `src/Lib/GLn/SchurModule/SchurMatrix.lean` (`New.sum_schur_smul_nablaBasis`,
`New.GL.schur_eq_of_expansion`, `New.continuous_schur`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

section MulLeft

variable {R : Type*} [CommSemiring R]

/-- The multi-place left matrix action `(z y)_{(τ, b), i} = ∑ a, z τ b a * y_{(τ, a), i}` as an
`R`-algebra homomorphism on `MvPolynomial`. -/
noncomputable def prodMvPolynomialMulLeft {Φ : Type*} {N N' n : Φ → ℕ}
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    MvPolynomial (Σ τ : Φ, Fin (N' τ) × Fin (n τ)) R →ₐ[R]
      MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R :=
  aeval fun p ↦ ∑ a : Fin (N p.fst), C (z p.fst p.snd.fst a) * X ⟨p.fst, a, p.snd.snd⟩

@[simp]
theorem prodMvPolynomialMulLeft_X {Φ : Type*} {N N' n : Φ → ℕ}
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (p : Σ τ : Φ, Fin (N' τ) × Fin (n τ)) :
    prodMvPolynomialMulLeft z (X p) =
      ∑ a : Fin (N p.fst), C (z p.fst p.snd.fst a) * X ⟨p.fst, a, p.snd.snd⟩ :=
  aeval_X _ p

/-- On variables from a single place `τ`, `prodMvPolynomialMulLeft z` agrees with the one-place
action `mvPolynomialMulLeft (z τ)`. -/
@[simp]
theorem prodMvPolynomialMulLeft_rename {Φ : Type*} {N N' n : Φ → ℕ}
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) (τ : Φ)
    (f : MvPolynomial (Fin (N' τ) × Fin (n τ)) R) :
    prodMvPolynomialMulLeft z (rename (Sigma.mk τ) f) =
      rename (Sigma.mk τ) (mvPolynomialMulLeft (z τ) f) := by
  have h : (prodMvPolynomialMulLeft (n := n) z).comp (rename (Sigma.mk τ)) =
      (rename (Sigma.mk τ)).comp (mvPolynomialMulLeft (z τ)) := by
    apply MvPolynomial.algHom_ext
    intro ⟨b, i⟩
    simp [mvPolynomialMulLeft_X, map_sum, map_mul]
  exact AlgHom.congr_fun h f

end MulLeft

section Expansion

variable {R : Type*} [CommRing R]

/-- The multi-place standard bideterminant `∏ τ, b_{T τ}(y_τ)` in the polynomial ring with
disjoint variable blocks indexed by `Σ τ : Φ, Fin (N τ) × Fin (n τ)`. -/
noncomputable def prodBideterminant (R : Type*) [CommRing R] {Φ : Type*} [Fintype Φ]
    {N n : Φ → ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R :=
  ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ)))

/-- Defining product formula for `prodBideterminant`. -/
theorem prodBideterminant_def (R : Type*) [CommRing R] {Φ : Type*} [Fintype Φ]
    {N n : Φ → ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    prodBideterminant R μ hμ T =
      ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))) := by
  rfl

/-- **Multi-place bideterminant expansion.** Left multiplication by `z` expands
`prodBideterminant R μ hμ T` as a linear combination of the multi-place standard bideterminants
`prodBideterminant R μ hμ U` with coefficients `prodSchurMatrix μ z T U`. -/
theorem prodMvPolynomialMulLeft_prodBideterminant {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N N' n : Φ → ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) (T : ∀ τ, BoundedSSYT (N' τ) (μ τ)) :
    prodMvPolynomialMulLeft z (prodBideterminant R μ hμ T) =
      ∑ U, prodSchurMatrix μ z T U • prodBideterminant R μ hμ U := by
  simp only [prodBideterminant_def, map_prod, prodMvPolynomialMulLeft_rename,
    mvPolynomialMulLeft_bideterminant, map_sum, map_smul]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  simp only [prodSchurMatrix_apply, smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]

/-- **Uniqueness of the multi-place Schur matrix.** Over any commutative ring `R`,
`prodSchurMatrix μ z` is the unique matrix `A` satisfying the multi-place bideterminant expansion
`prodMvPolynomialMulLeft z (prodBideterminant R μ hμ T) = ∑ U, A T U • prodBideterminant R μ hμ U`
for every multi-place tableau `T`. -/
theorem prodSchurMatrix_eq_iff {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N N' n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R}
    {A : Matrix (∀ τ, BoundedSSYT (N' τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) R} :
    prodSchurMatrix μ z = A ↔
      ∀ T, prodMvPolynomialMulLeft z (prodBideterminant R μ hμ T) =
        ∑ U, A T U • prodBideterminant R μ hμ U := by
  refine ⟨fun h T ↦ h ▸ prodMvPolynomialMulLeft_prodBideterminant μ hμ z T, fun h ↦ ?_⟩
  ext T U
  have hsum : ∑ V, (prodSchurMatrix μ z T V - A T V) • prodBideterminant R μ hμ V = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← prodMvPolynomialMulLeft_prodBideterminant μ hμ z,
      ← h T, sub_self]
  exact sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp
      (linearIndependent_prod_rename_bideterminant_ssytFilling (R := R) N n μ hμ) _ hsum U)

/-- **Multi-place bideterminant with full columns factored out.** If `ν τ` is `μ τ` with `d τ`
columns of full height `N τ` prepended at each place `τ`, then `prodBideterminant R ν _ V` equals
the product of the `d τ`-th powers of the full-row minors `Δ_τ(y_τ)` times the multi-place
bideterminant of shape `μ` obtained by deleting the full columns at every place. -/
theorem prodBideterminant_eq_prod_pow_mul {Φ : Type*} [Fintype Φ] {N n : Φ → ℕ}
    {μ ν : Φ → YoungDiagram} {d : Φ → ℕ} (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ) (hN : ∀ τ, N τ ≤ n τ)
    (V : ∀ τ, BoundedSSYT (N τ) (ν τ)) :
    prodBideterminant R ν (fun τ ↦ (hν τ).trans (hN τ)) V =
      (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (hN τ))) ^ d τ) *
        prodBideterminant R μ (fun τ ↦ (hμ τ).trans (hN τ))
          (Equiv.piCongrRight (fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)) V) := by
  simp only [prodBideterminant_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [bideterminant_ssytFilling_eq_pow_mul (hμ τ) (hν τ) (h τ) (hN τ), map_mul, map_pow,
    Equiv.piCongrRight_apply, Pi.map_apply]

/-- **Uniqueness of the multi-place Schur matrix with full columns split off.** If `ν τ` is `μ τ`
with `d τ` columns of full height `N τ` prepended at each place `τ`, and `e` deletes the full
columns at every place, then `(prodSchurMatrix ν z).submatrix id e.symm` is the unique matrix `A`
satisfying the determinant-normalized multi-place bideterminant expansion
`b_T(z y) = (∏ τ, Δ_τ(y_τ) ^ d τ) * ∑ U, A T U • b_U(y)` for every multi-place tableau `T`. -/
theorem submatrix_prodSchurMatrix_eq_iff {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N N' n : Φ → ℕ}
    {μ ν : Φ → YoungDiagram} {d : Φ → ℕ} (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ) (hN : ∀ τ, N τ ≤ n τ)
    {z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R}
    {A : Matrix (∀ τ, BoundedSSYT (N' τ) (ν τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) R} :
    (prodSchurMatrix ν z).submatrix id
        (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm = A ↔
      ∀ T, prodMvPolynomialMulLeft z (prodBideterminant R ν (fun τ ↦ (hν τ).trans (hN τ)) T) =
        (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (hN τ))) ^ d τ) *
          ∑ U, A T U • prodBideterminant R μ (fun τ ↦ (hμ τ).trans (hN τ)) U := by
  let e := Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)
  have hA (T : ∀ τ, BoundedSSYT (N' τ) (ν τ)) :
      (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (hN τ))) ^ d τ) *
          ∑ U, A T U • prodBideterminant R μ (fun τ ↦ (hμ τ).trans (hN τ)) U =
        ∑ V, A.submatrix id e T V • prodBideterminant R ν (fun τ ↦ (hν τ).trans (hN τ)) V := by
    rw [Finset.mul_sum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    rw [prodBideterminant_eq_prod_pow_mul hμ hν h hN, submatrix_apply, id, mul_smul_comm]
  simp only [hA, ← prodSchurMatrix_eq_iff ν (fun τ ↦ (hν τ).trans (hN τ))]
  constructor
  · rintro rfl
    ext T V
    simp [e]
  · intro hS
    ext T U
    simp [e, hS]

/-- **Multi-place bideterminant expansion with full columns split off.** If `ν τ` is `μ τ` with
`d τ` columns of full height `N τ` prepended at each place `τ`, then left multiplication by `z`
expands `prodBideterminant R ν _ T` as the product of the `d τ`-th powers of the full-row minors
times the linear combination of `prodBideterminant R μ _ U` with coefficients
`prodSchurMatrix ν z T (e.symm U)`. -/
theorem prodMvPolynomialMulLeft_prodBideterminant_eq_prod_pow_mul {Φ : Type*} [Fintype Φ]
    [DecidableEq Φ] {N N' n : Φ → ℕ} {μ ν : Φ → YoungDiagram} {d : Φ → ℕ}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ) (hN : ∀ τ, N τ ≤ n τ)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) (T : ∀ τ, BoundedSSYT (N' τ) (ν τ)) :
    prodMvPolynomialMulLeft z (prodBideterminant R ν (fun τ ↦ (hν τ).trans (hN τ)) T) =
      (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (hN τ))) ^ d τ) *
        ∑ U, prodSchurMatrix ν z T
            ((Equiv.piCongrRight fun τ ↦
              BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm U) •
          prodBideterminant R μ (fun τ ↦ (hμ τ).trans (hN τ)) U := by
  simpa only [submatrix_apply, id] using (submatrix_prodSchurMatrix_eq_iff hμ hν h hN).mp rfl T

end Expansion

section PolynomialityAndContinuity

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] {N N' : Φ → ℕ}

/-- **Integer polynomiality of multi-place Schur matrices.** The entries of `prodSchurMatrix μ z`
are obtained by evaluating the universal integer-polynomial multi-place Schur matrix at the entries
of `z`. -/
theorem map_prodSchurMatrix_mvPolynomialX (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (prodSchurMatrix μ fun τ ↦
        Matrix.of fun b a ↦ (X (⟨τ, b, a⟩ : Σ τ : Φ, Fin (N' τ) × Fin (N τ)) :
          MvPolynomial (Σ τ : Φ, Fin (N' τ) × Fin (N τ)) ℤ)).map
        (aeval fun ⟨τ, b, a⟩ ↦ z τ b a) =
      prodSchurMatrix μ z := by
  have h := prodSchurMatrix_map μ
    (aeval (R := ℤ) fun ⟨τ, b, a⟩ ↦ z τ b a).toRingHom
    (fun τ ↦ Matrix.of fun b a ↦ (X (⟨τ, b, a⟩ : Σ τ : Φ, Fin (N' τ) × Fin (N τ)) :
      MvPolynomial (Σ τ : Φ, Fin (N' τ) × Fin (N τ)) ℤ))
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [h]
  congr 1
  ext τ b a
  simp

/-- **Continuity of multi-place Schur matrices.** Over any topological commutative ring,
`prodSchurMatrix μ` depends continuously on the family of matrices `z`. -/
theorem continuous_prodSchurMatrix [TopologicalSpace R] [IsTopologicalSemiring R]
    (μ : Φ → YoungDiagram) :
    Continuous (prodSchurMatrix (R := R) (N := N) (N' := N') μ) := by
  refine continuous_pi fun T ↦ continuous_pi fun U ↦ ?_
  simp only [prodSchurMatrix_apply]
  have h : ∀ τ : Φ, Continuous (fun z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R ↦
      schurMatrix (μ τ) (z τ) (T τ) (U τ)) := fun τ ↦
    ((continuous_apply (U τ)).comp ((continuous_apply (T τ)).comp
      (continuous_schurMatrix (R := R) (N := N τ) (N' := N' τ) (μ τ)))).comp (continuous_apply τ)
  fun_prop

/-- The conjugate transpose of a multi-place Schur matrix is the transpose of the multi-place Schur
matrix of the entrywise conjugate family, over any commutative star ring `R`. -/
theorem conjTranspose_prodSchurMatrix [StarRing R] (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (prodSchurMatrix μ z)ᴴ = (prodSchurMatrix μ (fun τ ↦ (z τ).map star))ᵀ := by
  have h (w : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
      prodSchurMatrix μ w = kroneckerPi fun τ ↦ schurMatrix (μ τ) (w τ) := by
    ext T U; simp
  simp only [h, conjTranspose_kroneckerPi, transpose_kroneckerPi, conjTranspose_schurMatrix]

end PolynomialityAndContinuity

end TauCeti.DualWeylModule
