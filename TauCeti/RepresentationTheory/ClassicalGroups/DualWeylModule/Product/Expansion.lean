/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.Monoid

/-!
# Multi-place bideterminant expansion, uniqueness, polynomiality, and continuity

For a finite index type `Φ` of places, dimensions `N, N', n : Φ → ℕ`, and Young diagrams
`μ : Φ → YoungDiagram` with `(μ τ).colLen 0 ≤ n τ`, this file establishes the multi-place
polynomial-model properties of `TauCeti.DualWeylModule.prodSchurMatrix` over any commutative ring
`R`:

* **Multi-place bideterminants**: `prodBideterminant R μ hμ T` is the product over `τ : Φ` of the
  standard bideterminants `bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))` in disjoint sets of
  variables `Σ τ : Φ, Fin (N τ) × Fin (n τ)`.
* **Linear independence**: the family `prodBideterminant R μ hμ` is `R`-linearly independent over
  every commutative ring `R` (`linearIndependent_prodBideterminant`), proved by induction on `Φ`
  using the ring-independent one-place result `linearIndependent_bideterminant_ssytFilling`.
* **Expansion and uniqueness**: left multiplication `prodMvPolynomialMulLeft z` expands
  `prodBideterminant R μ hμ T` as a linear combination of the linearly independent family
  `prodBideterminant R μ hμ` with coefficients `prodSchurMatrix μ z T U`
  (`prodMvPolynomialMulLeft_prodBideterminant`), and this expansion uniquely characterizes
  `prodSchurMatrix μ z` (`prodSchurMatrix_eq_iff`). Splitting off `d τ` full columns of height
  `N τ` at each place gives the determinant-normalized expansion and uniqueness
  (`prodBideterminant_eq_prod_pow_mul`, `submatrix_prodSchurMatrix_eq_iff`,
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
* `TauCeti.DualWeylModule.linearIndependent_prodBideterminant`: `prodBideterminant R μ hμ` is
  linearly independent over every commutative ring `R`.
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

/-- Canonical equivalence splitting a dependent sum over `Option Φ` into the `none` fiber and the
dependent sum over `Φ`. -/
private def sigmaOptionEquivSum {Φ : Type*} (p : Option Φ → Type*) :
    (Σ τ : Option Φ, p τ) ≃ p none ⊕ (Σ τ : Φ, p (some τ)) where
  toFun
    | ⟨none, x⟩ => Sum.inl x
    | ⟨some τ, x⟩ => Sum.inr ⟨τ, x⟩
  invFun
    | Sum.inl x => ⟨none, x⟩
    | Sum.inr ⟨τ, x⟩ => ⟨some τ, x⟩
  left_inv
    | ⟨none, _⟩ => rfl
    | ⟨some _, _⟩ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

@[local simp]
private theorem sigmaOptionEquivSum_none {Φ : Type*} (p : Option Φ → Type*) (x : p none) :
    sigmaOptionEquivSum p ⟨none, x⟩ = Sum.inl x := rfl

@[local simp]
private theorem sigmaOptionEquivSum_some {Φ : Type*} (p : Option Φ → Type*) (τ : Φ)
    (x : p (some τ)) :
    sigmaOptionEquivSum p ⟨some τ, x⟩ = Sum.inr ⟨τ, x⟩ := rfl

/-- Splitting a multi-place bideterminant over `Option Φ` along `sumAlgEquiv`: under
`sigmaOptionEquivSum`, `prodBideterminant R μ hμ T` becomes the `none`-place bideterminant scaled
by the `some`-places bideterminant. -/
private theorem sumAlgEquiv_rename_prodBideterminant (R : Type*) [CommRing R] {Φ : Type*}
    [Fintype Φ] {N n : Option Φ → ℕ} (μ : Option Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (T : ∀ τ : Option Φ, BoundedSSYT (N τ) (μ τ)) :
    let S := MvPolynomial (Σ τ : Φ, Fin ((N ∘ some) τ) × Fin ((n ∘ some) τ)) R
    ((renameEquiv R (sigmaOptionEquivSum (fun τ ↦ Fin (N τ) × Fin (n τ)))).trans
        (sumAlgEquiv R _ _))
        (prodBideterminant R (N := N) μ hμ T) =
      prodBideterminant R (N := N ∘ some) (n := n ∘ some) (μ ∘ some)
        (fun τ ↦ hμ (some τ)) (fun τ ↦ T (some τ)) •
        bideterminant S (μ none) (hμ none) (ssytFilling (T none)) := by
  intro S
  simp only [prodBideterminant_def, Fintype.prod_option, map_mul, AlgEquiv.trans_apply,
    renameEquiv_apply, rename_rename, map_prod]
  have hnone_eq :
      sigmaOptionEquivSum (fun τ ↦ Fin (N τ) × Fin (n τ)) ∘
        @Sigma.mk _ (fun τ ↦ Fin (N τ) × Fin (n τ)) none = Sum.inl := funext fun _ ↦ rfl
  have hsome_eq : ∀ τ : Φ,
      sigmaOptionEquivSum (fun τ ↦ Fin (N τ) × Fin (n τ)) ∘
        @Sigma.mk _ (fun τ ↦ Fin (N τ) × Fin (n τ)) (some τ) =
          Sum.inr ∘ @Sigma.mk _ (fun τ' ↦ Fin ((N ∘ some) τ') × Fin ((n ∘ some) τ')) τ :=
    fun _ ↦ funext fun _ ↦ rfl
  have hnone : sumAlgEquiv R _ _ (rename (sigmaOptionEquivSum (fun τ ↦ Fin (N τ) × Fin (n τ)) ∘
      @Sigma.mk _ (fun τ ↦ Fin (N τ) × Fin (n τ)) none)
      (bideterminant R (μ none) (hμ none) (ssytFilling (T none)))) =
      bideterminant S (μ none) (hμ none) (ssytFilling (T none)) := by
    rw [hnone_eq]
    simpa only [S, Function.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mapAlgHom_apply,
      map_bideterminant]
      using AlgHom.congr_fun (sumAlgEquiv_comp_rename_inl R (Fin (N none) × Fin (n none))
        (Σ τ : Φ, Fin (N (some τ)) × Fin (n (some τ))))
        (bideterminant R (μ none) (hμ none) (ssytFilling (T none)))
  have hsome : ∀ τ : Φ, sumAlgEquiv R _ _ (rename
      (sigmaOptionEquivSum (fun τ ↦ Fin (N τ) × Fin (n τ)) ∘
        @Sigma.mk _ (fun τ ↦ Fin (N τ) × Fin (n τ)) (some τ))
      (bideterminant R (μ (some τ)) (hμ (some τ)) (ssytFilling (T (some τ))))) =
      C (rename (Sigma.mk τ)
        (bideterminant R (μ (some τ)) (hμ (some τ)) (ssytFilling (T (some τ))))) := fun τ ↦ by
    rw [hsome_eq τ, ← rename_rename]
    exact AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr R (Fin (N none) × Fin (n none))
      (Σ τ : Φ, Fin (N (some τ)) × Fin (n (some τ))))
      (rename (Sigma.mk τ)
        (bideterminant R (μ (some τ)) (hμ (some τ)) (ssytFilling (T (some τ)))))
  rw [hnone]
  simp_rw [hsome]
  simp only [← map_prod, smul_eq_C_mul, Function.comp_apply]
  exact mul_comm _ _

/-- Induction step for `linearIndependent_prodBideterminant`: adjoining a new place `none`
preserves linear independence of multi-place standard bideterminants over any commutative ring. -/
private theorem linearIndependent_prodBideterminant_option (R : Type*) [CommRing R] {Φ : Type*}
    [Fintype Φ] {N n : Option Φ → ℕ} (μ : Option Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (ih : LinearIndependent R (prodBideterminant R (N := N ∘ some) (n := n ∘ some)
      (μ ∘ some) (fun τ ↦ hμ (some τ)))) :
    LinearIndependent R (prodBideterminant R (N := N) μ hμ) := by
  classical
  let p := fun τ : Option Φ ↦ Fin (N τ) × Fin (n τ)
  let S := MvPolynomial (Σ τ : Φ, Fin ((N ∘ some) τ) × Fin ((n ∘ some) τ)) R
  let φ : MvPolynomial (Σ τ : Option Φ, Fin (N τ) × Fin (n τ)) R ≃ₐ[R]
      MvPolynomial (Fin (N none) × Fin (n none)) S :=
    (renameEquiv R (sigmaOptionEquivSum p)).trans (sumAlgEquiv R _ _)
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hφ := congrArg φ hg; rw [map_sum, map_zero] at hφ
  have hterm : ∀ T, φ (g T • prodBideterminant R (N := N) μ hμ T) =
      (g T • prodBideterminant R (N := N ∘ some) (n := n ∘ some) (μ ∘ some)
        (fun τ ↦ hμ (some τ)) (fun τ ↦ T (some τ))) •
        bideterminant S (μ none) (hμ none) (ssytFilling (T none)) := fun T ↦ by
    rw [map_smul, sumAlgEquiv_rename_prodBideterminant R μ hμ T, smul_assoc]
  simp_rw [hterm] at hφ
  let eT := (Equiv.piOptionEquivProd (β := fun τ ↦ BoundedSSYT (N τ) (μ τ))).symm
  rw [← Fintype.sum_equiv eT _ _ (fun _ ↦ rfl), Fintype.sum_prod_type] at hφ
  have hφ' : ∑ T₀, (∑ T', g (eT (T₀, T')) • prodBideterminant R (N := N ∘ some) (n := n ∘ some)
      (μ ∘ some) (fun τ ↦ hμ (some τ)) T') •
      bideterminant S (μ none) (hμ none) (ssytFilling T₀) = 0 := by
    simpa only [Finset.sum_smul, eT, Equiv.piOptionEquivProd_symm_apply] using hφ
  have hinner := (Fintype.linearIndependent_iff.mp
    (linearIndependent_bideterminant_ssytFilling S (N none) (μ none) (hμ none))) _ hφ'
  intro T
  have hcoef := (Fintype.linearIndependent_iff.mp ih)
    (fun T' ↦ g (eT (T none, T'))) (hinner (T none)) (fun τ ↦ T (some τ))
  have heq : eT (T none, fun τ ↦ T (some τ)) = T := by ext τ; cases τ <;> rfl
  rwa [heq] at hcoef

/-- **Linear independence of multi-place standard bideterminants over every commutative ring.** -/
theorem linearIndependent_prodBideterminant (R : Type*) [CommRing R] {Φ : Type*} [Fintype Φ]
    {N n : Φ → ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    LinearIndependent R (prodBideterminant R (N := N) μ hμ) := by
  revert N n μ hμ
  refine Fintype.induction_empty_option (P := fun Φ _ ↦ ∀ {N n : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ), LinearIndependent R (prodBideterminant R (N := N) μ hμ))
    ?_ ?_ ?_ Φ
  · intro α β _ e ih N n μ hμ
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    let eσ := Equiv.sigmaCongrLeft (β := fun τ : β ↦ Fin (N τ) × Fin (n τ)) e
    let eT := Equiv.piCongrLeft (fun τ ↦ BoundedSSYT (N τ) (μ τ)) e
    have hcomp : prodBideterminant R (N := N) μ hμ ∘ eT =
        (renameEquiv R eσ).toLinearEquiv ∘
          prodBideterminant R (N := N ∘ e) (n := n ∘ e) (μ ∘ e) (fun τ ↦ hμ (e τ)) := by
      funext T
      simp only [Function.comp_apply, prodBideterminant_def, AlgEquiv.toLinearEquiv_apply,
        renameEquiv_apply, map_prod, rename_rename]
      exact (Fintype.prod_equiv e _ _ fun τ ↦ by
        have heσ : (eσ ∘ @Sigma.mk _ (fun τ ↦ Fin (N (e τ)) × Fin (n (e τ))) τ) =
            @Sigma.mk _ (fun τ ↦ Fin (N τ) × Fin (n τ)) (e τ) := funext fun _ ↦ rfl
        have heT : eT T (e τ) = T τ :=
          Equiv.piCongrLeft_apply_apply (fun τ ↦ BoundedSSYT (N τ) (μ τ)) e T τ
        rw [heσ, heT]).symm
    have hli : LinearIndependent R (prodBideterminant R (N := N) μ hμ ∘ eT) := by
      rw [hcomp]
      exact (ih (N := N ∘ e) (n := n ∘ e) (μ ∘ e) (fun τ ↦ hμ (e τ))).map'
        (renameEquiv R eσ).toLinearEquiv.toLinearMap
        (LinearMap.ker_eq_bot.mpr (renameEquiv R eσ).injective)
    exact (linearIndependent_equiv eT).mp hli
  · intro N n μ hμ; rw [linearIndependent_iff']; intro s g hg T hT
    have h1 : (∑ U ∈ s, g U • (1 : MvPolynomial (Σ τ : PEmpty, Fin (N τ) × Fin (n τ)) R)) = 0 := by
      simpa [prodBideterminant_def] using hg
    have hev := congrArg (eval 0) h1
    simp only [map_sum, smul_eq_C_mul, eval_C, mul_one, map_zero] at hev
    have hs : s = {T} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hT, fun U _ ↦ funext fun τ ↦ τ.elim⟩
    simpa [hs] using hev
  · intro _ _ ih N n μ hμ
    exact linearIndependent_prodBideterminant_option R μ hμ
      (ih (N := N ∘ some) (n := n ∘ some) (μ ∘ some) (fun τ ↦ hμ (some τ)))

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
    (Fintype.linearIndependent_iff.mp (linearIndependent_prodBideterminant R μ hμ) _ hsum U)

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
  rw [bideterminant_ssytFilling_eq_pow_mul (hμ τ) (hν τ) (h τ) (hN τ), map_mul, map_pow]
  rfl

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
