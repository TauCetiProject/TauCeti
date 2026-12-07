/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Basis

/-!
# Multi-place dual Weyl modules and the product bideterminant basis

For a finite family of places (colours) `τ : Φ`, row counts `N : Φ → ℕ`, column counts
`n : Φ → ℕ`, and column degrees `d : ∀ τ, Fin (n τ) → ℕ`, this file defines the multi-place
dual Weyl module `TauCeti.multiDualWeylModule R N d` inside
`MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R`: the polynomials that are homogeneous of degree
`d τ s` in column `s` at every place `τ`, and invariant under the column operation
`x_τ ↦ x_τ · (1 + T · e_{st})` (`TauCeti.DualWeylModule.multiColumnOperation`) for every `τ`
and `s < t`, leaving all other places fixed.

When `d τ s = (μ τ).rowLen s` for a family of Young diagrams `μ : Φ → YoungDiagram` with
`(μ τ).colLen 0 ≤ n τ`, the products of bideterminants of fillings of `μ τ` lie in
`multiDualWeylModule R N d`, and the products of standard bideterminants indexed by
`T : ∀ τ, BoundedSSYT (N τ) (μ τ)` form an `R`-basis over every commutative ring `R`
(`TauCeti.DualWeylModule.multiStandardBasis`).

The basis theorem is proved by induction on `Fintype.card Φ` (via `Fin k` and
`MvPolynomial.sumAlgEquiv`), applying the one-place basis theorem
`TauCeti.DualWeylModule.standardBasis` over the polynomial ring in the remaining places.

## Main definitions

* `TauCeti.DualWeylModule.multiColumnOperation`: the column operation `x_τ ↦ x_τ · (1 + T · e_{st})`
  at a single place `τ : Φ`, fixing all other places.
* `TauCeti.multiDualWeylModule`: the multi-place dual Weyl module `∇_R(N, d)`.
* `TauCeti.DualWeylModule.sigmaFinSuccEquiv`, `TauCeti.DualWeylModule.splitPlaceAlgEquiv`:
  splitting `Fin (k + 1)` places into place `0` over the polynomial ring in the tail `Fin k` places.
* `TauCeti.DualWeylModule.multiStandardBasis`: the `R`-basis of `multiDualWeylModule` formed by
  products of standard bideterminants over `τ : Φ`.

## Main results

* `TauCeti.DualWeylModule.multiColumnOperation_def`,
  `TauCeti.DualWeylModule.multiColumnOperation_X`,
  `TauCeti.DualWeylModule.multiColumnOperation_rename_same`,
  `TauCeti.DualWeylModule.multiColumnOperation_rename_ne`: defining formula, action on variables,
  and behavior on single-place polynomials.
* `TauCeti.mem_multiDualWeylModule`: characterizing membership in `multiDualWeylModule`.
* `TauCeti.DualWeylModule.rename_mem_multiDualWeylModule`,
  `TauCeti.DualWeylModule.prod_rename_mem_multiDualWeylModule`,
  `TauCeti.DualWeylModule.prod_rename_bideterminant_mem_multiDualWeylModule`: single-place
  embeddings, products of one-place dual Weyl vectors, and products of bideterminants of arbitrary
  fillings lie in `multiDualWeylModule`.
* `TauCeti.DualWeylModule.splitPlaceAlgEquiv_rename_zero`,
  `TauCeti.DualWeylModule.splitPlaceAlgEquiv_rename_succ`,
  `TauCeti.DualWeylModule.splitPlaceAlgEquiv_prod_rename`,
  `TauCeti.DualWeylModule.splitPlaceAlgEquiv_symm_monomial`,
  `TauCeti.DualWeylModule.coeff_coeff_splitPlaceAlgEquiv`,
  `TauCeti.DualWeylModule.splitPlaceAlgEquiv_mem_dualWeylModule`,
  `TauCeti.DualWeylModule.map_multiColumnOperation_splitPlaceAlgEquiv`,
  `TauCeti.DualWeylModule.repr_mem_multiDualWeylModule_of_splitPlaceAlgEquiv`,
  `TauCeti.DualWeylModule.rename_mem_multiDualWeylModule_equiv_iff`: splitting and reindexing
  compatibility for `multiDualWeylModule`.
* `TauCeti.DualWeylModule.linearIndependent_prod_rename_bideterminant_ssytFilling_fin`,
  `TauCeti.DualWeylModule.linearIndependent_prod_rename_bideterminant_ssytFilling`,
  `TauCeti.DualWeylModule.multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling_fin`,
  `TauCeti.DualWeylModule.multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling`:
  products of standard bideterminants are linearly independent and span `multiDualWeylModule`
  over every commutative ring `R`.
* `TauCeti.DualWeylModule.multiStandardBasis_apply`: value of `multiStandardBasis` at a family
  of bounded semistandard tableaux.

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129–165.

Adapted from `New.GL.minorProduct_mem_nabla` and `New.GL.exists_isStdMinorFamily` in
`src/Lib/GLn/SchurModule/MinorBasis.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, using the semistandard-tableau basis of
`TauCeti.DualWeylModule.Basis` in place of an abstract bordering family.
-/

public section

namespace TauCeti

open MvPolynomial Finset

namespace DualWeylModule

section Defs

variable (R : Type*) [CommSemiring R] {Φ : Type*} [DecidableEq Φ] {N n : Φ → ℕ}

/-- The **multi-place column operation** at place `τ : Φ` for columns `s, t : Fin (n τ)`: column
`t` at place `τ` is replaced by itself plus `T` times column `s` at place `τ`, while all variables
at other places are fixed. -/
noncomputable def multiColumnOperation (τ : Φ) (s t : Fin (n τ)) :
    MvPolynomial (Σ i : Φ, Fin (N i) × Fin (n i)) R →ₐ[R]
      Polynomial (MvPolynomial (Σ i : Φ, Fin (N i) × Fin (n i)) R) :=
  aeval fun p ↦ Polynomial.C (X p) +
    if h : p.1 = τ then
      if p.2.2 = h ▸ t then Polynomial.X * Polynomial.C (X ⟨τ, (h ▸ p.2.1, s)⟩) else 0
    else 0

/-- Unfolding lemma for `multiColumnOperation`. -/
theorem multiColumnOperation_def (τ : Φ) (s t : Fin (n τ)) :
    multiColumnOperation (N := N) R τ s t = aeval fun p ↦ Polynomial.C (X p) +
      if h : p.1 = τ then
        if p.2.2 = h ▸ t then Polynomial.X * Polynomial.C (X ⟨τ, (h ▸ p.2.1, s)⟩) else 0
      else 0 :=
  (rfl)

/-- Value of `multiColumnOperation` on a variable `X p`. -/
@[simp]
theorem multiColumnOperation_X (τ : Φ) (s t : Fin (n τ))
    (p : Σ i : Φ, Fin (N i) × Fin (n i)) :
    multiColumnOperation R τ s t (X p) = Polynomial.C (X p) +
      if h : p.1 = τ then
        if p.2.2 = h ▸ t then Polynomial.X * Polynomial.C (X ⟨τ, (h ▸ p.2.1, s)⟩) else 0
      else 0 :=
  aeval_X _ _

/-- `multiColumnOperation` at place `τ` acts as `columnOperation` on polynomials in the variables
of place `τ`. -/
theorem multiColumnOperation_rename_same (τ : Φ) (s t : Fin (n τ))
    (g : MvPolynomial (Fin (N τ) × Fin (n τ)) R) :
    multiColumnOperation (N := N) R τ s t (rename (Sigma.mk τ) g) =
      Polynomial.map (rename (Sigma.mk τ)).toRingHom (columnOperation R s t g) := by
  have h : (multiColumnOperation (N := N) R τ s t).comp (rename (Sigma.mk τ)) =
      (Polynomial.mapAlgHom (rename (Sigma.mk τ))).comp (columnOperation R s t) := by
    apply MvPolynomial.algHom_ext
    intro p
    by_cases hp : p.2 = t <;> simp [hp]
  exact AlgHom.congr_fun h g

/-- `multiColumnOperation` at place `τ` fixes polynomials in the variables of any other place
`τ' ≠ τ`. -/
theorem multiColumnOperation_rename_ne {τ τ' : Φ} (hτ : τ' ≠ τ) (s t : Fin (n τ))
    (g : MvPolynomial (Fin (N τ') × Fin (n τ')) R) :
    multiColumnOperation (N := N) R τ s t (rename (Sigma.mk τ') g) =
      Polynomial.C (rename (Sigma.mk τ') g) := by
  have h : (multiColumnOperation (N := N) R τ s t).comp (rename (Sigma.mk τ')) =
      (Polynomial.CAlgHom (R := R)
        (A := MvPolynomial (Σ i : Φ, Fin (N i) × Fin (n i)) R)).comp (rename (Sigma.mk τ')) := by
    apply MvPolynomial.algHom_ext
    intro p
    simp [hτ]
  exact AlgHom.congr_fun h g

end Defs

end DualWeylModule

open DualWeylModule

variable (R : Type*) [CommSemiring R] {Φ : Type*} [DecidableEq Φ] {N n : Φ → ℕ}

/-- The **multi-place dual Weyl module** `∇_R(N, d)` for a family of column degrees
`d : ∀ τ : Φ, Fin (n τ) → ℕ`: the polynomials over `R` in the variables `x_{τ,a,s}` that are
homogeneous of degree `d τ s` in column `s` at every place `τ`, and invariant under
`multiColumnOperation R τ s t` for every `τ` and `s < t`. -/
noncomputable def multiDualWeylModule (N : Φ → ℕ) (d : ∀ τ, Fin (n τ) → ℕ) :
    Submodule R (MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R) :=
  restrictSupport R {m | ∀ τ s, ∑ a : Fin (N τ), m ⟨τ, (a, s)⟩ = d τ s} ⊓
    ⨅ (τ : Φ) (s : Fin (n τ)) (t : Fin (n τ)) (_ : s < t),
      LinearMap.eqLocus (multiColumnOperation R τ s t).toLinearMap
        (Polynomial.CAlgHom (R := R)
          (A := MvPolynomial (Σ i : Φ, Fin (N i) × Fin (n i)) R)).toLinearMap

variable {R} {d : ∀ τ, Fin (n τ) → ℕ}
  {f : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R}

/-- Membership in `multiDualWeylModule`: every monomial has column degree `d τ s` at each place
`τ` and column `s`, and every `multiColumnOperation R τ s t` with `s < t` fixes `f`. -/
theorem mem_multiDualWeylModule :
    f ∈ multiDualWeylModule R N d ↔
      (∀ m ∈ f.support, ∀ τ s, ∑ a : Fin (N τ), m ⟨τ, (a, s)⟩ = d τ s) ∧
        ∀ (τ : Φ) (s t : Fin (n τ)), s < t → multiColumnOperation R τ s t f = Polynomial.C f := by
  simp [multiDualWeylModule, mem_restrictSupport_iff, Set.subset_def]

instance : SetLike.GradedMonoid (multiDualWeylModule R N : (∀ τ, Fin (n τ) → ℕ) → _) where
  one_mem := by
    rw [mem_multiDualWeylModule]
    refine ⟨fun m hm τ s ↦ ?_, fun τ s t _ ↦ by simp⟩
    have hm0 : m = 0 := by
      rw [mem_support_iff, coeff_one] at hm
      by_contra h
      exact hm (by simp [Ne.symm h])
    simp [hm0]
  mul_mem {d₁ d₂ f g} hf hg := by
    rw [mem_multiDualWeylModule] at hf hg ⊢
    refine ⟨fun m hm τ s ↦ ?_, fun τ s t hst ↦ by simp [hf.2 τ s t hst, hg.2 τ s t hst]⟩
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
    simp [Finset.sum_add_distrib, hf.1 m₁ hm₁ τ s, hg.1 m₂ hm₂ τ s]

namespace DualWeylModule

section ProdMem

variable {R : Type*} [CommSemiring R] {Φ : Type*} [DecidableEq Φ] {N n : Φ → ℕ}

/-- Embedding a one-place dual Weyl vector at place `τ` lands in `multiDualWeylModule` with
degree `d` at `τ` and `0` at all other places. -/
theorem rename_mem_multiDualWeylModule (τ : Φ) {d : Fin (n τ) → ℕ}
    {f : MvPolynomial (Fin (N τ) × Fin (n τ)) R} (hf : f ∈ dualWeylModule R (N τ) d) :
    rename (Sigma.mk τ) f ∈ multiDualWeylModule R N (Pi.single τ d) := by
  rw [mem_multiDualWeylModule]
  refine ⟨?_, ?_⟩
  · intro m hm τ' s
    rw [MvPolynomial.support_rename_of_injective sigma_mk_injective] at hm
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
    by_cases hτ : τ' = τ
    · subst hτ
      have harg : ∀ a : Fin (N τ'),
          Finsupp.mapDomain (fun p : Fin (N τ') × Fin (n τ') ↦
            (⟨τ', p⟩ : Σ i : Φ, Fin (N i) × Fin (n i))) m' ⟨τ', (a, s)⟩ = m' (a, s) := fun a ↦ by
        rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp [Finsupp.single_apply]
      rw [Pi.single_eq_same]
      simpa only [harg] using sum_apply_eq_of_mem_support hf hm' s
    · rw [Pi.single_eq_of_ne hτ, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro a _
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ ↦ hτ (congrArg Sigma.fst hp).symm
  · intro τ' s t hst
    by_cases hτ : τ' = τ
    · subst hτ
      rw [multiColumnOperation_rename_same, columnOperation_eq_C hf hst, Polynomial.map_C]
      rfl
    · exact multiColumnOperation_rename_ne R (Ne.symm hτ) s t f

/-- A product of one-place dual Weyl vectors at distinct places `τ : Φ` belongs to
`multiDualWeylModule R N d`. -/
theorem prod_rename_mem_multiDualWeylModule [Fintype Φ] {d : ∀ τ, Fin (n τ) → ℕ}
    {f : ∀ τ, MvPolynomial (Fin (N τ) × Fin (n τ)) R}
    (hf : ∀ τ, f τ ∈ dualWeylModule R (N τ) (d τ)) :
    (∏ τ : Φ, rename (Sigma.mk τ) (f τ)) ∈ multiDualWeylModule R N d := by
  have hsum : (∑ τ : Φ, Pi.single τ (d τ) : ∀ τ, Fin (n τ) → ℕ) = d := by
    ext τ s
    rw [Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_single τ (fun c _ hc ↦ by simp [Pi.single_eq_of_ne (Ne.symm hc)])
        (fun h ↦ absurd (Finset.mem_univ τ) h), Pi.single_eq_same]
  rw [← hsum]
  exact SetLike.prod_mem_graded (A := multiDualWeylModule R N) (fun τ ↦ Pi.single τ (d τ))
    (fun τ ↦ rename (Sigma.mk τ) (f τ))
    (fun τ _ ↦ rename_mem_multiDualWeylModule τ (hf τ))

/-- **Multi-place bideterminants lie in the multi-place dual Weyl module.** For any family of
Young diagrams `μ : Φ → YoungDiagram` with `(μ τ).colLen 0 ≤ n τ` and any family of fillings `T`,
the product of the bideterminants of `T τ` lies in
`multiDualWeylModule R N (fun τ s ↦ (μ τ).rowLen s)`. -/
theorem prod_rename_bideterminant_mem_multiDualWeylModule {R : Type*} [CommRing R] [Fintype Φ]
    {N n : Φ → ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (T : ∀ τ i j, (i, j) ∈ μ τ → Fin (N τ)) :
    (∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (T τ))) ∈
      multiDualWeylModule R N (fun τ s ↦ (μ τ).rowLen s) :=
  prod_rename_mem_multiDualWeylModule fun τ ↦ bideterminant_mem_dualWeylModule R (μ τ) (hμ τ) (T τ)

end ProdMem

section Basis

variable {R : Type*} [CommRing R]

/-- Equivalence splitting `Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)` into place `0` and the
remaining `k` places. -/
def sigmaFinSuccEquiv {k : ℕ} (N n : Fin (k + 1) → ℕ) :
    (Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)) ≃
      (Fin (N 0) × Fin (n 0)) ⊕ (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) where
  toFun p := Fin.cases (motive := fun τ ↦ Fin (N τ) × Fin (n τ) → _)
    Sum.inl (fun τ' q ↦ Sum.inr ⟨τ', q⟩) p.1 p.2
  invFun := Sum.elim (fun q ↦ ⟨0, q⟩) (fun q ↦ ⟨q.1.succ, q.2⟩)
  left_inv p := by rcases p with ⟨τ, q⟩; exact Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) τ q
  right_inv x := by rcases x with q | ⟨τ', q⟩ <;> rfl

/-- Splitting algebra equivalence for `k + 1` places into place `0` over the polynomial ring in the
remaining `k` places. -/
noncomputable def splitPlaceAlgEquiv {k : ℕ} (N n : Fin (k + 1) → ℕ) :
    MvPolynomial (Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)) R ≃ₐ[R]
      MvPolynomial (Fin (N 0) × Fin (n 0))
        (MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R) :=
  (renameEquiv R (sigmaFinSuccEquiv N n)).trans (sumAlgEquiv R _ _)

/-- `splitPlaceAlgEquiv` maps a polynomial in place `0` to its coefficient-ring inclusion. -/
theorem splitPlaceAlgEquiv_rename_zero {k : ℕ} (N n : Fin (k + 1) → ℕ)
    (g : MvPolynomial (Fin (N 0) × Fin (n 0)) R) :
    splitPlaceAlgEquiv (R := R) N n (rename (Sigma.mk 0) g) = MvPolynomial.map C g := by
  have h : (splitPlaceAlgEquiv (R := R) N n).toAlgHom.comp (rename (Sigma.mk 0)) =
      MvPolynomial.mapAlgHom (Algebra.ofId R _) := by
    apply MvPolynomial.algHom_ext
    intro p
    simp [splitPlaceAlgEquiv, sigmaFinSuccEquiv]
  exact AlgHom.congr_fun h g

/-- `splitPlaceAlgEquiv` maps a polynomial in the tail places `Fin.succ τ'` to a constant polynomial
over the tail ring. -/
theorem splitPlaceAlgEquiv_rename_succ {k : ℕ} (N n : Fin (k + 1) → ℕ)
    (g : MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R) :
    splitPlaceAlgEquiv (R := R) N n
        (rename (fun q : Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ) ↦
          (⟨q.1.succ, q.2⟩ : Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ))) g) =
      C g := by
  have h : (splitPlaceAlgEquiv (R := R) N n).toAlgHom.comp
      (rename fun q : Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ) ↦
        (⟨q.1.succ, q.2⟩ : Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ))) =
      IsScalarTower.toAlgHom R _ _ := by
    apply MvPolynomial.algHom_ext
    intro p
    simp [splitPlaceAlgEquiv, sigmaFinSuccEquiv]
  exact AlgHom.congr_fun h g

/-- `splitPlaceAlgEquiv` splits a product of one-place polynomials over `Fin (k + 1)` into the
constant tail product times the place-`0` factor. -/
theorem splitPlaceAlgEquiv_prod_rename {k : ℕ} (N n : Fin (k + 1) → ℕ)
    (f : ∀ τ : Fin (k + 1), MvPolynomial (Fin (N τ) × Fin (n τ)) R) :
    splitPlaceAlgEquiv (R := R) N n (∏ τ : Fin (k + 1), rename (Sigma.mk τ) (f τ)) =
      C (∏ τ : Fin k, rename (Sigma.mk τ) (f τ.succ)) * MvPolynomial.map C (f 0) := by
  rw [Fin.prod_univ_succ, map_mul, splitPlaceAlgEquiv_rename_zero]
  have htail : (∏ τ : Fin k, rename (Sigma.mk τ.succ) (f τ.succ)) =
      rename (fun q : Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ) ↦
        (⟨q.1.succ, q.2⟩ : Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)))
        (∏ τ : Fin k, rename (Sigma.mk τ) (f τ.succ)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [MvPolynomial.rename_rename]; rfl
  rw [htail, splitPlaceAlgEquiv_rename_succ, mul_comm]

/-- Reindexing `multiDualWeylModule` along an equivalence of place index types `e : Φ ≃ Ψ`. -/
theorem rename_mem_multiDualWeylModule_equiv_iff {Φ Ψ : Type*} [DecidableEq Φ] [DecidableEq Ψ]
    {N n : Ψ → ℕ} {d : ∀ ψ, Fin (n ψ) → ℕ} (e : Φ ≃ Ψ)
    {f : MvPolynomial (Σ τ : Φ, Fin (N (e τ)) × Fin (n (e τ))) R} :
    rename (Equiv.sigmaCongrLeft (β := fun ψ ↦ Fin (N ψ) × Fin (n ψ)) e) f ∈
      multiDualWeylModule R N d ↔
      f ∈ multiDualWeylModule R (N ∘ e) (fun τ ↦ d (e τ)) := by
  set σ := Equiv.sigmaCongrLeft (β := fun ψ ↦ Fin (N ψ) × Fin (n ψ)) e
  rw [mem_multiDualWeylModule, mem_multiDualWeylModule]
  have hcomm (τ₀ : Φ) (s t : Fin (n (e τ₀))) :
      (multiColumnOperation (N := N) R (e τ₀) s t).comp (rename σ) =
        (Polynomial.mapAlgHom (rename σ)).comp
          (multiColumnOperation (N := N ∘ e) (n := n ∘ e) R τ₀ s t) := by
    apply MvPolynomial.algHom_ext
    intro ⟨τ, (a, u)⟩
    by_cases hτ : τ = τ₀
    · subst hτ
      by_cases hu : u = t <;>
        simp [σ, Equiv.sigmaCongrLeft_apply, hu]
    · simp [σ, hτ]
  have harg (m' : (Σ τ : Φ, Fin (N (e τ)) × Fin (n (e τ))) →₀ ℕ) (τ : Φ) (s : Fin (n (e τ)))
      (a : Fin (N (e τ))) : Finsupp.mapDomain σ m' ⟨e τ, (a, s)⟩ = m' ⟨τ, (a, s)⟩ := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]
    exact congrArg m' (σ.symm_apply_apply ⟨τ, (a, s)⟩)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun m' hm' τ s ↦ ?_, fun τ₀ s t hst ↦ ?_⟩
    · have hm : Finsupp.mapDomain σ m' ∈ (rename σ f).support := by
        rw [MvPolynomial.support_rename_of_injective σ.injective]
        exact Finset.mem_image_of_mem _ hm'
      rw [← h1 _ hm (e τ) s]; exact Finset.sum_congr rfl fun a _ ↦ (harg m' τ s a).symm
    · have hEq := AlgHom.congr_fun (hcomm τ₀ s t) f
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h2 (e τ₀) s t hst] at hEq
      have hC : Polynomial.C (rename σ f) =
          Polynomial.map (rename σ).toRingHom (Polynomial.C f) := by simp
      rw [hC] at hEq
      exact Polynomial.map_injective (rename σ).toRingHom (rename_injective σ σ.injective) hEq.symm
  · rintro ⟨h1, h2⟩
    refine ⟨fun m hm ψ s ↦ ?_, fun ψ s t hst ↦ ?_⟩
    · obtain ⟨τ, rfl⟩ := e.surjective ψ
      rw [MvPolynomial.support_rename_of_injective σ.injective] at hm
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
      rw [← h1 m' hm' τ s]; exact Finset.sum_congr rfl fun a _ ↦ harg m' τ s a
    · obtain ⟨τ₀, rfl⟩ := e.surjective ψ
      simpa [h2 τ₀ s t hst] using AlgHom.congr_fun (hcomm τ₀ s t) f

/-- Products of standard bideterminants are linearly independent for `Φ = Fin k`. -/
theorem linearIndependent_prod_rename_bideterminant_ssytFilling_fin :
    ∀ {k : ℕ} (N n : Fin k → ℕ) (μ : Fin k → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ),
      LinearIndependent R fun T : ∀ τ : Fin k, BoundedSSYT (N τ) (μ τ) ↦
        ∏ τ : Fin k, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ)))
  | 0, N, n, μ, hμ => by
    rw [Fintype.linearIndependent_iff]
    intro g hg T
    have huniq : ∀ T' : ∀ τ : Fin 0, BoundedSSYT (N τ) (μ τ), T' = T :=
      fun T' ↦ funext fun τ ↦ Fin.elim0 τ
    have hsum : (∑ T', g T' • ∏ τ : Fin 0, rename (Sigma.mk τ)
        (bideterminant R (μ τ) (hμ τ) (ssytFilling (T' τ)))) = C (g T) := by
      rw [Finset.sum_eq_single T (fun T' _ hne ↦ absurd (huniq T') hne)
        (fun h ↦ absurd (Finset.mem_univ T) h)]
      simp [Algebra.smul_def]
    exact MvPolynomial.C_injective (R := R)
      (σ := Σ τ : Fin 0, Fin (N τ) × Fin (n τ)) (by rw [← hsum, hg, map_zero])
  | k + 1, N, n, μ, hμ => by
    have ih := linearIndependent_prod_rename_bideterminant_ssytFilling_fin
      (fun τ : Fin k ↦ N τ.succ) (fun τ : Fin k ↦ n τ.succ)
      (fun τ : Fin k ↦ μ τ.succ) (fun τ : Fin k ↦ hμ τ.succ)
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro g hg
    let S := MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R
    let eT := Fin.consEquiv (fun τ : Fin (k + 1) ↦ BoundedSSYT (N τ) (μ τ))
    have h0 : ∑ T₀ : BoundedSSYT (N 0) (μ 0),
        (∑ T' : ∀ τ : Fin k, BoundedSSYT (N τ.succ) (μ τ.succ),
          g (Fin.cons T₀ T') • ∏ τ : Fin k, rename (Sigma.mk τ)
            (bideterminant R (μ τ.succ) (hμ τ.succ) (ssytFilling (T' τ)))) •
          bideterminant S (μ 0) (hμ 0) (ssytFilling T₀) = 0 := by
      have hmap := congrArg (splitPlaceAlgEquiv (R := R) N n) hg
      rw [map_zero, map_sum, ← Fintype.sum_equiv eT _ _ (fun _ ↦ rfl),
        Fintype.sum_prod_type] at hmap
      rw [← hmap]
      refine Finset.sum_congr rfl fun T₀ _ ↦ by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun T' _ ↦ ?_
        have heT : eT (T₀, T') = Fin.cons T₀ T' := rfl
        rw [heT, map_smul, splitPlaceAlgEquiv_prod_rename, Fin.cons_zero, map_bideterminant]
        simp_rw [Fin.cons_succ]
        rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, Algebra.smul_def,
          IsScalarTower.algebraMap_apply R S, MvPolynomial.algebraMap_eq,
          MvPolynomial.algebraMap_eq]
        ring
    have hli0 := Fintype.linearIndependent_iff.mp
      (linearIndependent_bideterminant_ssytFilling (R := S) (N 0) (μ 0) (hμ 0)) _ h0
    intro T
    have hT : Fin.cons (T 0) (fun τ ↦ T τ.succ) = T := eT.right_inv T
    have := ih (fun T' ↦ g (Fin.cons (T 0) T')) (hli0 (T 0)) (fun τ ↦ T τ.succ)
    rwa [hT] at this

/-- **Multi-place linear independence.** Products of standard bideterminants over a finite set of
places `Φ` are linearly independent over every commutative ring `R`. -/
theorem linearIndependent_prod_rename_bideterminant_ssytFilling {Φ : Type*} [Fintype Φ]
    (N n : Φ → ℕ) (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    LinearIndependent R fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
      ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))) := by
  let e := Fintype.equivFin Φ
  have hfin := linearIndependent_prod_rename_bideterminant_ssytFilling_fin (R := R)
    (N ∘ e.symm) (n ∘ e.symm) (μ ∘ e.symm) (fun i ↦ hμ (e.symm i))
  let σ := Equiv.sigmaCongrLeft (β := fun τ ↦ Fin (N τ) × Fin (n τ)) e.symm
  let eT : (∀ i : Fin (Fintype.card Φ), BoundedSSYT (N (e.symm i)) (μ (e.symm i))) ≃
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :=
    Equiv.piCongrLeft (fun τ ↦ BoundedSSYT (N τ) (μ τ)) e.symm
  have hcomp : (fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
      ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ)))) ∘ eT =
      (renameEquiv R σ).toLinearEquiv ∘
        fun T : ∀ i : Fin (Fintype.card Φ), BoundedSSYT (N (e.symm i)) (μ (e.symm i)) ↦
          ∏ i : Fin (Fintype.card Φ), rename (Sigma.mk i)
            (bideterminant R (μ (e.symm i)) (hμ (e.symm i)) (ssytFilling (T i))) := by
    funext T
    simp only [Function.comp_apply, AlgEquiv.toLinearEquiv_apply, renameEquiv_apply, map_prod]
    rw [← Fintype.prod_equiv e.symm _ _ fun i ↦ ?_]
    rw [MvPolynomial.rename_rename]
    have hT : eT T (e.symm i) = T i := by simp [eT]
    rw [hT]; rfl
  exact (linearIndependent_equiv eT).mp (by
    rw [hcomp]
    exact hfin.map' (renameEquiv R σ).toLinearEquiv.toLinearMap
      (LinearEquiv.ker (renameEquiv R σ).toLinearEquiv))

/-- Image of a nested monomial under `(splitPlaceAlgEquiv N n).symm`. -/
theorem splitPlaceAlgEquiv_symm_monomial {k : ℕ} (N n : Fin (k + 1) → ℕ)
    (a : Fin (N 0) × Fin (n 0) →₀ ℕ)
    (b : (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) →₀ ℕ) (r : R) :
    (splitPlaceAlgEquiv (R := R) N n).symm (monomial a (monomial b r)) =
      monomial (Finsupp.equivMapDomain (sigmaFinSuccEquiv N n).symm
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b))) r := by
  let e := splitPlaceAlgEquiv (R := R) N n
  apply e.injective
  rw [e.apply_symm_apply, monomial_eq, monomial_eq, map_mul, monomial_eq, map_mul]
  have hC : e (C r) = C (C r) := by simp [e, splitPlaceAlgEquiv]
  rw [hC, mul_assoc]
  congr 1
  have hsum : Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) =
      Finsupp.mapDomain Sum.inl a + Finsupp.mapDomain Sum.inr b := by
    ext (p | q) <;> simp [Finsupp.mapDomain_apply, Finsupp.sum_fintype, Finsupp.single_apply]
  rw [hsum, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), map_mul]
  have hX1 (p : Fin (N 0) × Fin (n 0)) :
      e (X ((sigmaFinSuccEquiv N n).symm (Sum.inl p))) = X p := by
    simp [e, splitPlaceAlgEquiv, sigmaFinSuccEquiv]
  have hX2 (q : Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) :
      e (X ((sigmaFinSuccEquiv N n).symm (Sum.inr q))) = C (X q) := by
    simp [e, splitPlaceAlgEquiv, sigmaFinSuccEquiv]
  simp only [map_finsuppProd, map_pow, hX1, hX2]
  rw [mul_comm]

/-- Coefficient extraction through `splitPlaceAlgEquiv`: taking the `m₁`-coefficient in place `0`
and then the `m₂`-coefficient in the tail places equals extracting the combined monomial. -/
theorem coeff_coeff_splitPlaceAlgEquiv {k : ℕ} (N n : Fin (k + 1) → ℕ)
    (f : MvPolynomial (Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)) R)
    (m₁ : Fin (N 0) × Fin (n 0) →₀ ℕ)
    (m₂ : (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) →₀ ℕ) :
    ((splitPlaceAlgEquiv (R := R) N n f).coeff m₁).coeff m₂ =
      f.coeff (Finsupp.equivMapDomain (sigmaFinSuccEquiv N n).symm
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m₁, m₂))) := by
  let e := splitPlaceAlgEquiv (R := R) N n
  set F := e f
  rw [show f = e.symm F from (e.symm_apply_apply f).symm]
  have hinj : Function.Injective (fun p : (Fin (N 0) × Fin (n 0) →₀ ℕ) ×
      ((Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) →₀ ℕ) ↦
      Finsupp.equivMapDomain (sigmaFinSuccEquiv N n).symm
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm p)) := fun p q h ↦
    Finsupp.sumFinsuppAddEquivProdFinsupp.symm.injective <| by
      ext x; simpa [Finsupp.equivMapDomain_apply] using
        Finsupp.ext_iff.mp h ((sigmaFinSuccEquiv N n).symm x)
  induction F using MvPolynomial.induction_on' with
  | monomial a c =>
    induction c using MvPolynomial.induction_on' with
    | monomial b r =>
      rw [splitPlaceAlgEquiv_symm_monomial, coeff_monomial, coeff_monomial]
      by_cases ha : a = m₁
      · subst ha; simp only [↓reduceIte, coeff_monomial]
        by_cases hb : b = m₂
        · subst hb; simp
        · have hne : Finsupp.equivMapDomain (sigmaFinSuccEquiv N n).symm
              (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) ≠
            Finsupp.equivMapDomain (sigmaFinSuccEquiv N n).symm
              (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, m₂)) :=
            fun h ↦ hb (congrArg Prod.snd (hinj h))
          simp only [hb, hne, ↓reduceIte]
      · have hne : Finsupp.equivMapDomain (sigmaFinSuccEquiv N n).symm
            (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) ≠
          Finsupp.equivMapDomain (sigmaFinSuccEquiv N n).symm
            (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m₁, m₂)) :=
          fun h ↦ ha (congrArg Prod.fst (hinj h))
        simp only [ha, hne, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    | add c₁ c₂ hc₁ hc₂ =>
      rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc₁, hc₂]
  | add F₁ F₂ hF₁ hF₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hF₁, hF₂]

/-- Under `splitPlaceAlgEquiv`, a member of `multiDualWeylModule` for `k + 1` places lies in the
one-place `dualWeylModule` at place `0` over the tail polynomial ring. -/
theorem splitPlaceAlgEquiv_mem_dualWeylModule {k : ℕ} {N n : Fin (k + 1) → ℕ}
    {d : ∀ τ : Fin (k + 1), Fin (n τ) → ℕ}
    {f : MvPolynomial (Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)) R}
    (hf : f ∈ multiDualWeylModule R N d) :
    splitPlaceAlgEquiv (R := R) N n f ∈
      dualWeylModule (MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R)
        (N 0) (d 0) := by
  let S := MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R
  rw [mem_dualWeylModule]
  rw [mem_multiDualWeylModule] at hf
  refine ⟨?_, ?_⟩
  · intro m₁ hm₁ s
    rw [mem_support_iff] at hm₁
    have hne : ((splitPlaceAlgEquiv (R := R) N n f).coeff m₁).support.Nonempty :=
      MvPolynomial.support_nonempty.mpr hm₁
    obtain ⟨m₂, hm₂⟩ := hne
    rw [mem_support_iff, coeff_coeff_splitPlaceAlgEquiv] at hm₂
    have hmem := hf.1 _ (mem_support_iff.mpr hm₂) 0 s
    simpa [Finsupp.equivMapDomain_apply, sigmaFinSuccEquiv] using hmem
  · intro s t hst
    have hcomm : (Polynomial.mapAlgHom (splitPlaceAlgEquiv (R := R) N n).toAlgHom).comp
        (multiColumnOperation (N := N) R 0 s t) =
        ((columnOperation (N := N 0) S s t).restrictScalars R).comp
          (splitPlaceAlgEquiv (R := R) N n).toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro ⟨τ, (a, u)⟩
      refine Fin.cases ?_ ?_ τ (a, u)
      · intro ⟨a, u⟩
        by_cases hu : u = t <;> simp [splitPlaceAlgEquiv, sigmaFinSuccEquiv, hu]
      · intro τ' ⟨a, u⟩
        simp [splitPlaceAlgEquiv, sigmaFinSuccEquiv]
    have h2 := hf.2 0 s t hst
    have hEq := AlgHom.congr_fun hcomm f
    simpa [h2] using hEq.symm

/-- Under `splitPlaceAlgEquiv`, a tail column operation on a member of `multiDualWeylModule` acts
as `Polynomial.C` on coefficients. -/
theorem map_multiColumnOperation_splitPlaceAlgEquiv {k : ℕ} {N n : Fin (k + 1) → ℕ}
    {d : ∀ τ : Fin (k + 1), Fin (n τ) → ℕ}
    {f : MvPolynomial (Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)) R}
    (hf : f ∈ multiDualWeylModule R N d) (τ' : Fin k) {s t : Fin (n τ'.succ)} (hst : s < t) :
    MvPolynomial.map (multiColumnOperation (N := fun i : Fin k ↦ N i.succ) R τ' s t).toRingHom
        (splitPlaceAlgEquiv (R := R) N n f) =
      MvPolynomial.map Polynomial.C (splitPlaceAlgEquiv (R := R) N n f) := by
  let S := MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R
  let lift : Polynomial (MvPolynomial (Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)) R) →ₐ[R]
      MvPolynomial (Fin (N 0) × Fin (n 0)) (Polynomial S) :=
    Polynomial.eval₂AlgHom ((MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom R S _)).comp
      (splitPlaceAlgEquiv (R := R) N n).toAlgHom) (C Polynomial.X) (fun _ ↦ Commute.all _ _)
  have h1 : (MvPolynomial.mapAlgHom (multiColumnOperation (N := fun i : Fin k ↦ N i.succ)
      R τ' s t)).comp (splitPlaceAlgEquiv (R := R) N n).toAlgHom =
      lift.comp (multiColumnOperation (N := N) R τ'.succ s t) := by
    apply MvPolynomial.algHom_ext
    intro ⟨τ, (a, u)⟩
    refine Fin.cases ?_ ?_ τ (a, u)
    · intro ⟨a, u⟩
      simp [lift, splitPlaceAlgEquiv, sigmaFinSuccEquiv, Ne.symm (Fin.succ_ne_zero τ')]
    · intro τ'' ⟨a, u⟩
      by_cases hτ : τ'' = τ'
      · subst hτ
        by_cases hu : u = t <;> simp [lift, splitPlaceAlgEquiv, sigmaFinSuccEquiv, hu]
      · simp [lift, splitPlaceAlgEquiv, sigmaFinSuccEquiv, hτ]
  have h2 : (MvPolynomial.mapAlgHom (Polynomial.CAlgHom (R := R) (A := S))).comp
      (splitPlaceAlgEquiv (R := R) N n).toAlgHom = lift.comp (Polynomial.CAlgHom (R := R)) := by
    apply MvPolynomial.algHom_ext
    intro ⟨τ, (a, u)⟩
    refine Fin.cases ?_ ?_ τ (a, u)
    · intro ⟨a, u⟩; simp [lift, splitPlaceAlgEquiv, sigmaFinSuccEquiv]
    · intro τ'' ⟨a, u⟩; simp [lift, splitPlaceAlgEquiv, sigmaFinSuccEquiv]
  have e1 := AlgHom.congr_fun h1 f
  rw [AlgHom.comp_apply, AlgHom.comp_apply, (mem_multiDualWeylModule.mp hf).2 τ'.succ s t hst] at e1
  exact e1.trans (AlgHom.congr_fun h2 f).symm

/-- Each coordinate of `splitPlaceAlgEquiv N n f` in the place-`0` standard basis lies in the tail
`multiDualWeylModule`. -/
theorem repr_mem_multiDualWeylModule_of_splitPlaceAlgEquiv {k : ℕ} {N n : Fin (k + 1) → ℕ}
    {μ : Fin (k + 1) → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {f : MvPolynomial (Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)) R}
    (hf : f ∈ multiDualWeylModule R N (fun τ s ↦ (μ τ).rowLen s))
    (T₀ : BoundedSSYT (N 0) (μ 0)) :
    (standardBasis (MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R)
        (N 0) (hμ 0)).repr ⟨splitPlaceAlgEquiv (R := R) N n f,
          splitPlaceAlgEquiv_mem_dualWeylModule hf⟩ T₀ ∈
      multiDualWeylModule R (fun τ : Fin k ↦ N τ.succ) (fun τ s ↦ (μ τ.succ).rowLen s) := by
  let S := MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R
  let F := splitPlaceAlgEquiv (R := R) N n f
  let c : BoundedSSYT (N 0) (μ 0) → S := fun T ↦
    (standardBasis S (N 0) (hμ 0)).repr ⟨F, splitPlaceAlgEquiv_mem_dualWeylModule hf⟩ T
  have hF_eq : F = ∑ T : BoundedSSYT (N 0) (μ 0),
      c T • bideterminant S (μ 0) (hμ 0) (ssytFilling T) := by
    have hsum := (standardBasis S (N 0) (hμ 0)).sum_repr
      ⟨F, splitPlaceAlgEquiv_mem_dualWeylModule hf⟩
    simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_standardBasis] using
      congrArg Subtype.val hsum.symm
  rw [mem_multiDualWeylModule]
  refine ⟨fun m₂ hm₂ τ' s ↦ ?_, fun τ' s t hst ↦ ?_⟩
  · by_contra hdeg
    have hzero : ∑ T : BoundedSSYT (N 0) (μ 0),
        (c T).coeff m₂ • bideterminant R (μ 0) (hμ 0) (ssytFilling T) = 0 := by
      ext m₁
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum]
      have hFm : (F.coeff m₁).coeff m₂ = 0 := by
        rw [coeff_coeff_splitPlaceAlgEquiv]
        by_contra hnz
        have := (mem_multiDualWeylModule.mp hf).1 _ (mem_support_iff.mpr hnz) τ'.succ s
        exact hdeg (by simpa [Finsupp.equivMapDomain_apply, sigmaFinSuccEquiv] using this)
      rw [← hFm, hF_eq, coeff_sum, coeff_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← map_bideterminant (φ := (C : R →+* S))]
      simp only [smul_eq_C_mul, coeff_C_mul, coeff_map]
      rw [mul_comm (c T), coeff_C_mul, mul_comm]
    exact (mem_support_iff.mp hm₂) <| Fintype.linearIndependent_iff.mp
      (linearIndependent_bideterminant_ssytFilling (R := R) (N 0) (μ 0) (hμ 0)) _ hzero T₀
  · let P := Polynomial S
    let φ : S →+* P := (multiColumnOperation (N := fun i : Fin k ↦ N i.succ) R τ' s t).toRingHom
    have hmap_term (ψ : S →+* P) : MvPolynomial.map ψ F = ∑ T : BoundedSSYT (N 0) (μ 0),
        ψ (c T) • bideterminant P (μ 0) (hμ 0) (ssytFilling T) := by
      rw [hF_eq, map_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [smul_eq_C_mul, map_mul, map_C, map_bideterminant, smul_eq_C_mul]
    have hdiff : ∑ T : BoundedSSYT (N 0) (μ 0),
        (φ (c T) - Polynomial.C (c T)) • bideterminant P (μ 0) (hμ 0) (ssytFilling T) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero, ← hmap_term]
      exact map_multiColumnOperation_splitPlaceAlgEquiv hf τ' hst
    exact sub_eq_zero.mp <| Fintype.linearIndependent_iff.mp
      (linearIndependent_bideterminant_ssytFilling (R := P) (N 0) (μ 0) (hμ 0)) _ hdiff T₀

/-- Products of standard bideterminants span `multiDualWeylModule` for `Φ = Fin k`. -/
theorem multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling_fin :
    ∀ {k : ℕ} (N n : Fin k → ℕ) (μ : Fin k → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ),
      multiDualWeylModule R N (fun τ s ↦ (μ τ).rowLen s) ≤
        Submodule.span R (Set.range fun T : ∀ τ : Fin k, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ : Fin k, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))))
  | 0, N, n, μ, hμ => by
    intro f _
    let T₀ : ∀ τ : Fin 0, BoundedSSYT (N τ) (μ τ) := fun τ ↦ Fin.elim0 τ
    have hfC : f = f.coeff 0 • ∏ τ : Fin 0, rename (Sigma.mk τ)
        (bideterminant R (μ τ) (hμ τ) (ssytFilling (T₀ τ))) := by
      ext m; have hm0 : m = 0 := Finsupp.ext fun p ↦ Fin.elim0 p.fst; subst hm0; simp
    rw [hfC]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T₀, rfl⟩)
  | k + 1, N, n, μ, hμ => by
    have ih := multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling_fin
      (fun τ : Fin k ↦ N τ.succ) (fun τ : Fin k ↦ n τ.succ)
      (fun τ : Fin k ↦ μ τ.succ) (fun τ : Fin k ↦ hμ τ.succ)
    intro f hf
    let S := MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R
    let F := splitPlaceAlgEquiv (R := R) N n f
    have hF_eq : F = ∑ T₀ : BoundedSSYT (N 0) (μ 0),
        (standardBasis S (N 0) (hμ 0)).repr ⟨F, splitPlaceAlgEquiv_mem_dualWeylModule hf⟩ T₀ •
          bideterminant S (μ 0) (hμ 0) (ssytFilling T₀) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_standardBasis] using
        congrArg Subtype.val ((standardBasis S (N 0) (hμ 0)).sum_repr
          ⟨F, splitPlaceAlgEquiv_mem_dualWeylModule hf⟩).symm
    have hspan_F : F ∈ Submodule.span R (Set.range fun T :
        ∀ τ : Fin (k + 1), BoundedSSYT (N τ) (μ τ) ↦
        splitPlaceAlgEquiv (R := R) N n (∏ τ : Fin (k + 1),
          rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))))) := by
      rw [hF_eq]
      refine Submodule.sum_mem _ fun T₀ _ ↦ Submodule.span_induction
        (p := fun g _ ↦ g • bideterminant S (μ 0) (hμ 0) (ssytFilling T₀) ∈ _)
        ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [add_smul]; exact Submodule.add_mem _ hx hy)
        (fun r x _ hx ↦ ?_) (ih (repr_mem_multiDualWeylModule_of_splitPlaceAlgEquiv hμ hf T₀))
      · rintro _ ⟨T', rfl⟩
        refine Submodule.subset_span ⟨Fin.cons T₀ T', ?_⟩
        dsimp only
        rw [splitPlaceAlgEquiv_prod_rename, Fin.cons_zero, map_bideterminant, smul_eq_C_mul]
        simp_rw [Fin.cons_succ]; rfl
      · have hsmul : (r • x) • bideterminant S (μ 0) (hμ 0) (ssytFilling T₀) =
            r • (x • bideterminant S (μ 0) (hμ 0) (ssytFilling T₀)) := by
          rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, map_mul, Algebra.smul_def,
            IsScalarTower.algebraMap_apply R S, MvPolynomial.algebraMap_eq,
            MvPolynomial.algebraMap_eq]; ring
        rw [hsmul]; exact Submodule.smul_mem _ r hx
    have hpre := Submodule.apply_mem_span_image_of_mem_span
      (splitPlaceAlgEquiv (R := R) N n).symm.toLinearMap hspan_F
    rw [AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply] at hpre
    refine Submodule.span_mono ?_ hpre
    rintro _ ⟨_, ⟨T, rfl⟩, rfl⟩; exact ⟨T, by simp⟩

/-- **Multi-place spanning.** Products of standard bideterminants span `multiDualWeylModule` over
every commutative ring `R`. -/
theorem multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling {Φ : Type*} [Fintype Φ]
    [DecidableEq Φ] (N n : Φ → ℕ) (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    multiDualWeylModule R N (fun τ s ↦ (μ τ).rowLen s) ≤
      Submodule.span R (Set.range fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
        ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ)))) := by
  intro f hf
  let e := Fintype.equivFin Φ
  let σ := Equiv.sigmaCongrLeft (β := fun τ ↦ Fin (N τ) × Fin (n τ)) e.symm
  have hfeq : rename σ (renameEquiv R σ.symm f) = f := by
    simp [renameEquiv_apply, MvPolynomial.rename_rename]
  have hf' : renameEquiv R σ.symm f ∈
      multiDualWeylModule R (N ∘ e.symm) (fun i s ↦ (μ (e.symm i)).rowLen s) :=
    (rename_mem_multiDualWeylModule_equiv_iff (R := R) (N := N) (n := n)
      (d := fun τ s ↦ (μ τ).rowLen s) e.symm).mp (by rwa [hfeq])
  have hspan := multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling_fin (R := R)
    (N ∘ e.symm) (n ∘ e.symm) (μ ∘ e.symm) (fun i ↦ hμ (e.symm i)) hf'
  have himg := Submodule.apply_mem_span_image_of_mem_span (renameEquiv R σ).toLinearMap hspan
  rw [AlgEquiv.toLinearMap_apply, renameEquiv_apply, hfeq] at himg
  refine Submodule.span_mono ?_ himg
  rintro _ ⟨_, ⟨T, rfl⟩, rfl⟩
  let eT := Equiv.piCongrLeft (fun τ ↦ BoundedSSYT (N τ) (μ τ)) e.symm
  refine ⟨eT T, ?_⟩
  simp only [AlgEquiv.toLinearMap_apply, renameEquiv_apply, map_prod]
  rw [← Fintype.prod_equiv e.symm _ _ fun i ↦ ?_]
  rw [MvPolynomial.rename_rename]
  have hT : eT T (e.symm i) = T i := by simp [eT]
  rw [hT]; rfl

/-- **The multi-place standard bideterminant basis** of
`multiDualWeylModule R N (fun τ s ↦ (μ τ).rowLen s)` over any commutative ring `R`, indexed by
families of bounded semistandard tableaux `T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)`. -/
noncomputable def multiStandardBasis {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    (R : Type*) [CommRing R] (N : Φ → ℕ) {n : Φ → ℕ} {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    Module.Basis (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R
      (multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s)) :=
  Module.Basis.mk
    (v := fun T ↦
      ⟨∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))),
        prod_rename_bideterminant_mem_multiDualWeylModule μ hμ (fun τ ↦ ssytFilling (T τ))⟩)
    (by
      have hli := linearIndependent_prod_rename_bideterminant_ssytFilling (R := R) N n μ hμ
      exact hli.of_comp (multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s)).subtype)
    (by
      intro ⟨f, hf⟩ _
      have hmem := multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling
        (R := R) N n μ hμ hf
      have hsub : (Submodule.span R (Set.range fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
          (⟨∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))),
            prod_rename_bideterminant_mem_multiDualWeylModule μ hμ
              (fun τ ↦ ssytFilling (T τ))⟩ :
            multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s)))).map
          (multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s)).subtype =
          Submodule.span R (Set.range fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
            ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ)))) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hsub] at hmem
      obtain ⟨y, hy, hyf⟩ := Submodule.mem_map.mp hmem
      have hy' : y = ⟨f, hf⟩ := Subtype.ext hyf
      exact hy' ▸ hy)

/-- Evaluation of `multiStandardBasis` at a family of bounded semistandard tableaux. -/
@[simp]
theorem multiStandardBasis_apply {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    (R : Type*) [CommRing R] (N : Φ → ℕ) {n : Φ → ℕ} {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    (multiStandardBasis R N hμ T : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R) =
      ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))) := by
  simp [multiStandardBasis]

end Basis

end DualWeylModule

end TauCeti
