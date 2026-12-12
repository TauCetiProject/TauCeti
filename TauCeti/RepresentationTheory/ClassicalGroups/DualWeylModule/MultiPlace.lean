/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Basis
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.Algebra.Polynomial.Map.Basic
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic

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
  `TauCeti.DualWeylModule.prod_rename_bideterminant_mem_multiDualWeylModule`,
  `TauCeti.DualWeylModule.prod_det_mul_X_mem_multiDualWeylModule`: single-place embeddings,
  products of one-place dual Weyl vectors, products of bideterminants of arbitrary fillings, and
  products of determinants of constant matrices times variable columns lie in `multiDualWeylModule`.
* `TauCeti.DualWeylModule.X_mem_multiDualWeylModule`: first-column variables are members.
* `TauCeti.DualWeylModule.multiColumnOperation_prodMvPolynomialMulLeft`: the multi-place row
  action `Matrix.prodMvPolynomialMulLeft z` commutes with the multi-place column operations.
* `TauCeti.DualWeylModule.prodMvPolynomialMulLeft_mem_multiDualWeylModule`: the row action
  `Matrix.prodMvPolynomialMulLeft z` at every place maps `multiDualWeylModule R N' d` into
  `multiDualWeylModule R N d`.
* `TauCeti.DualWeylModule.map_mem_multiDualWeylModule`: a change of coefficients maps
  `multiDualWeylModule` over `R` into the one over `S`.
* `TauCeti.DualWeylModule.rename_sigmaCongrLeft_mem_multiDualWeylModule_iff`: reindexing
  invariance of `multiDualWeylModule` along an equivalence of place index types.
* `TauCeti.DualWeylModule.linearIndependent_prod_rename_bideterminant_ssytFilling` and
  `TauCeti.DualWeylModule.multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling`:
  products of standard bideterminants are linearly independent and span `multiDualWeylModule`
  over every commutative ring `R`.
* `TauCeti.DualWeylModule.coe_multiStandardBasis`: value of `multiStandardBasis` at a family of
  bounded semistandard tableaux.

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129–165.

Adapted from `New.GL.minorProduct_mem_nabla` and `New.GL.exists_isStdMinorFamily` in
`src/Lib/GLn/SchurModule/MinorBasis.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, using the semistandard-tableau basis of
`TauCeti.DualWeylModule.Basis` in place of an abstract bordering family.

The row-action results `multiColumnOperation_prodMvPolynomialMulLeft` and
`prodMvPolynomialMulLeft_mem_multiDualWeylModule` generalize the one-place
`TauCeti.DualWeylModule.columnOperation_mvPolynomialMulLeft` and
`TauCeti.DualWeylModule.mvPolynomialMulLeft_mem_dualWeylModule`, following their proofs.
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
    if h : p.fst = τ then
      if p.snd.snd = h ▸ t then Polynomial.X * Polynomial.C (X ⟨τ, (h ▸ p.snd.fst, s)⟩) else 0
    else 0

/-- Unfolding lemma for `multiColumnOperation`. -/
theorem multiColumnOperation_def (τ : Φ) (s t : Fin (n τ)) :
    multiColumnOperation (N := N) R τ s t = aeval fun p ↦ Polynomial.C (X p) +
      if h : p.fst = τ then
        if p.snd.snd = h ▸ t then Polynomial.X * Polynomial.C (X ⟨τ, (h ▸ p.snd.fst, s)⟩) else 0
      else 0 :=
  (rfl)

/-- Value of `multiColumnOperation` on a variable `X p`. -/
@[simp]
theorem multiColumnOperation_X (τ : Φ) (s t : Fin (n τ))
    (p : Σ i : Φ, Fin (N i) × Fin (n i)) :
    multiColumnOperation R τ s t (X p) = Polynomial.C (X p) +
      if h : p.fst = τ then
        if p.snd.snd = h ▸ t then Polynomial.X * Polynomial.C (X ⟨τ, (h ▸ p.snd.fst, s)⟩) else 0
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
    by_cases hp : p.snd = t <;> simp [hp]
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
      rw [Pi.single_eq_same]
      simpa only [Finsupp.mapDomain_apply_of_injective
        (sigma_mk_injective (β := fun i : Φ ↦ Fin (N i) × Fin (n i)))]
        using sum_apply_eq_of_mem_support hf hm' s
    · rw [Pi.single_eq_of_ne hτ, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro a _
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ ↦ hτ (congrArg Sigma.fst hp).symm
  · intro τ' s t hst
    by_cases hτ : τ' = τ
    · subst hτ
      simp [multiColumnOperation_rename_same, columnOperation_eq_C hf hst]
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

/-- A variable of the first column at place `τ` is a multi-place dual Weyl vector of degree one in
that column and zero elsewhere. -/
theorem X_mem_multiDualWeylModule (τ : Φ) [NeZero (n τ)] (a : Fin (N τ)) :
    (X ⟨τ, a, 0⟩ : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R) ∈
      multiDualWeylModule R N (Pi.single τ (Pi.single 0 1)) := by
  rw [mem_multiDualWeylModule]
  refine ⟨fun m hm σ s ↦ ?_, fun σ s t hst ↦ ?_⟩
  · rw [X] at hm
    rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    rcases eq_or_ne σ τ with rfl | hσ
    · rcases eq_or_ne s 0 with rfl | hs
      · simp [Finsupp.single_apply]
      · simp [hs, eq_comm]
    · simp [hσ]
  · rw [multiColumnOperation_X]
    rcases eq_or_ne τ σ with rfl | hσ
    · -- the column `0` of the variable is never a column `t > s`
      have ht : (0 : Fin (n τ)) ≠ t := ((Fin.zero_le s).trans_lt hst).ne
      simp [ht]
    · simp [hσ]

end ProdMem

section MulLeft

variable {R : Type*} [CommSemiring R] {Φ : Type*} [DecidableEq Φ] {N N' n : Φ → ℕ}

/-- The multi-place row action, left translation `x ↦ z x` at every place, commutes with the
multi-place column operations, which act on the columns: `multiColumnOperation` of the image
is the image of `multiColumnOperation` under the coefficientwise row action. -/
theorem multiColumnOperation_prodMvPolynomialMulLeft (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (τ : Φ) (s t : Fin (n τ)) (f : MvPolynomial (Σ i : Φ, Fin (N' i) × Fin (n i)) R) :
    multiColumnOperation R τ s t (Matrix.prodMvPolynomialMulLeft z f) =
      Polynomial.mapAlgHom (Matrix.prodMvPolynomialMulLeft z) (multiColumnOperation R τ s t f) := by
  have h : (multiColumnOperation (N := N) R τ s t).comp
        (Matrix.prodMvPolynomialMulLeft (n := fun i ↦ Fin (n i)) z) =
      (Polynomial.mapAlgHom (Matrix.prodMvPolynomialMulLeft z)).comp
        (multiColumnOperation (N := N') R τ s t) := by
    refine MvPolynomial.algHom_ext fun ⟨τ', b, i⟩ ↦ ?_
    by_cases hτ : τ' = τ
    · subst hτ
      -- The coefficient maps commute: `rename` after the one-place action is the multi-place
      -- action after `rename`, lifted to polynomials with `Polynomial.mapAlgHom_comp`.
      have hc : (Polynomial.mapAlgHom (rename (R := R) (Sigma.mk τ'))).comp
            (Polynomial.mapAlgHom (Matrix.mvPolynomialMulLeft (n := Fin (n τ')) (z τ'))) =
          (Polynomial.mapAlgHom (Matrix.prodMvPolynomialMulLeft (n := fun i ↦ Fin (n i)) z)).comp
            (Polynomial.mapAlgHom (rename (Sigma.mk τ'))) := by
        rw [Polynomial.mapAlgHom_comp, Polynomial.mapAlgHom_comp]
        exact congrArg Polynomial.mapAlgHom
          (AlgHom.ext fun g ↦ by
            rw [AlgHom.comp_apply, AlgHom.comp_apply, Matrix.prodMvPolynomialMulLeft_rename])
      have hX := (rename_X (R := R) (Sigma.mk (β := fun i ↦ Fin (N' i) × Fin (n i)) τ') (b, i)).symm
      rw [hX]
      simp only [AlgHom.comp_apply, Matrix.prodMvPolynomialMulLeft_rename,
        multiColumnOperation_rename_same, columnOperation_mvPolynomialMulLeft]
      simpa only [AlgHom.comp_apply, Polynomial.coe_mapAlgHom, AlgHom.toRingHom_eq_coe] using
        DFunLike.congr_fun hc (columnOperation R s t (X (b, i)))
    · simp [hτ]
  exact congr($h f)

/-- **The row action preserves the multi-place dual Weyl module.** For every family of
`N' τ × N τ` matrices `z τ`, the row action replacing the variables at every place `τ` by the
entries of `z τ * x_τ` maps `multiDualWeylModule R N' d` into `multiDualWeylModule R N d`. -/
theorem prodMvPolynomialMulLeft_mem_multiDualWeylModule
    (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) {d : ∀ τ, Fin (n τ) → ℕ}
    {f : MvPolynomial (Σ τ : Φ, Fin (N' τ) × Fin (n τ)) R}
    (hf : f ∈ multiDualWeylModule R N' d) :
    Matrix.prodMvPolynomialMulLeft z f ∈ multiDualWeylModule R N d := by
  rw [mem_multiDualWeylModule] at hf ⊢
  refine ⟨fun m hm τ s ↦ ?_, fun τ s t hst ↦ ?_⟩
  · have hf' : f.IsWeightedHomogeneous (fun p : Σ i, Fin (N' i) × Fin (n i) ↦
        if (⟨p.1, p.2.2⟩ : Σ i, Fin (n i)) = ⟨τ, s⟩ then 1 else 0) (d τ s) := fun {m'} hm' ↦ by
      rw [Finsupp.weight_ite_sigma_snd_eq_sum]
      exact hf.1 m' (mem_support_iff.mpr hm') τ s
    have hw : (Matrix.prodMvPolynomialMulLeft z f).IsWeightedHomogeneous
        (fun p : Σ i, Fin (N i) × Fin (n i) ↦
          if (⟨p.1, p.2.2⟩ : Σ i, Fin (n i)) = ⟨τ, s⟩ then 1 else 0) (d τ s) := by
      rw [Matrix.prodMvPolynomialMulLeft_def]
      refine IsWeightedHomogeneous.aeval hf' fun p ↦ IsWeightedHomogeneous.sum _ _ _ fun a _ ↦ ?_
      -- The weights of `X p` and `X ⟨p.1, a, p.2.2⟩` agree by definition.
      simpa using (isWeightedHomogeneous_C _ (z p.1 p.2.1 a)).mul
        (isWeightedHomogeneous_X R _ (⟨p.1, a, p.2.2⟩ : Σ i, Fin (N i) × Fin (n i)))
    rw [← Finsupp.weight_ite_sigma_snd_eq_sum (β := fun i ↦ Fin (n i)) m τ s,
      hw (mem_support_iff.mp hm)]
  · rw [multiColumnOperation_prodMvPolynomialMulLeft, hf.2 τ s t hst]
    simp

end MulLeft

section Map

variable {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) {Φ : Type*} [DecidableEq Φ]
  {N n : Φ → ℕ}

/-- The multi-place column operations commute with a change of coefficients.
This adapts `TauCeti.DualWeylModule.columnOperation_map`. -/
theorem multiColumnOperation_map (τ : Φ) (s t : Fin (n τ))
    (f : MvPolynomial (Σ i : Φ, Fin (N i) × Fin (n i)) R) :
    multiColumnOperation S τ s t (map φ f) =
      Polynomial.map (map φ) (multiColumnOperation R τ s t f) := by
  have h : (multiColumnOperation S τ s t).toRingHom.comp (map φ) =
      (Polynomial.mapRingHom (map φ)).comp (multiColumnOperation (N := N) R τ s t).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [Polynomial.algebraMap_apply])
      fun p => by simp only [RingHom.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, multiColumnOperation_X, Polynomial.coe_mapRingHom, Polynomial.map_add,
        Polynomial.map_C]; split_ifs <;> simp
  exact congr($h f)

/-- A change of coefficients maps the multi-place dual Weyl module over `R` into the one over
`S`, as in `TauCeti.DualWeylModule.map_mem_dualWeylModule`. -/
theorem map_mem_multiDualWeylModule {d : ∀ τ, Fin (n τ) → ℕ}
    {f : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R} (hf : f ∈ multiDualWeylModule R N d) :
    map φ f ∈ multiDualWeylModule S N d := by
  rw [mem_multiDualWeylModule] at hf ⊢
  refine ⟨fun m hm => hf.1 m (support_map_subset φ f hm), fun τ s t hst => ?_⟩
  rw [multiColumnOperation_map, hf.2 τ s t hst, Polynomial.map_C]

/-- An injective coefficient map reflects membership in the multi-place dual Weyl module,
as in `TauCeti.DualWeylModule.map_mem_dualWeylModule_iff`. -/
theorem map_mem_multiDualWeylModule_iff {φ : R →+* S} (hφ : Function.Injective φ)
    {d : ∀ τ, Fin (n τ) → ℕ}
    {f : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R} :
    map φ f ∈ multiDualWeylModule S N d ↔ f ∈ multiDualWeylModule R N d := by
  refine ⟨fun hf => ?_, map_mem_multiDualWeylModule φ⟩
  rw [mem_multiDualWeylModule] at hf ⊢
  exact ⟨fun m hm => hf.1 m (by rwa [support_map_of_injective f hφ]), fun τ s t hst =>
    (Polynomial.map_eq_C_iff_of_injective (map_injective φ hφ)).1 <|
      (multiColumnOperation_map φ τ s t f).symm.trans (hf.2 τ s t hst)⟩

section BaseChange

variable (R S) (N : Φ → ℕ)

/-- **Change of coefficients on the multi-place dual Weyl module**: the `R`-linear map from the
multi-place dual Weyl module over `R` to the one over the `R`-algebra `S` that applies
`algebraMap R S` to the coefficients (`TauCeti.DualWeylModule.map_mem_multiDualWeylModule`). -/
noncomputable def multiBaseChangeMap [Algebra R S]
    (d : ∀ τ, Fin (n τ) → ℕ) :
    multiDualWeylModule R N d →ₗ[R] multiDualWeylModule S N d :=
  (MvPolynomial.mapAlgHom (Algebra.ofId R S)).toLinearMap.restrict
    (q := (multiDualWeylModule S N d).restrictScalars R) fun _ hf =>
      map_mem_multiDualWeylModule _ hf

@[simp]
theorem coe_multiBaseChangeMap_apply [Algebra R S]
    {d : ∀ τ, Fin (n τ) → ℕ} (f : multiDualWeylModule R N d) :
    (multiBaseChangeMap R S N d f : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) S) =
      map (algebraMap R S) f :=
  (rfl)

end BaseChange

end Map

section Splitting

variable {R : Type*} [CommSemiring R]

/-- Reindexing `multiDualWeylModule` along an equivalence of place index types `e : Φ ≃ Ψ`. -/
theorem rename_sigmaCongrLeft_mem_multiDualWeylModule_iff {Φ Ψ : Type*} [DecidableEq Φ]
    [DecidableEq Ψ] {N n : Ψ → ℕ} {d : ∀ ψ, Fin (n ψ) → ℕ} (e : Φ ≃ Ψ)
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
      by_cases hu : u = t <;> simp [σ, Equiv.sigmaCongrLeft_apply, hu]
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

private theorem splitPlaceAlgEquiv_mem_dualWeylModule {k : ℕ} {N n : Fin (k + 1) → ℕ}
    {d : ∀ τ : Fin (k + 1), Fin (n τ) → ℕ}
    {f : MvPolynomial (Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)) R}
    (hf : f ∈ multiDualWeylModule R N d) :
    sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ)) f ∈
      dualWeylModule (MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R)
        (N 0) (d 0) := by
  let S := MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R
  rw [mem_dualWeylModule]
  rw [mem_multiDualWeylModule] at hf
  refine ⟨?_, ?_⟩
  · intro m₁ hm₁ s
    rw [mem_support_iff] at hm₁
    obtain ⟨m₂, hm₂⟩ := MvPolynomial.support_nonempty.mpr hm₁
    rw [mem_support_iff, coeff_coeff_sigmaFinSuccAlgEquiv] at hm₂
    have hmem := hf.1 _ (mem_support_iff.mpr hm₂) 0 s
    simpa [Finsupp.equivMapDomain_apply] using hmem
  · intro s t hst
    have hcomm : (Polynomial.mapAlgHom
          (sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ))).toAlgHom).comp
        (multiColumnOperation (N := N) R 0 s t) =
        ((columnOperation (N := N 0) S s t).restrictScalars R).comp
          (sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ))).toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro ⟨τ, (a, u)⟩
      refine Fin.cases ?_ ?_ τ (a, u)
      · intro ⟨a, u⟩
        by_cases hu : u = t <;> simp [hu]
      · intro τ' ⟨a, u⟩
        simp
    have hEq := AlgHom.congr_fun hcomm f
    simpa [hf.2 0 s t hst] using hEq.symm

private theorem map_multiColumnOperation_splitPlaceAlgEquiv {k : ℕ} {N n : Fin (k + 1) → ℕ}
    {d : ∀ τ : Fin (k + 1), Fin (n τ) → ℕ}
    {f : MvPolynomial (Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)) R}
    (hf : f ∈ multiDualWeylModule R N d) (τ' : Fin k) {s t : Fin (n τ'.succ)} (hst : s < t) :
    MvPolynomial.map (multiColumnOperation (N := fun i : Fin k ↦ N i.succ) R τ' s t).toRingHom
        (sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ)) f) =
      MvPolynomial.map Polynomial.C
        (sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ)) f) := by
  let S := MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R
  let lift : Polynomial (MvPolynomial (Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)) R) →ₐ[R]
      MvPolynomial (Fin (N 0) × Fin (n 0)) (Polynomial S) :=
    Polynomial.eval₂AlgHom ((MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom R S _)).comp
      (sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ))).toAlgHom)
      (C Polynomial.X) (fun _ ↦ Commute.all _ _)
  have h1 : (MvPolynomial.mapAlgHom (multiColumnOperation (N := fun i : Fin k ↦ N i.succ)
      R τ' s t)).comp (sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ))).toAlgHom =
      lift.comp (multiColumnOperation (N := N) R τ'.succ s t) := by
    apply MvPolynomial.algHom_ext
    intro ⟨τ, (a, u)⟩
    refine Fin.cases ?_ ?_ τ (a, u)
    · intro ⟨a, u⟩
      simp [lift, Ne.symm (Fin.succ_ne_zero τ')]
    · intro τ'' ⟨a, u⟩
      by_cases hτ : τ'' = τ'
      · subst hτ
        by_cases hu : u = t <;> simp [lift, hu]
      · simp [lift, hτ]
  have h2 : (MvPolynomial.mapAlgHom (Polynomial.CAlgHom (R := R) (A := S))).comp
      (sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ))).toAlgHom =
      lift.comp (Polynomial.CAlgHom (R := R)) := by
    apply MvPolynomial.algHom_ext
    intro ⟨τ, (a, u)⟩
    refine Fin.cases ?_ ?_ τ (a, u)
    · intro ⟨a, u⟩; simp [lift]
    · intro τ'' ⟨a, u⟩; simp [lift]
  have e1 := AlgHom.congr_fun h1 f
  rw [AlgHom.comp_apply, AlgHom.comp_apply, (mem_multiDualWeylModule.mp hf).2 τ'.succ s t hst] at e1
  exact e1.trans (AlgHom.congr_fun h2 f).symm

end Splitting

section Basis

variable {R : Type*} [CommRing R]

private theorem renameEquiv_prod_rename_bideterminant {Φ Ψ : Type*} [Fintype Φ] [Fintype Ψ]
    {N n : Ψ → ℕ} {μ : Ψ → YoungDiagram} (hμ : ∀ ψ, (μ ψ).colLen 0 ≤ n ψ) (e : Φ ≃ Ψ)
    (T : ∀ i : Φ, BoundedSSYT (N (e i)) (μ (e i))) :
    renameEquiv R (Equiv.sigmaCongrLeft (β := fun ψ ↦ Fin (N ψ) × Fin (n ψ)) e)
        (∏ i : Φ, rename (Sigma.mk i)
          (bideterminant R (μ (e i)) (hμ (e i)) (ssytFilling (T i)))) =
      ∏ ψ : Ψ, rename (Sigma.mk ψ) (bideterminant R (μ ψ) (hμ ψ)
        (ssytFilling (Equiv.piCongrLeft (fun ψ ↦ BoundedSSYT (N ψ) (μ ψ)) e T ψ))) := by
  simp only [renameEquiv_apply, map_prod]
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_
  rw [MvPolynomial.rename_rename, Equiv.piCongrLeft_apply_apply]
  -- `Equiv.sigmaCongrLeft e ⟨i, p⟩ = ⟨e i, p⟩` by definition.
  congr 1

private theorem splitPlaceAlgEquiv_eq_sum_repr {k : ℕ} {N n : Fin (k + 1) → ℕ}
    {μ : Fin (k + 1) → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {f : MvPolynomial (Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)) R}
    (hf : f ∈ multiDualWeylModule R N (fun τ s ↦ (μ τ).rowLen s)) :
    sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ)) f =
      ∑ T₀ : BoundedSSYT (N 0) (μ 0),
        (standardBasis (MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R)
            (N 0) (hμ 0)).repr ⟨sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ)) f,
              splitPlaceAlgEquiv_mem_dualWeylModule hf⟩ T₀ •
          bideterminant (MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R)
            (μ 0) (hμ 0) (ssytFilling T₀) := by
  exact (sum_standardBasis_repr_smul (hμ 0) (splitPlaceAlgEquiv_mem_dualWeylModule hf)).symm

private theorem sigmaFinSuccAlgEquiv_prod_rename_bideterminant_cons {k : ℕ}
    {N n : Fin (k + 1) → ℕ} {μ : Fin (k + 1) → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (T₀ : BoundedSSYT (N 0) (μ 0)) (T' : ∀ τ : Fin k, BoundedSSYT (N τ.succ) (μ τ.succ)) :
    sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ))
        (∏ τ : Fin (k + 1), rename (Sigma.mk τ)
          (bideterminant R (μ τ) (hμ τ)
            (ssytFilling (Fin.cons (α := fun i : Fin (k + 1) ↦ BoundedSSYT (N i) (μ i))
              T₀ T' τ)))) =
      (∏ τ : Fin k, rename (Sigma.mk τ)
          (bideterminant R (μ τ.succ) (hμ τ.succ) (ssytFilling (T' τ)))) •
        bideterminant (MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R)
          (μ 0) (hμ 0) (ssytFilling T₀) := by
  rw [sigmaFinSuccAlgEquiv_prod_rename, Fin.cons_zero, map_bideterminant, smul_eq_C_mul]
  simp_rw [Fin.cons_succ]

private theorem linearIndependent_prod_rename_bideterminant_ssytFilling_fin :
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
      have hmap := congrArg (sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ))) hg
      rw [map_zero, map_sum, ← Fintype.sum_equiv eT _ _ (fun _ ↦ rfl),
        Fintype.sum_prod_type] at hmap
      rw [← hmap]
      refine Finset.sum_congr rfl fun T₀ _ ↦ by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun T' _ ↦ ?_
        have heT : eT (T₀, T') = Fin.cons T₀ T' := rfl
        rw [heT, map_smul, sigmaFinSuccAlgEquiv_prod_rename_bideterminant_cons, smul_assoc]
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
  let eT := Equiv.piCongrLeft (fun τ ↦ BoundedSSYT (N τ) (μ τ)) e.symm
  have hcomp : (fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
      ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ)))) ∘ eT =
      (renameEquiv R σ).toLinearEquiv ∘
        fun T : ∀ i : Fin (Fintype.card Φ), BoundedSSYT (N (e.symm i)) (μ (e.symm i)) ↦
          ∏ i : Fin (Fintype.card Φ), rename (Sigma.mk i)
            (bideterminant R (μ (e.symm i)) (hμ (e.symm i)) (ssytFilling (T i))) :=
    funext fun T ↦ (renameEquiv_prod_rename_bideterminant hμ e.symm T).symm
  exact (linearIndependent_equiv eT).mp (by
    rw [hcomp]
    exact hfin.map' (renameEquiv R σ).toLinearEquiv.toLinearMap
      (LinearEquiv.ker (renameEquiv R σ).toLinearEquiv))

private theorem standardBasis_repr_splitPlaceAlgEquiv_mem_multiDualWeylModule {k : ℕ}
    {N n : Fin (k + 1) → ℕ} {μ : Fin (k + 1) → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {f : MvPolynomial (Σ τ : Fin (k + 1), Fin (N τ) × Fin (n τ)) R}
    (hf : f ∈ multiDualWeylModule R N (fun τ s ↦ (μ τ).rowLen s))
    (T₀ : BoundedSSYT (N 0) (μ 0)) :
    (standardBasis (MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R)
        (N 0) (hμ 0)).repr ⟨sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ)) f,
          splitPlaceAlgEquiv_mem_dualWeylModule hf⟩ T₀ ∈
      multiDualWeylModule R (fun τ : Fin k ↦ N τ.succ) (fun τ s ↦ (μ τ.succ).rowLen s) := by
  let S := MvPolynomial (Σ τ : Fin k, Fin (N τ.succ) × Fin (n τ.succ)) R
  let F := sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ)) f
  let c : BoundedSSYT (N 0) (μ 0) → S := fun T ↦
    (standardBasis S (N 0) (hμ 0)).repr ⟨F, splitPlaceAlgEquiv_mem_dualWeylModule hf⟩ T
  have hF_eq : F = ∑ T : BoundedSSYT (N 0) (μ 0),
      c T • bideterminant S (μ 0) (hμ 0) (ssytFilling T) := splitPlaceAlgEquiv_eq_sum_repr hμ hf
  rw [mem_multiDualWeylModule]
  refine ⟨fun m₂ hm₂ τ' s ↦ ?_, fun τ' s t hst ↦ ?_⟩
  · by_contra hdeg
    have hzero : ∑ T : BoundedSSYT (N 0) (μ 0),
        (c T).coeff m₂ • bideterminant R (μ 0) (hμ 0) (ssytFilling T) = 0 := by
      ext m₁
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum]
      have hFm : (F.coeff m₁).coeff m₂ = 0 := by
        rw [coeff_coeff_sigmaFinSuccAlgEquiv]
        by_contra hnz
        have := (mem_multiDualWeylModule.mp hf).1 _ (mem_support_iff.mpr hnz) τ'.succ s
        exact hdeg (by simpa [Finsupp.equivMapDomain_apply] using this)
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

private theorem multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling_fin :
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
    have hspan_F : sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ)) f ∈
        Submodule.span R (Set.range fun T :
          ∀ τ : Fin (k + 1), BoundedSSYT (N τ) (μ τ) ↦
          sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ)) (∏ τ : Fin (k + 1),
            rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))))) := by
      rw [splitPlaceAlgEquiv_eq_sum_repr hμ hf]
      refine Submodule.sum_mem _ fun T₀ _ ↦ Submodule.span_induction
        (p := fun g _ ↦ g • bideterminant S (μ 0) (hμ 0) (ssytFilling T₀) ∈ _)
        ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [add_smul]; exact Submodule.add_mem _ hx hy)
        (fun r x _ hx ↦ by rw [smul_assoc]; exact Submodule.smul_mem _ r hx)
        (ih (standardBasis_repr_splitPlaceAlgEquiv_mem_multiDualWeylModule hμ hf T₀))
      rintro _ ⟨T', rfl⟩
      refine Submodule.subset_span ⟨Fin.cons T₀ T', ?_⟩
      exact sigmaFinSuccAlgEquiv_prod_rename_bideterminant_cons hμ T₀ T'
    have hpre := Submodule.apply_mem_span_image_of_mem_span
      (sigmaFinSuccAlgEquiv R (fun τ ↦ Fin (N τ) × Fin (n τ))).symm.toLinearMap hspan_F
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
    (rename_sigmaCongrLeft_mem_multiDualWeylModule_iff (R := R) (N := N) (n := n)
      (d := fun τ s ↦ (μ τ).rowLen s) e.symm).mp (by rwa [hfeq])
  have hspan := multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling_fin (R := R)
    (N ∘ e.symm) (n ∘ e.symm) (μ ∘ e.symm) (fun i ↦ hμ (e.symm i)) hf'
  have himg := Submodule.apply_mem_span_image_of_mem_span (renameEquiv R σ).toLinearMap hspan
  rw [AlgEquiv.toLinearMap_apply, renameEquiv_apply, hfeq] at himg
  refine Submodule.span_mono ?_ himg
  rintro _ ⟨_, ⟨T, rfl⟩, rfl⟩
  exact ⟨Equiv.piCongrLeft (fun τ ↦ BoundedSSYT (N τ) (μ τ)) e.symm T,
    (renameEquiv_prod_rename_bideterminant hμ e.symm T).symm⟩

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
    ((linearIndependent_prod_rename_bideterminant_ssytFilling (R := R) N n μ hμ).of_comp
      (multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s)).subtype)
    (by
      let W := multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s)
      intro x _
      have hmem : (x : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R) ∈
          (Submodule.span R (Set.range fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
            (⟨∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))),
              prod_rename_bideterminant_mem_multiDualWeylModule μ hμ
                (fun τ ↦ ssytFilling (T τ))⟩ : W))).map W.subtype := by
        rw [Submodule.map_span, ← Set.range_comp]
        exact multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling (R := R) N n μ hμ
          x.property
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmem
      exact Subtype.ext hyx ▸ hy)

/-- Evaluation of `multiStandardBasis` at a family of bounded semistandard tableaux. -/
@[simp]
theorem coe_multiStandardBasis {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    (R : Type*) [CommRing R] (N : Φ → ℕ) {n : Φ → ℕ} {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    (multiStandardBasis R N hμ T : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R) =
      ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))) := by
  simp [multiStandardBasis]

/-- A product across places `τ` and factors `k : Ω τ` of determinants `det (ξ τ k * X_τ)` lies in
the multi-place dual Weyl module of constant column degree `Fintype.card (Ω τ)` at each place `τ`.
-/
theorem prod_det_mul_X_mem_multiDualWeylModule {R Φ : Type*} [CommRing R] [Fintype Φ]
    [DecidableEq Φ] {N : Φ → ℕ} {p : Φ → Type*} [∀ τ, Fintype (p τ)] [∀ τ, DecidableEq (p τ)]
    {Ω : Φ → Type*} [∀ τ, Fintype (Ω τ)] (ξ : ∀ τ, Ω τ → Matrix (p τ) (Fin (N τ)) R) :
    (∏ τ : Φ, ∏ k : Ω τ, ((ξ τ k).map C * Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
        (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
          MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) R)).det) ∈
      multiDualWeylModule R N (fun τ (_ : Fin (Fintype.card (p τ))) ↦ Fintype.card (Ω τ)) := by
  have hP_eq : (∏ τ : Φ, ∏ k : Ω τ, ((ξ τ k).map C * Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
        (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
          MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) R)).det) =
      ∏ τ : Φ, rename (Sigma.mk τ)
        (∏ k : Ω τ, ((ξ τ k).map C * Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
          (X (i, Fintype.equivFin (p τ) j) :
            MvPolynomial (Fin (N τ) × Fin (Fintype.card (p τ))) R)).det) := by
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    simp only [map_prod, Matrix.map_det_map_C_mul, algebraMap_eq]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2; ext i j; simp
  rw [hP_eq]
  refine prod_rename_mem_multiDualWeylModule fun τ ↦ ?_
  have hdeg : (∑ _ : Ω τ, initialColumns (Fintype.card (p τ)) (Fintype.card (p τ))) =
      fun (_ : Fin (Fintype.card (p τ))) ↦ Fintype.card (Ω τ) := by
    ext s; simp [initialColumns_apply, s.isLt]
  rw [← hdeg]
  refine SetLike.prod_mem_graded (A := dualWeylModule R (N τ))
    (fun _ : Ω τ ↦ initialColumns (Fintype.card (p τ)) (Fintype.card (p τ))) _ fun k _ ↦ ?_
  let e := Fintype.equivFin (p τ)
  have hdet : ((ξ τ k).map C * Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
        (X (i, e j) : MvPolynomial (Fin (N τ) × Fin (Fintype.card (p τ))) R)).det =
      (((ξ τ k).submatrix e.symm id).map C *
        (Matrix.mvPolynomialX (Fin (N τ)) (Fin (Fintype.card (p τ))) R).submatrix id
          (Fin.castLE le_rfl)).det := by
    rw [← Matrix.det_submatrix_equiv_self e.symm,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_map]
    congr 2
    ext i j
    simp [Matrix.mvPolynomialX_apply]
  rw [hdet]
  exact det_map_mul_mvPolynomialX_mem_dualWeylModule le_rfl ((ξ τ k).submatrix e.symm id)

end Basis

section BaseChangeBasis

variable (R S : Type*) {Φ : Type*} [DecidableEq Φ] (N : Φ → ℕ) {n : Φ → ℕ}

variable [CommRing R] [CommRing S] [Algebra R S] {μ : Φ → YoungDiagram}
  (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)

/-- For finitely many places and diagrams with at most `n τ` rows, changing coefficients sends
the multi-place standard basis over `R` to the one over `S`. -/
@[simp]
theorem multiBaseChangeMap_multiStandardBasis [Fintype Φ] (T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    multiBaseChangeMap R S N (fun τ s ↦ (μ τ).rowLen s) (multiStandardBasis R N hμ T) =
      multiStandardBasis S N hμ T := by
  ext1
  simp [map_prod, map_rename, map_bideterminant]

end BaseChangeBasis

end DualWeylModule

end TauCeti
