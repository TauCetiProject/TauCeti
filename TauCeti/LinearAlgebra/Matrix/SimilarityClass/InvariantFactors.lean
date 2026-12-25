/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.Module.InvariantFactors
import TauCeti.LinearAlgebra.Matrix.SimilarityClass
import TauCeti.RingTheory.Polynomial.QuotientSpan

/-!
# The invariant factors of square matrices over a field

An `n × n` matrix `A` over a field `K` makes `Kⁿ` a module over `K[X]`, with `X` acting as `A`,
and two matrices are conjugate exactly when these modules are isomorphic. By the structure theorem
over the principal ideal domain `K[X]`, the module is `∏ i : Fin n, K[X] ⧸ (hᵢ)` for exactly one
family of monic polynomials with `hₙ₋₁ ∣ ⋯ ∣ h₁ ∣ h₀` and `∑ deg hᵢ = n`: the invariant factors of
`A`, padded with `1`. So the conjugacy classes of `n × n` matrices correspond to these families.

These are the conjugacy classes of the monoid of all matrices, invertible or not; two matrices are
conjugate in it exactly when an invertible matrix conjugates one into the other.

## Main definitions

* `TauCeti.invariantFactorChains K n`: the families of `n` monic polynomials, each divisible by the
  next, of total degree `n`.
* `TauCeti.conjClassesMatrixEquiv K n`: the conjugacy classes of `n × n` matrices over `K`
  correspond to these families.

## Main results

* `TauCeti.existsUnique_invariantFactorChains_linearEquiv`: the invariant factors of an
  endomorphism of a vector space of dimension `n` exist and are unique.
* `TauCeti.conjClassesMatrixEquiv_mk_eq_iff`: the characterization of the correspondence.

## References

* P. Garrett, *Abstract Algebra*, Chapter 10, Corollaries 4.0.1 and 5.0.3, for the classification
  of matrices up to similarity by invariant factors.
-/

public section

open Module Polynomial

namespace TauCeti

variable (K : Type*) [Field K] (n : ℕ)

/-- The families `h` of `n` monic polynomials over `K` with `h (n - 1) ∣ ⋯ ∣ h 1 ∣ h 0` and total
degree `n`. They are the possible invariant factors of the `n × n` matrices over `K`, listed with
the largest first and padded with the constant polynomial `1`. -/
def invariantFactorChains : Set (Fin n → K[X]) :=
  {h | (∀ i, (h i).Monic) ∧ (∀ i j, i ≤ j → h j ∣ h i) ∧ ∑ i, (h i).natDegree = n}

variable {K n}

/-- Membership in `invariantFactorChains`, spelled out. -/
@[simp]
theorem mem_invariantFactorChains {h : Fin n → K[X]} :
    h ∈ invariantFactorChains K n ↔
      (∀ i, (h i).Monic) ∧ (∀ i j, i ≤ j → h j ∣ h i) ∧ ∑ i, (h i).natDegree = n :=
  .rfl

/-- **Invariant factors of an endomorphism.** For an endomorphism `g` of a vector space of dimension
`n` there is exactly one family of monic polynomials `h (n - 1) ∣ ⋯ ∣ h 0` of total degree `n` with
`V ≃ ∏ i, K[X] ⧸ (h i)` as `K[X]`-modules, `X` acting on `V` as `g`. -/
theorem existsUnique_invariantFactorChains_linearEquiv {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (g : Module.End K V) (hV : finrank K V = n) :
    ∃! h : Fin n → K[X], h ∈ invariantFactorChains K n ∧
      Nonempty (AEval' g ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span {h i}) := by
  classical
  -- A basis of `V` over `K` generates it over `K[X]`.
  let b := finBasisOfFinrankEq K V hV
  have hb : Submodule.span K[X] (Set.range (AEval'.of g ∘ b)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x ↦ ?_
    obtain ⟨w, rfl⟩ := (AEval'.of g).surjective x
    rw [← b.sum_repr w, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨I, ⟨hI, ⟨e⟩⟩, huniq⟩ := existsUnique_monotone_linearEquiv_pi_quotient _ hb
  -- The ideals are nonzero since `K[X]` has infinite dimension.
  have hI0 (i : Fin n) : I i ≠ ⊥ := by
    intro h0
    have : Module.Finite K (AEval' g) := .equiv (AEval'.of g)
    let p : AEval' g →ₗ[K[X]] K[X] ⧸ I i := LinearMap.proj i ∘ₗ e.toLinearMap
    have hp : Function.Surjective p := (Function.surjective_eval i).comp e.surjective
    have : Module.Finite K (K[X] ⧸ I i) := .of_surjective (p.restrictScalars K) hp
    exact Polynomial.not_finite (.equiv
      ((Submodule.quotEquivOfEqBot (I i) h0).restrictScalars K))
  let h (i : Fin n) : K[X] := normalize (Submodule.IsPrincipal.generator (I i))
  have hspan (i : Fin n) : Ideal.span {h i} = I i := by
    rw [show Ideal.span {h i} = _ from
      Ideal.span_singleton_eq_span_singleton.2 (normalize_associated _),
      Ideal.span_singleton_generator]
  have hmonic (i : Fin n) : (h i).Monic :=
    monic_normalize fun h0 ↦ hI0 i ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).2 h0)
  have e' : AEval' g ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span {h i} :=
    e.trans (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hspan i).symm)
  refine ⟨h, ⟨⟨hmonic, fun i j hij ↦ ?_, ?_⟩, ⟨e'⟩⟩, fun h' ⟨⟨hm', hdvd', _⟩, ⟨f⟩⟩ ↦ ?_⟩
  · rw [← Ideal.span_singleton_le_span_singleton, hspan i, hspan j]
    exact hI hij
  · rw [← finrank_pi_quotient_span_eq_sum_natDegree hmonic, ← (e'.restrictScalars K).finrank_eq,
      ← hV]
    exact ((AEval'.of g).finrank_eq).symm
  · have := huniq (fun i ↦ Ideal.span {h' i})
      ⟨fun i j hij ↦ Ideal.span_singleton_le_span_singleton.2 (hdvd' i j hij), ⟨f⟩⟩
    refine funext fun i ↦ eq_of_monic_of_associated (hm' i) (hmonic i) ?_
    rw [← Ideal.span_singleton_eq_span_singleton, hspan]
    exact congrFun this i

/-- Every family in `invariantFactorChains K n` consists of the invariant factors of a matrix. -/
private theorem exists_matrix_linearEquiv {h : Fin n → K[X]} (hh : h ∈ invariantFactorChains K n) :
    ∃ A : Matrix (Fin n) (Fin n) K,
      Nonempty (AEval' (Matrix.toLin' A) ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span {h i}) := by
  have (i : Fin n) : Module.Finite K (K[X] ⧸ Ideal.span {h i}) := (hh.1 i).finite_quotient
  let N := ∀ i, K[X] ⧸ Ideal.span {h i}
  -- The matrix of the multiplication by `X` in a basis.
  let b : Basis (Fin n) K N := finBasisOfFinrankEq K N
    ((finrank_pi_quotient_span_eq_sum_natDegree hh.1).trans hh.2.2)
  let g : Module.End K N := Algebra.lsmul K K N (X : K[X])
  let A := LinearMap.toMatrix b b g
  refine ⟨A, ⟨LinearEquiv.ofAEval (R := K) (Matrix.toLin' A) b.equivFun.symm fun m ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := b.equivFun.surjective m
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  exact LinearMap.toMatrix_mulVec_repr b b g x

/-- The matrices realizing the families in `invariantFactorChains K n` represent every conjugacy
class exactly once. -/
private theorem bijective_mk_choose_matrix :
    Function.Bijective fun h : invariantFactorChains K n ↦
      ConjClasses.mk (exists_matrix_linearEquiv h.property).choose := by
  constructor
  · intro h h' heq
    obtain ⟨e⟩ := (exists_matrix_linearEquiv h.property).choose_spec
    obtain ⟨e'⟩ := (exists_matrix_linearEquiv h'.property).choose_spec
    obtain ⟨f⟩ := isConj_matrix_iff_nonempty_linearEquiv.1
      (ConjClasses.mk_eq_mk_iff_isConj.1 heq)
    exact Subtype.ext <| (existsUnique_invariantFactorChains_linearEquiv _
      (finrank_fin_fun K)).unique ⟨h.property, ⟨e⟩⟩ ⟨h'.property, ⟨f.trans e'⟩⟩
  · intro c
    obtain ⟨A, rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨h, ⟨hh, ⟨f⟩⟩, -⟩ := existsUnique_invariantFactorChains_linearEquiv
      (Matrix.toLin' A) (finrank_fin_fun K)
    obtain ⟨e⟩ := (exists_matrix_linearEquiv hh).choose_spec
    exact ⟨⟨h, hh⟩, ConjClasses.mk_eq_mk_iff_isConj.2 <|
      isConj_matrix_iff_nonempty_linearEquiv.2 ⟨e.trans f.symm⟩⟩

variable (K n) in
/-- **The rational canonical form as a classification.** The conjugacy classes of `n × n` matrices
over a field `K` correspond to the families of monic polynomials `h (n - 1) ∣ ⋯ ∣ h 0` of total
degree `n`, the class of `A` going to the invariant factors of `A`
(`conjClassesMatrixEquiv_mk_eq_iff`). -/
noncomputable def conjClassesMatrixEquiv :
    ConjClasses (Matrix (Fin n) (Fin n) K) ≃ invariantFactorChains K n :=
  (Equiv.ofBijective _ bijective_mk_choose_matrix).symm

/-- The conjugacy class of `A` corresponds to the family `h` exactly when the `K[X]`-module of `A`
is isomorphic to `∏ i, K[X] ⧸ (h i)`. -/
theorem conjClassesMatrixEquiv_mk_eq_iff {A : Matrix (Fin n) (Fin n) K}
    {h : invariantFactorChains K n} :
    conjClassesMatrixEquiv K n (.mk A) = h ↔
      Nonempty (AEval' (Matrix.toLin' A) ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span {h.val i}) := by
  obtain ⟨e⟩ := (exists_matrix_linearEquiv h.property).choose_spec
  rw [conjClassesMatrixEquiv, Equiv.symm_apply_eq, Equiv.ofBijective_apply,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_matrix_iff_nonempty_linearEquiv]
  exact ⟨fun ⟨f⟩ ↦ ⟨f.trans e⟩, fun ⟨f⟩ ↦ ⟨f.trans e.symm⟩⟩

end TauCeti
