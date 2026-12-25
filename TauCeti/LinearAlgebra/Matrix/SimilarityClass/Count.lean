/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Module.InvariantFactors
import TauCeti.Algebra.Polynomial.Module.AEval
import TauCeti.Combinatorics.Enumerative.Partition.Multiplicity
import TauCeti.RingTheory.Polynomial.DegreeLT
import TauCeti.RingTheory.QCalculus.FormalProduct

/-!
# Conjugacy classes of square matrices over a field, and their number over a finite field

An `n × n` matrix `A` over a field `K` makes `Kⁿ` a module over `K[X]`, with `X` acting as `A`,
and two matrices are conjugate exactly when these modules are isomorphic. By the structure theorem
over the principal ideal domain `K[X]`, the module is `∏ i : Fin n, K[X] ⧸ (hᵢ)` for exactly one
family of monic polynomials with `hₙ₋₁ ∣ ⋯ ∣ h₁ ∣ h₀` and `∑ deg hᵢ = n`: the invariant factors of
`A`, padded with `1`. So the conjugacy classes of `n × n` matrices correspond to these families.

The successive quotients `eᵢ = hᵢ / hᵢ₊₁` are arbitrary monic polynomials with
`∑ (i + 1) deg eᵢ = n`, and `deg eᵢ` is the multiplicity of the part `i + 1` in a partition of `n`.
Over a field with `q` elements there are `q ^ d` monic polynomials of degree `d`, so there are

`∑_{λ ⊢ n} q ^ ℓ(λ)`

conjugacy classes of `n × n` matrices, `ℓ(λ)` being the number of parts of `λ`. For instance there
are `q` classes for `n = 1` and `q ^ 2 + q` for `n = 2`. The generating function of these numbers
is `∏_{j ≥ 1} (1 - q x ^ j)⁻¹`.

These are the conjugacy classes of the monoid of all matrices, invertible or not; two matrices are
conjugate in it exactly when an invertible matrix conjugates one into the other.

## Main definitions

* `TauCeti.invariantFactorChains K n`: the families of `n` monic polynomials, each divisible by the
  next, of total degree `n`.
* `TauCeti.conjClassesMatrixEquiv K n`: the conjugacy classes of `n × n` matrices over `K`
  correspond to these families.

## Main results

* `Matrix.isConj_iff_nonempty_aeval_linearEquiv`: over a commutative ring `R`, two matrices are
  conjugate exactly when their `R[X]`-modules are isomorphic.
* `TauCeti.existsUnique_invariantFactorChains_linearEquiv`: the invariant factors of an
  endomorphism of a vector space of dimension `n` exist and are unique.
* `TauCeti.conjClassesMatrixEquiv_mk_eq_iff`: the characterization of the correspondence.
* `TauCeti.ncard_invariantFactorChains`, `TauCeti.natCard_conjClasses_matrix`: over any
  field `K` there are `∑_{λ ⊢ n} (Nat.card K) ^ ℓ(λ)` families of invariant factors, and as many
  conjugacy classes of `n × n` matrices; for infinite `K` and `n ≠ 0` both sides are `0`.
* `TauCeti.natCard_conjClasses_end`: the same count for the endomorphisms of a vector space.
* `TauCeti.mk_natCard_conjClasses_matrix`, `TauCeti.mk_natCard_conjClasses_matrix_mul_tprod`: the
  generating function, as a weighted partition series and as an infinite product.

## References

* R. P. Stanley, *Enumerative Combinatorics*, volume 1, second edition, Cambridge University Press,
  2012, Proposition 1.10.2 and (1.103), (1.112), where the classes are counted through the primary
  decomposition.
* P. Garrett, *Abstract Algebra*, Chapter 10, Corollaries 4.0.1 and 5.0.3, for the classification
  of matrices up to similarity by invariant factors.
-/

public section

open Finset Module Polynomial

section Conj

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Two square matrices over a commutative ring are conjugate if and only if the `R[X]`-modules on
which `X` acts by these matrices are isomorphic. -/
theorem Matrix.isConj_iff_nonempty_aeval_linearEquiv {A B : Matrix ι ι R} :
    IsConj A B ↔ Nonempty (AEval' (Matrix.toLin' A) ≃ₗ[R[X]] AEval' (Matrix.toLin' B)) := by
  rw [AEval'.nonempty_linearEquiv_iff]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (Matrix.toLinAlgEquiv' : Matrix ι ι R ≃ₐ[R] _).toMonoidHom.map_isConj h
    exact ⟨LinearMap.GeneralLinearGroup.toLinearEquiv u, LinearMap.congr_fun hu.eq⟩
  · rintro ⟨e, he⟩
    have hu : IsConj (Matrix.toLinAlgEquiv' A) (Matrix.toLinAlgEquiv' B) :=
      ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, LinearMap.ext he⟩
    simpa using (Matrix.toLinAlgEquiv' : Matrix ι ι R ≃ₐ[R] _).symm.toMonoidHom.map_isConj hu

end Conj

namespace TauCeti

section InvariantFactors

variable (K : Type*) [Field K] (n : ℕ)

/-- The families `h` of `n` monic polynomials over `K` with `h (n - 1) ∣ ⋯ ∣ h 1 ∣ h 0` and total
degree `n`. They are the possible invariant factors of the `n × n` matrices over `K`, listed with
the largest first and padded with the constant polynomial `1`. -/
def invariantFactorChains : Set (Fin n → K[X]) :=
  {h | (∀ i, (h i).Monic) ∧ (∀ i j, i ≤ j → h j ∣ h i) ∧ ∑ i, (h i).natDegree = n}

variable {K n}

/-- Membership in `invariantFactorChains`, spelled out. -/
theorem mem_invariantFactorChains {h : Fin n → K[X]} :
    h ∈ invariantFactorChains K n ↔
      (∀ i, (h i).Monic) ∧ (∀ i j, i ≤ j → h j ∣ h i) ∧ ∑ i, (h i).natDegree = n :=
  .rfl

/-- The dimension of `∏ i, K[X] ⧸ (h i)` is the total degree of the monic polynomials `h i`. -/
private theorem finrank_pi_quotient {h : Fin n → K[X]} (hm : ∀ i, (h i).Monic) :
    finrank K (∀ i, K[X] ⧸ Ideal.span {h i}) = ∑ i, (h i).natDegree := by
  have (i : Fin n) : Module.Finite K (K[X] ⧸ Ideal.span {h i}) := (hm i).finite_quotient
  rw [finrank_pi_fintype]
  exact sum_congr rfl fun i _ ↦ finrank_quotient_span_eq_natDegree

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
  · rw [← finrank_pi_quotient hmonic, ← (e'.restrictScalars K).finrank_eq, ← hV]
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
  let b : Basis (Fin n) K N := finBasisOfFinrankEq K N ((finrank_pi_quotient hh.1).trans hh.2.2)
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
    obtain ⟨f⟩ := Matrix.isConj_iff_nonempty_aeval_linearEquiv.1
      (ConjClasses.mk_eq_mk_iff_isConj.1 heq)
    exact Subtype.ext <| (existsUnique_invariantFactorChains_linearEquiv _
      (finrank_fin_fun K)).unique ⟨h.property, ⟨e⟩⟩ ⟨h'.property, ⟨f.trans e'⟩⟩
  · intro c
    obtain ⟨A, rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨h, ⟨hh, ⟨f⟩⟩, -⟩ := existsUnique_invariantFactorChains_linearEquiv
      (Matrix.toLin' A) (finrank_fin_fun K)
    obtain ⟨e⟩ := (exists_matrix_linearEquiv hh).choose_spec
    exact ⟨⟨h, hh⟩, ConjClasses.mk_eq_mk_iff_isConj.2 <|
      Matrix.isConj_iff_nonempty_aeval_linearEquiv.2 ⟨e.trans f.symm⟩⟩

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
    ConjClasses.mk_eq_mk_iff_isConj, Matrix.isConj_iff_nonempty_aeval_linearEquiv]
  exact ⟨fun ⟨f⟩ ↦ ⟨f.trans e⟩, fun ⟨f⟩ ↦ ⟨f.trans e.symm⟩⟩

end InvariantFactors

section Count

variable {K : Type*} [Field K] {n : ℕ}

/-- The multiplicity vectors `d` of the partitions of `n`: there are `d j` parts equal to `j + 1`.
-/
private abbrev MultVec (n : ℕ) : Type := {d : Fin n → ℕ // ∑ j, (j.val + 1) * d j = n}

/-- The partitions of `n` correspond to their multiplicity vectors, and the number of parts is the
sum of the multiplicities. -/
private theorem exists_multVec_equiv (n : ℕ) :
    ∃ E : MultVec n ≃ n.Partition, ∀ d, (E d).parts.card = ∑ j, d.val j := by
  let F (d : MultVec n) : n.Partition :=
    { parts := (Finsupp.equivFunOnFinite.symm d.val).toMultiset.map (fun j ↦ j.val + 1)
      parts_pos := by simp +contextual
      parts_sum := by
        rw [Finsupp.sum_map_toMultiset, Finsupp.sum_fintype _ _ (by simp)]
        simpa [mul_comm] using d.property }
  have hF : Function.Bijective F := by
    refine ⟨fun d d' h ↦ ?_, fun μ ↦ ?_⟩
    · have hinj : Function.Injective fun j : Fin n ↦ j.val + 1 :=
        (add_left_injective 1).comp Fin.val_injective
      exact Subtype.ext <| Finsupp.equivFunOnFinite.symm.injective <|
        (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp) <|
          Multiset.map_injective hinj <| congrArg Nat.Partition.parts h
    · let μ' : {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ n} :=
        ⟨⟨n, μ⟩, fun _ hi ↦ μ.le_of_mem_parts hi⟩
      have hs := (boundedSigmaPartitionEquivFinsupp n).symm_apply_apply μ'
      refine ⟨⟨boundedSigmaPartitionEquivFinsupp n μ', ?_⟩, Nat.Partition.ext ?_⟩
      · have := fst_boundedSigmaPartitionEquivFinsupp_symm (boundedSigmaPartitionEquivFinsupp n μ')
        rw [hs, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
        simpa [mul_comm] using this.symm
      · have := parts_boundedSigmaPartitionEquivFinsupp_symm
          (boundedSigmaPartitionEquivFinsupp n μ')
        rw [hs] at this
        simpa [F] using this.symm
  refine ⟨.ofBijective F hF, fun d ↦ ?_⟩
  simp [F, Finsupp.card_toMultiset, Finsupp.sum_fintype]

/-- The total degree of the products `∏ j ≥ i, e j` counts the degree of `e j` with multiplicity
`j + 1`. -/
private theorem sum_natDegree_prod_Ici {e : Fin n → K[X]} (he : ∀ j, (e j).Monic) :
    ∑ i, (∏ j ∈ Ici i, e j).natDegree = ∑ j, (j.val + 1) * (e j).natDegree := by
  simp_rw [natDegree_prod_of_monic _ _ fun j _ ↦ he j]
  rw [sum_comm' (t' := univ) (s' := fun j ↦ Iic j) (by simp)]
  simp

/-- A family of monic polynomials, each divisible by the next, consists of the products
`∏ j ≥ i, e j` of its successive quotients `e`. -/
private theorem exists_eq_prod_Ici {h : Fin n → K[X]} (hm : ∀ i, (h i).Monic)
    (hdvd : ∀ i j, i ≤ j → h j ∣ h i) :
    ∃ e : Fin n → K[X], (∀ j, (e j).Monic) ∧ ∀ i, h i = ∏ j ∈ Ici i, e j := by
  -- Extend the family by `1` to all natural numbers.
  let H (k : ℕ) : K[X] := if hk : k < n then h ⟨k, hk⟩ else 1
  have hH (i : Fin n) : H i = h i := dite_eq_left i.isLt
  have hHm (k : ℕ) : (H k).Monic := by
    unfold H
    split_ifs
    exacts [hm _, monic_one]
  have hHdvd (k : ℕ) : H (k + 1) ∣ H k := by
    by_cases hk : k + 1 < n
    · simpa [H, hk, Nat.lt_of_succ_lt hk] using hdvd _ _ (Fin.mk_le_mk.2 k.le_succ)
    · simp [H, hk]
  choose E hE using hHdvd
  have hprod (m : ℕ) (hmn : m ≤ n) : ∏ k ∈ Ico m n, E k = H m := by
    induction hmn using Nat.decreasingInduction with
    | self => simp [H]
    | @of_succ k hk ih => rw [prod_eq_prod_Ico_succ_bot hk, ih, hE k, mul_comm]
  refine ⟨fun j ↦ E j, fun j ↦ (hHm _).of_mul_monic_left (hE j ▸ hHm j), fun i ↦ ?_⟩
  rw [← hH, ← hprod i i.isLt.le, ← Fin.map_valEmbedding_Ici, prod_map]
  rfl

/-- A family of monic polynomials is determined by its products `∏ j ≥ i, e j`. -/
private theorem eq_of_prod_Ici_eq {e e' : Fin n → K[X]} (he : ∀ j, (e j).Monic)
    (h : ∀ i, ∏ j ∈ Ici i, e j = ∏ j ∈ Ici i, e' j) : e = e' := by
  funext i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have hi := h i
    rw [← mul_prod_Ioi_eq_prod_Ici, ← mul_prod_Ioi_eq_prod_Ici,
      ← prod_congr rfl fun j hj ↦ ih j (mem_Ioi.1 hj)] at hi
    exact mul_right_cancel₀ (monic_prod_of_monic _ _ fun j _ ↦ he j).ne_zero hi

/-- The families in `invariantFactorChains K n` correspond to a multiplicity vector `d` of a
partition of `n` with, for each `j`, a monic polynomial of degree `d j`: the successive quotients.
-/
private theorem nonempty_sigma_equiv_invariantFactorChains :
    Nonempty ((Σ d : MultVec n, ∀ j, {f : K[X] | f.Monic ∧ f.natDegree = d.val j}) ≃
      invariantFactorChains K n) := by
  refine ⟨.ofBijective (fun x ↦ ⟨fun i ↦ ∏ j ∈ Ici i, (x.2 j).val, fun i ↦
    monic_prod_of_monic _ _ fun j _ ↦ (x.2 j).property.1, fun i j hij ↦
    prod_dvd_prod_of_subset _ _ _ (Ici_subset_Ici.2 hij), ?_⟩) ⟨?_, fun h ↦ ?_⟩⟩
  · rw [sum_natDegree_prod_Ici fun j ↦ (x.2 j).property.1]
    simp_rw [(x.2 _).property.2]
    exact x.1.property
  · rintro ⟨⟨d, hd⟩, f⟩ ⟨⟨d', hd'⟩, f'⟩ hff'
    have heq := eq_of_prod_Ici_eq (fun j ↦ (f j).property.1) (congrFun (congrArg Subtype.val hff'))
    obtain rfl : d = d' := funext fun j ↦ by
      exact (f j).property.2.symm.trans <| (congrArg natDegree (congrFun heq j)).trans
        (f' j).property.2
    obtain rfl : f = f' := funext fun j ↦ Subtype.ext (congrFun heq j)
    rfl
  · obtain ⟨h, hm, hdvd, hdeg⟩ := h
    obtain ⟨e, he, hprod⟩ := exists_eq_prod_Ici hm hdvd
    refine ⟨⟨⟨fun j ↦ (e j).natDegree, ?_⟩, fun j ↦ ⟨e j, he j, rfl⟩⟩, ?_⟩
    · simpa only [← hprod, hdeg] using (sum_natDegree_prod_Ici he).symm
    · exact Subtype.ext (funext fun i ↦ (hprod i).symm)

/-- There are `∑_{λ ⊢ n} (Nat.card K) ^ ℓ(λ)` families in `invariantFactorChains K n`. For infinite
`K` and `n ≠ 0` both sides are `0`. -/
theorem ncard_invariantFactorChains (K : Type*) [Field K] (n : ℕ) :
    (invariantFactorChains K n).ncard = ∑ μ : n.Partition, Nat.card K ^ μ.parts.card := by
  classical
  obtain ⟨E, hE⟩ := exists_multVec_equiv n
  obtain ⟨Φ⟩ := nonempty_sigma_equiv_invariantFactorChains (K := K) (n := n)
  let _ : Fintype (MultVec n) := .ofEquiv _ E.symm
  have hfib (d : MultVec n) :
      Nat.card (∀ j, {f : K[X] | f.Monic ∧ f.natDegree = d.val j}) =
        Nat.card K ^ (E d).parts.card := by
    simp_rw [Nat.card_pi, Nat.card_coe_set_eq, ncard_setOf_monic_natDegree_eq, prod_pow_eq_pow_sum,
      hE]
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr Φ, ← E.sum_comp]
  simp_rw [← hfib]
  by_cases h : ∀ d : MultVec n, Finite (∀ j, {f : K[X] | f.Monic ∧ f.natDegree = d.val j})
  · exact Nat.card_sigma
  -- Otherwise `K` is infinite and `n ≠ 0`, and all fibres are infinite.
  · obtain ⟨d₀, hd₀⟩ := not_forall.1 h
    have := not_finite_iff_infinite.1 hd₀
    obtain ⟨hK, hd₀⟩ := pow_eq_zero_iff'.1 ((hfib d₀).symm.trans Nat.card_eq_zero_of_infinite)
    have hn : n ≠ 0 := by
      rintro rfl
      simp at hd₀
    have := Infinite.sigma_of_right (a := d₀)
      (β := fun d : MultVec n ↦ ∀ j, {f : K[X] | f.Monic ∧ f.natDegree = d.val j})
    rw [Nat.card_eq_zero_of_infinite, eq_comm]
    refine sum_eq_zero fun d _ ↦ (hfib d).trans (pow_eq_zero_iff'.2 ⟨hK, fun h0 ↦ hn ?_⟩)
    rw [← (E d).parts_sum, Multiset.card_eq_zero.1 h0, Multiset.sum_zero]

/-- **The number of conjugacy classes of matrices.** Over a field `K` there are
`∑_{λ ⊢ n} (Nat.card K) ^ ℓ(λ)` conjugacy classes of `n × n` matrices, where `ℓ(λ)` is the number
of parts of the partition `λ`. For infinite `K` and `n ≠ 0` there are infinitely many classes, and
both sides are `0`. -/
theorem natCard_conjClasses_matrix (K : Type*) [Field K] (n : ℕ) :
    Nat.card (ConjClasses (Matrix (Fin n) (Fin n) K)) =
      ∑ μ : n.Partition, Nat.card K ^ μ.parts.card := by
  rw [Nat.card_congr (conjClassesMatrixEquiv K n), Nat.card_coe_set_eq,
    ncard_invariantFactorChains]

/-- The endomorphisms of a vector space `V` of dimension `n` over `K` fall into
`∑_{λ ⊢ n} (Nat.card K) ^ ℓ(λ)` conjugacy classes. -/
theorem natCard_conjClasses_end {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V] :
    Nat.card (ConjClasses (Module.End K V)) =
      ∑ μ : (finrank K V).Partition, Nat.card K ^ μ.parts.card := by
  rw [← natCard_conjClasses_matrix]
  exact Nat.card_congr (algEquivMatrix (finBasis K V)).toMulEquiv.conjClassesEquiv

/-- The generating function of the numbers of conjugacy classes of `n × n` matrices over `K` is the
partition series with every part weighted by `Nat.card K`. -/
theorem mk_natCard_conjClasses_matrix (K R : Type*) [Field K] [Semiring R] :
    PowerSeries.mk (fun n ↦ (Nat.card (ConjClasses (Matrix (Fin n) (Fin n) K)) : R)) =
      Nat.Partition.partCountGenFun (Nat.card K : R) := by
  ext n
  simp [natCard_conjClasses_matrix]

open scoped PowerSeries.WithPiTopology in
/-- **The generating function of the numbers of conjugacy classes of matrices** over a field with
`q` elements is `∏_{j ≥ 1} (1 - q X ^ j)⁻¹`: its product with the infinite product
`∏_{j ≥ 1} (1 - q X ^ j)`, which converges by `hasProd_formalQPochhammerTail`, is `1`. -/
theorem mk_natCard_conjClasses_matrix_mul_tprod (K R : Type*) [Field K] [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.mk (fun n ↦ (Nat.card (ConjClasses (Matrix (Fin n) (Fin n) K)) : R)) *
      ∏' j : ℕ, (1 - PowerSeries.C (Nat.card K : R) * PowerSeries.X ^ (j + 1)) = 1 := by
  rw [mk_natCard_conjClasses_matrix, (hasProd_formalQPochhammerTail _).tprod_eq,
    Nat.Partition.partCountGenFun_mul_formalQPochhammerTail]

end Count

end TauCeti
