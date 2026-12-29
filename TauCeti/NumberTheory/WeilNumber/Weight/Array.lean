/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Multiset
public import TauCeti.NumberTheory.WeilNumber.GradedPure

import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.RowSymmetric

/-!
# The weight array of a filtered endomorphism

Let `φ` be an endomorphism of a finite-dimensional vector space `V` preserving an increasing
filtration `Fil : ℤ → Submodule K V`. Its *weight array* `TauCeti.weightArray q hFil hφ` is the
finitely supported function on `ℤ × ℤ` whose value at `(i, k)` is the multiplicity of `k` in the
weight multiset `TauCeti.weightMultiset` of the endomorphism that `φ` induces on the graded piece
`gr_i = Fil i ⧸ Fil (i - 1)`. If `φ` is mixed, this is the number of eigenvalues on `gr_i`, with
multiplicity, that are Weil `q`-numbers of weight `k`. In general, an eigenvalue that is not a Weil
number of any weight is counted with weight `0`, by the convention of `TauCeti.weilWeight`. The row
margin at `i` is `dim gr_i`, and, if the filtration runs from `0` to `V`, the column margin at `k`
is the multiplicity of `k` in the weight multiset of `φ`.

The case of interest is the fibre at a missing place `u` of a lisse sheaf with integer weights on an
open curve over a finite field. Here `Fil` is the weight filtration of the sheaf, `φ` a geometric
Frobenius at `u`, and `N` the local monodromy operator, which preserves `Fil`. The row margin is the
weight pattern of the sheaf at the places where it is unramified, and the column margin is the
weight pattern of the local representation at `u`. By Deligne, `φ` is pure of weight `i` on the
graded pieces of the monodromy filtration of `N` on `gr_i`. This makes each row of the array
symmetric about the diagonal, `a (i, i + j) = a (i, i - j)`, since for `j ≥ 0` the power `N ^ j`
identifies the graded pieces of degrees `j` and `-j`. Property A of Ciubotaru and Harris then
compares the two margins: either `N` acts as zero on every `gr_i` and the margins agree, or at the
greatest index where they differ the column margin is larger.

## Main definitions

* `TauCeti.weightArray q hFil hφ`: the weight array of an endomorphism `φ` preserving an increasing
  filtration.

## Main results

* `TauCeti.mapDomain_fst_weightArray_apply`, `TauCeti.mapDomain_snd_weightArray_apply`,
  `TauCeti.degree_weightArray`: the margins and the total sum. For a filtration that need not start
  at `0` or end at `V`, `TauCeti.mapDomain_snd_weightArray_apply_le` bounds the column margin by the
  weight multiplicities of `φ`.
* `TauCeti.IsMixed.mapDomain_fst_weightArray_biSup_weightPart_apply`,
  `TauCeti.IsMixed.mapDomain_snd_weightArray_biSup_weightPart_apply`,
  `TauCeti.IsMixed.degree_weightArray_biSup_weightPart`: the margins and the total sum for the
  filtration by the weights of a mixed endomorphism `ψ`. The row margin gives the weight
  multiplicities of `ψ`.
* `TauCeti.weightArray_conj`: invariance under linear equivalences.
* `TauCeti.weightArray_add_eq_sub`: under purity, the rows are symmetric about the diagonal.
* `TauCeti.support_weightArray_subset_diagonal_iff`: under purity, the array is supported on the
  diagonal exactly when `N` vanishes on every graded piece.
* `TauCeti.forall_gradedPiece_map_eq_zero_iff_forall_finrank_eq`: under purity, for a filtration
  running from `0` to `V`, `N` vanishes on every graded piece exactly when the two margins agree.
* `TauCeti.forall_gradedPiece_map_eq_zero_or_exists_finrank_lt`: otherwise there is an index at
  which `dim gr_i` is smaller than the multiplicity of the weight `i` in `φ`, and above which the
  two agree.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1 (2023), Section 10.2, proof of Theorem 10.3, (10.4)–(10.6), and
  Remark 10.7.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.8.
-/

public section

open Module

namespace TauCeti

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {q : ℝ} {Fil : ℤ → Submodule K V} {φ : End K V}

private theorem finite_support_weightMultiset_gradedPiece_map (q : ℝ) (hFil : Monotone Fil)
    (hφ : ∀ i, Fil i ≤ (Fil i).comap φ) :
    (Function.support fun i ↦
      Multiset.toFinsupp (weightMultiset q (GradedPiece.map φ hφ i))).Finite :=
  (finite_setOf_nontrivial_gradedPiece hFil).subset fun i hi ↦ by
    by_contra h
    rw [Set.mem_ofPred_eq, not_nontrivial_iff_subsingleton] at h
    exact hi (by simp only [weightMultiset_of_subsingleton, map_zero])

/-- The *weight array* of an endomorphism `φ` preserving an increasing filtration `Fil`: the value
at `(i, k)` is the multiplicity of `k` in the weight multiset, relative to `q`, of the endomorphism
of `Fil i ⧸ Fil (i - 1)` induced by `φ`. An eigenvalue that is not a Weil `q`-number of any weight
is counted with weight `0`, as in `TauCeti.weightMultiset`; for mixed `φ` there is none. -/
noncomputable def weightArray (q : ℝ) (hFil : Monotone Fil) (hφ : ∀ i, Fil i ≤ (Fil i).comap φ) :
    ℤ × ℤ →₀ ℕ :=
  (Finsupp.ofSupportFinite
    (fun i ↦ Multiset.toFinsupp (weightMultiset q (GradedPiece.map φ hφ i)))
    (finite_support_weightMultiset_gradedPiece_map q hFil hφ)).uncurry

section Margins

variable (hFil : Monotone Fil) (hφ : ∀ i, Fil i ≤ (Fil i).comap φ)

@[simp]
theorem weightArray_apply (i k : ℤ) :
    weightArray q hFil hφ (i, k) = (weightMultiset q (GradedPiece.map φ hφ i)).count k := by
  rw [weightArray, Finsupp.uncurry_apply_pair, Finsupp.ofSupportFinite_coe,
    Multiset.toFinsupp_apply]

/-- The row margin of the weight array at `i` is the dimension of the graded piece of degree `i`. -/
@[simp]
theorem mapDomain_fst_weightArray_apply (i : ℤ) :
    (weightArray q hFil hφ).mapDomain Prod.fst i = finrank K (GradedPiece Fil i) := by
  rw [weightArray, Finsupp.mapDomain_fst_uncurry_apply, Finsupp.ofSupportFinite_coe,
    ← Finsupp.card_toMultiset_eq_degree, Multiset.toFinsupp_toMultiset, card_weightMultiset]

/-- The column margin of the weight array at `k` is the multiplicity of `k` in the weight multiset
of `φ`, for a filtration that runs from `0` to `V`. -/
theorem mapDomain_snd_weightArray_apply {a b : ℤ} (ha : Fil a = ⊥) (hb : Fil b = ⊤) (k : ℤ) :
    (weightArray q hFil hφ).mapDomain Prod.snd k = (weightMultiset q φ).count k := by
  rw [weightArray, Finsupp.mapDomain_snd_uncurry,
    weightMultiset_eq_sum_weightMultiset_gradedPiece_map hFil hφ ha hb, ← Multiset.toFinsupp_apply,
    map_sum, Finsupp.sum_of_support_subset (s := Finset.Ioc a b) _ (fun i hi ↦ ?_) _ (by simp)]
  · simp only [Finsupp.ofSupportFinite_coe]
  · by_contra h
    have := subsingleton_gradedPiece_of_notMem_Ioc hFil ha hb h
    simp at hi

/-- The column margin of the weight array at `k` is at most the multiplicity of `k` in the weight
multiset of `φ`, for any increasing filtration: it leaves out the weights on the subspaces below the
filtration and on the quotients above it. -/
theorem mapDomain_snd_weightArray_apply_le (k : ℤ) :
    (weightArray q hFil hφ).mapDomain Prod.snd k ≤ (weightMultiset q φ).count k := by
  rw [weightArray, Finsupp.mapDomain_snd_uncurry, Finsupp.sum]
  have h (s : Finset ℤ) :=
    Multiset.count_le_of_le k (sum_weightMultiset_gradedPiece_map_le (q := q) hFil hφ s)
  simp only [Finsupp.ofSupportFinite_coe, ← Multiset.toFinsupp_apply, map_sum] at h ⊢
  exact h _

/-- The entries of the weight array add up to the dimension of `V`, for a filtration that runs from
`0` to `V`. -/
theorem degree_weightArray {a b : ℤ} (ha : Fil a = ⊥) (hb : Fil b = ⊤) :
    (weightArray q hFil hφ).degree = finrank K V := by
  have h : (weightArray q hFil hφ).mapDomain Prod.snd = Multiset.toFinsupp (weightMultiset q φ) :=
    Finsupp.ext (mapDomain_snd_weightArray_apply hFil hφ ha hb)
  rw [← Finsupp.degree_mapDomain Prod.snd, h, ← Finsupp.card_toMultiset_eq_degree,
    Multiset.toFinsupp_toMultiset, card_weightMultiset]

/-- The weight array is invariant under conjugation by a linear equivalence, carrying the filtration
along. -/
theorem weightArray_conj {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : V ≃ₗ[K] W) (hFil' : Monotone fun i ↦ (Fil i).map (e : V →ₗ[K] W))
    (hφ' : ∀ i, (Fil i).map (e : V →ₗ[K] W) ≤ ((Fil i).map (e : V →ₗ[K] W)).comap (e.conj φ)) :
    weightArray q hFil' hφ' = weightArray q hFil hφ := by
  ext ⟨i, k⟩
  rw [weightArray_apply, weightArray_apply, ← GradedPiece.congr_conj_map e (fun _ ↦ rfl) hφ,
    weightMultiset_conj]

end Margins

/-! ### The filtration by the weights of a mixed endomorphism -/

section WeightPart

variable {q' : ℝ} {ψ : End K V} (h : IsMixed q' ψ)
  (hFil : Monotone fun i : ℤ ↦ ⨆ n ≤ i, weightPart q' n ψ)
  (hφ : ∀ i : ℤ, ⨆ n ≤ i, weightPart q' n ψ ≤ (⨆ n ≤ i, weightPart q' n ψ).comap φ)
include h

/-- If `V` is filtered by the weights of a mixed endomorphism `ψ`, the row margin at `i` of the
weight array of `φ` is the multiplicity of the weight `i` of `ψ`. The numbers `q'` and `q` that the
weights of `ψ` and of `φ` refer to may differ. -/
theorem IsMixed.mapDomain_fst_weightArray_biSup_weightPart_apply (i : ℤ) :
    (weightArray q hFil hφ).mapDomain Prod.fst i = (weightMultiset q' ψ).count i := by
  rw [mapDomain_fst_weightArray_apply, h.finrank_gradedPiece_biSup_weightPart]

/-- If `V` is filtered by the weights of a mixed endomorphism, the column margin at `k` of the
weight array of `φ` is the multiplicity of `k` in the weight multiset of `φ`. -/
theorem IsMixed.mapDomain_snd_weightArray_biSup_weightPart_apply (k : ℤ) :
    (weightArray q hFil hφ).mapDomain Prod.snd k = (weightMultiset q φ).count k := by
  obtain ⟨a, ha⟩ := (eventually_biSup_weightPart_eq_bot (q := q') (φ := ψ)).exists
  obtain ⟨b, hb⟩ := h.eventually_biSup_weightPart_eq_top.exists
  exact mapDomain_snd_weightArray_apply hFil hφ ha hb k

/-- If `V` is filtered by the weights of a mixed endomorphism, the entries of the weight array add
up to the dimension of `V`. -/
theorem IsMixed.degree_weightArray_biSup_weightPart :
    (weightArray q hFil hφ).degree = finrank K V := by
  obtain ⟨a, ha⟩ := (eventually_biSup_weightPart_eq_bot (q := q') (φ := ψ)).exists
  obtain ⟨b, hb⟩ := h.eventually_biSup_weightPart_eq_top.exists
  exact degree_weightArray hFil hφ ha hb

end WeightPart

/-! ### Purity and Property A -/

section Purity

variable {N : End K V} {hφ : ∀ i, Fil i ≤ (Fil i).comap φ} {hN : ∀ i, Fil i ≤ (Fil i).comap N}

/-- **The rows of the weight array are symmetric about the diagonal**, if on every graded piece
`gr_i` the endomorphism `φ` is pure of weight `i` on the graded pieces of the monodromy filtration
of the nilpotent operator induced by `N`. -/
theorem weightArray_add_eq_sub (hFil : Monotone Fil)
    (hnil : ∀ i, IsNilpotent (GradedPiece.map N hN i))
    (h : ∀ i, IsGradedPure q i (End.monodromyFiltration (GradedPiece.map N hN i))
      (GradedPiece.map φ hφ i))
    (i j : ℤ) : weightArray q hFil hφ (i, i + j) = weightArray q hFil hφ (i, i - j) := by
  simpa using (h i).count_weightMultiset_add_eq_sub
    (End.isMonodromyFiltration_zero_monodromyFiltration (hnil i)) j

/-- Under the nilpotency and purity hypotheses of `TauCeti.weightArray_add_eq_sub`, the weight
array is supported on the diagonal exactly when `N` induces zero on every graded piece. -/
theorem support_weightArray_subset_diagonal_iff (hFil : Monotone Fil)
    (hnil : ∀ i, IsNilpotent (GradedPiece.map N hN i))
    (h : ∀ i, IsGradedPure q i (End.monodromyFiltration (GradedPiece.map N hN i))
      (GradedPiece.map φ hφ i)) :
    ((weightArray q hFil hφ).support : Set (ℤ × ℤ)) ⊆ Set.diagonal ℤ ↔
      ∀ i, GradedPiece.map N hN i = 0 := by
  have hrow (i : ℤ) : GradedPiece.map N hN i = 0 ↔
      ∀ k ∈ weightMultiset q (GradedPiece.map φ hφ i), k = i := by
    have hF := End.isMonodromyFiltration_zero_monodromyFiltration (hnil i)
    rw [← (h i).isPure_iff_eq_zero hF, add_zero, isPure_iff_isMixed_and_weightMultiset_eq,
      and_iff_right ((h i).isMixed_of_isMonodromyFiltration hF), Multiset.eq_replicate,
      and_iff_right card_weightMultiset]
  simp only [hrow, Set.subset_def, Prod.forall, Finset.mem_coe, Finsupp.mem_support_iff,
    weightArray_apply, Multiset.count_ne_zero, Set.mem_diagonal_iff]
  exact forall₂_congr fun i k ↦ imp_congr_right fun _ ↦ eq_comm

/-- **Equal weight patterns force the monodromy to vanish on the graded pieces.** Let `φ` and `N`
preserve an increasing filtration that runs from `0` to `V`. For every `i`, let `N` be nilpotent on
`gr_i` and `φ` pure of weight `i` on the graded pieces of the monodromy filtration of `N` on `gr_i`.
Then `N` induces zero on every `gr_i` exactly when, for every `i`, the dimension of `gr_i` is the
multiplicity of the weight `i` in `φ`. -/
theorem forall_gradedPiece_map_eq_zero_iff_forall_finrank_eq (hFil : Monotone Fil) {a b : ℤ}
    (ha : Fil a = ⊥) (hb : Fil b = ⊤) (hnil : ∀ i, IsNilpotent (GradedPiece.map N hN i))
    (h : ∀ i, IsGradedPure q i (End.monodromyFiltration (GradedPiece.map N hN i))
      (GradedPiece.map φ hφ i)) :
    (∀ i, GradedPiece.map N hN i = 0) ↔
      ∀ i, finrank K (GradedPiece Fil i) = (weightMultiset q φ).count i := by
  rw [← support_weightArray_subset_diagonal_iff hFil hnil h,
    ← Finsupp.mapDomain_fst_eq_mapDomain_snd_iff (weightArray_add_eq_sub hFil hnil h),
    Finsupp.ext_iff]
  simp only [mapDomain_fst_weightArray_apply, mapDomain_snd_weightArray_apply hFil hφ ha hb]

/-- **Property A for the weights of a filtered endomorphism.** Let `φ` and `N` preserve an
increasing filtration. For every `i`, let `N` be nilpotent on `gr_i` and `φ` pure of weight `i` on
the graded pieces of the monodromy filtration of `N` on `gr_i`. Then either `N` induces zero on
every `gr_i`, or there is an index `i₀` at which the dimension of `gr_{i₀}` is smaller than the
multiplicity of the weight `i₀` in `φ`, while the two agree at every index above `i₀`. The
filtration need not start at `0` or end at `V`. -/
theorem forall_gradedPiece_map_eq_zero_or_exists_finrank_lt (hFil : Monotone Fil)
    (hnil : ∀ i, IsNilpotent (GradedPiece.map N hN i))
    (h : ∀ i, IsGradedPure q i (End.monodromyFiltration (GradedPiece.map N hN i))
      (GradedPiece.map φ hφ i)) :
    (∀ i, GradedPiece.map N hN i = 0) ∨
      ∃ i₀, finrank K (GradedPiece Fil i₀) < (weightMultiset q φ).count i₀ ∧
        ∀ i, i₀ < i → finrank K (GradedPiece Fil i) = (weightMultiset q φ).count i := by
  rw [← support_weightArray_subset_diagonal_iff hFil hnil h]
  refine (Finsupp.support_subset_diagonal_or_exists_mapDomain_fst_lt_mapDomain_snd
    (weightArray_add_eq_sub hFil hnil h)).imp_right fun ⟨j, hj, hlt⟩ ↦ ?_
  simp only [mapDomain_fst_weightArray_apply] at hj hlt
  have hle := mapDomain_snd_weightArray_apply_le (q := q) hFil hφ
  -- The multiplicities in `φ` can exceed the column margin, so take the last index where they
  -- exceed the dimension of the graded piece.
  let S := (weightMultiset q φ).toFinset.filter fun i ↦
    finrank K (GradedPiece Fil i) < (weightMultiset q φ).count i
  have hS {i : ℤ} : i ∈ S ↔ finrank K (GradedPiece Fil i) < (weightMultiset q φ).count i := by
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, and_iff_right_iff_imp]
    exact fun hi ↦ Multiset.count_pos.1 (Nat.zero_lt_of_lt hi)
  have hjS : j ∈ S := hS.2 (hj.trans_le (hle j))
  refine ⟨S.max' ⟨j, hjS⟩, hS.1 (S.max'_mem _), fun i hi ↦ ?_⟩
  refine ((hlt i ((S.le_max' j hjS).trans_lt hi)).trans_le (hle i)).eq_of_not_lt fun hi' ↦ ?_
  exact hi.not_ge (S.le_max' i (hS.2 hi'))

end Purity

end TauCeti
