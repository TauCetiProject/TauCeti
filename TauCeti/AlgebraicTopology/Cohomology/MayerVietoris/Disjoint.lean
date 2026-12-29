/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Compl

/-!
# Relative classes supported on disjoint closed sets

Let `S` and `T` be disjoint closed subsets of a topological space `X`, and write `Hⁿ(-)` for
relative singular cohomology. A class of `Hⁿ(X, X ∖ (S ∪ T))` is supported near `S ∪ T`; since `S`
and `T` are disjoint, it splits as the sum of a class supported near `S` and a class supported near
`T`. This file proves the splitting in the form in which it is used to add up local
contributions: if `c ∈ Hⁿ(X, X ∖ (S ∪ T))`, `a ∈ Hⁿ(X, X ∖ S)` and `b ∈ Hⁿ(X, X ∖ T)` agree on the
open set `X ∖ T` around `S`, and on the open set `X ∖ S` around `T`, then `c` is the sum of the
restrictions of `a` and `b`
(`TopCat.eq_singularCohomologyComplRestrict_add_of_disjoint`).

Here `c` and `a` *agree on `X ∖ T`* when they have the same pull-back to the pair
`(X ∖ T, (X ∖ T) ∖ S)`, along the inclusions into `(X, X ∖ (S ∪ T))`
(`TopPair.interPairMapOfSubset`) and into `(X, X ∖ S)` (`TopPair.excisionMap`).

The proof combines two exact sequences. Since `S ∩ T` is empty, `Hⁿ⁺¹(X, X ∖ (S ∩ T))` vanishes,
so by the Mayer–Vietoris sequence of the pairs `(X, X ∖ S)` and `(X, X ∖ T)`
(`TopCat.exists_sub_eq_of_singularCohomologyComplMayerVietorisδ_eq_zero`) the difference
`c - a - b` is a difference of restrictions of classes `a'` and `b'`, so `c` is the sum of the
restrictions of `a + a'` and `b - b'`. Restricted to `(X ∖ T, (X ∖ T) ∖ S)`, every class of
`Hⁿ(X, X ∖ T)` vanishes, as the inclusion factors through `X ∖ T`
(`TopCat.singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict_eq_zero`); so
`a + a'` and `a` have the same restriction there, and `a' = 0` by excision of `T`
(`TopPair.injective_singularCohomologyMap_excisionMap_of_isClosed_subset`). Symmetrically
`b' = 0`.

**Finitely many sets.** For pairwise disjoint closed sets `S i`, `i` in a finite type, the same
holds with neighbourhoods of the pieces chosen freely: if `U i` is an open neighbourhood of `S i`
meeting the union of the `S j` only in `S i`, and `c ∈ Hⁿ(X, X ∖ ⋃ i, S i)` agrees with
`a i ∈ Hⁿ(X, X ∖ S i)` on `U i` for every `i`, then `c` is the sum of the restrictions of the `a i`
(`TopCat.eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint`). Adding one set at a time by
the Mayer–Vietoris sequence shows that `c` is some sum of restrictions of classes `a' i`;
restricted to `(U i, U i ∖ S i)` that sum only sees `a' i`, so `a' i = a i` by excision onto
`U i`. This is the form in which the relative Euler class of a section is computed from its
zeros, one component of the zero set at a time.

## Main results

* `TopCat.eq_singularCohomologyComplRestrict_add_of_disjoint`: the splitting of a relative class
  supported on two disjoint closed sets.
* `TopCat.exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint`: a relative class
  supported on finitely many pairwise disjoint closed sets is a sum of classes supported on each.
* `TopCat.eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint`: the splitting of such a
  class, computed from its restrictions near each set.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, the Mayer–Vietoris sequence of the pairs `(X, X ∖ K)` and `(X, X ∖ L)` in the proof
  of Lemma 3.36.
-/

public section

noncomputable section

open CategoryTheory Function Limits

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {M : C} {X : TopCat.{w}} {S T : Set X}

/-- Let `S, T ⊆ U`. On the pair `(X ∖ T, (X ∖ T) ∖ S)`, the restriction to `Hⁿ(X, X ∖ U)` of
`a ∈ Hⁿ(X, X ∖ S)` plus that of `b ∈ Hⁿ(X, X ∖ T)` only sees `a`: the pair lies in `X ∖ T`, so `b`
restricts to zero there. -/
private lemma singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict_add
    {U : Set X} (hSU : S ⊆ U) (hTU : T ⊆ U) (h : Tᶜ ∩ Sᶜ ⊆ Uᶜ) {n : ℕ}
    (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n)
    (b : (TopPair.ofSubset Tᶜ).singularCohomology R k M n) :
    TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset h) n
        (singularCohomologyComplRestrict R k M hSU n a +
          singularCohomologyComplRestrict R k M hTU n b) =
      TopPair.singularCohomologyMap (TopPair.excisionMap Tᶜ Sᶜ) n a := by
  rw [map_add,
    singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict_eq_zero hTU h
      subset_rfl, add_zero,
    singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict,
    TopPair.interPairMapOfSubset_eq_excisionMap]

/-- **A relative class supported on two disjoint closed sets is a sum.** Let `S` and `T` be
disjoint closed subsets of `X`. If `c ∈ Hⁿ(X, X ∖ (S ∪ T))` has the same restriction as
`a ∈ Hⁿ(X, X ∖ S)` to the pair `(X ∖ T, (X ∖ T) ∖ S)`, and the same restriction as
`b ∈ Hⁿ(X, X ∖ T)` to the pair `(X ∖ S, (X ∖ S) ∖ T)`, then `c` is the sum of the restrictions of
`a` and `b` to `Hⁿ(X, X ∖ (S ∪ T))`. -/
theorem eq_singularCohomologyComplRestrict_add_of_disjoint (hS : IsClosed S) (hT : IsClosed T)
    (hST : Disjoint S T) {n : ℕ} (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n)
    (b : (TopPair.ofSubset Tᶜ).singularCohomology R k M n)
    (c : (TopPair.ofSubset (S ∪ T)ᶜ).singularCohomology R k M n)
    (ha : TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (TopPair.interPairMapOfSubset
        ((Set.inter_comm Tᶜ Sᶜ).trans (Set.compl_union S T).symm).subset) n c =
      TopPair.singularCohomologyMap (TopPair.excisionMap Tᶜ Sᶜ) n a)
    (hb : TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (TopPair.interPairMapOfSubset
        (Set.compl_union S T).symm.subset) n c =
      TopPair.singularCohomologyMap (TopPair.excisionMap Sᶜ Tᶜ) n b) :
    c = singularCohomologyComplRestrict R k M Set.subset_union_left n a +
      singularCohomologyComplRestrict R k M Set.subset_union_right n b := by
  -- The class `c - a - b` is killed by the connecting morphism, whose target vanishes, so it is a
  -- difference of restrictions of classes `a'` and `b'`.
  have hzero : IsZero ((TopPair.ofSubset (S ∩ T)ᶜ).singularCohomology R k M (n + 1)) :=
    TopPair.isZero_singularCohomology_ofSubset_compl_of_eq_empty R k M
      (Set.disjoint_iff_inter_eq_empty.1 hST) _
  obtain ⟨a', b', hd⟩ := exists_sub_eq_of_singularCohomologyComplMayerVietorisδ_eq_zero hS hT rfl
    (c - singularCohomologyComplRestrict R k M Set.subset_union_left n a -
      singularCohomologyComplRestrict R k M Set.subset_union_right n b)
    (by rw [hzero.eq_of_tgt (singularCohomologyComplMayerVietorisδ R k M hS hT n (n + 1)) 0]
        simp only [ModuleCat.hom_zero, LinearMap.zero_apply])
  -- So `c` is the sum of the restrictions of `a + a'` and `b - b'`.
  have hc : c = singularCohomologyComplRestrict R k M Set.subset_union_left n (a + a') +
      singularCohomologyComplRestrict R k M Set.subset_union_right n (b - b') := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq] at hd
    rw [map_add, map_sub, ← hd]
    abel
  -- On `(X ∖ T, (X ∖ T) ∖ S)` the class `c` restricts as `a + a'` and as `a`, so `a' = 0` by
  -- excision of `T`; symmetrically `b' = 0`.
  rw [hc, singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict_add] at ha
  rw [hc, add_comm,
    singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict_add] at hb
  have ha' : a' = 0 := by
    simpa using TopPair.injective_singularCohomologyMap_excisionMap_of_isClosed_subset
      hT.isOpen_compl hS (Set.subset_compl_iff_disjoint_right.2 hST) n ha
  have hb' : b' = 0 := by
    simpa using TopPair.injective_singularCohomologyMap_excisionMap_of_isClosed_subset
      hS.isOpen_compl hT (Set.subset_compl_iff_disjoint_left.2 hST) n hb
  rw [hc, ha', hb', add_zero, sub_zero]

/-! ### Finitely many disjoint closed sets -/

variable {ι : Type*} {S : ι → Set X}

/-- Let `S i` be pairwise disjoint closed sets, contained in a set `U`, and let `s` be a finite
set of indices. Every class of `Hⁿ(X, X ∖ T)`, for `T` inside the union of the `S i` with `i ∈ s`,
restricts in `Hⁿ(X, X ∖ U)` to a sum of restrictions of classes of the `Hⁿ(X, X ∖ S i)`, `i ∈ s`.
The induction on `s` adds one set at a time by the Mayer–Vietoris sequence. -/
private lemma exists_singularCohomologyComplRestrict_eq_sum
    (hS : ∀ i, IsClosed (S i)) (hd : Pairwise (Disjoint on S)) {U : Set X} (hSU : ∀ i, S i ⊆ U)
    {n : ℕ} (s : Finset ι) {T : Set X} (hTs : T ⊆ ⋃ i ∈ s, S i) (hTU : T ⊆ U)
    (c : (TopPair.ofSubset Tᶜ).singularCohomology R k M n) :
    ∃ a : ∀ i, (TopPair.ofSubset (S i)ᶜ).singularCohomology R k M n,
      singularCohomologyComplRestrict R k M hTU n c =
        ∑ i ∈ s, singularCohomologyComplRestrict R k M (hSU i) n (a i) := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty =>
    -- `T` is empty, so `Hⁿ(X, X ∖ T)` vanishes.
    have hzero : IsZero ((TopPair.ofSubset Tᶜ).singularCohomology R k M n) :=
      TopPair.isZero_singularCohomology_ofSubset_compl_of_eq_empty R k M
        (Set.subset_empty_iff.1 (by simpa using hTs)) n
    refine ⟨0, ?_⟩
    rw [hzero.eq_of_src (singularCohomologyComplRestrict R k M hTU n) 0]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, Finset.sum_empty]
  | @insert j s hj ih =>
    set T' := ⋃ i ∈ s, S i with hT'_def
    have hT' : IsClosed T' := s.finite_toSet.isClosed_biUnion fun i _ ↦ hS i
    have hjT' : Disjoint (S j) T' :=
      Set.disjoint_iUnion₂_right.2 fun i hi ↦ hd (ne_of_mem_of_not_mem hi hj).symm
    have hT : T ⊆ S j ∪ T' := by simpa [hT'_def, Finset.set_biUnion_insert] using hTs
    have hT'U : T' ⊆ U := Set.iUnion₂_subset fun i _ ↦ hSU i
    -- Since `S j ∩ T'` is empty, `Hⁿ⁺¹(X, X ∖ (S j ∩ T'))` vanishes, so by the Mayer–Vietoris
    -- sequence the restriction of `c` to `Hⁿ(X, X ∖ (S j ∪ T'))` is `b - b'` for classes `b` of
    -- `Hⁿ(X, X ∖ S j)` and `b'` of `Hⁿ(X, X ∖ T')`.
    have hzero : IsZero ((TopPair.ofSubset (S j ∩ T')ᶜ).singularCohomology R k M (n + 1)) :=
      TopPair.isZero_singularCohomology_ofSubset_compl_of_eq_empty R k M
        (Set.disjoint_iff_inter_eq_empty.1 hjT') _
    obtain ⟨b, b', hbb'⟩ := exists_sub_eq_of_singularCohomologyComplMayerVietorisδ_eq_zero
      (hS j) hT' rfl (singularCohomologyComplRestrict R k M hT n c)
      (by rw [hzero.eq_of_tgt (singularCohomologyComplMayerVietorisδ R k M (hS j) hT' n (n + 1)) 0]
          simp only [ModuleCat.hom_zero, LinearMap.zero_apply])
    -- By induction `b'` restricts to a sum over `s`; adding `b` gives the sum over `insert j s`.
    obtain ⟨a', ha'⟩ := ih subset_rfl hT'U b'
    refine ⟨Function.update (-a') j b, ?_⟩
    rw [Finset.sum_insert hj, Function.update_self,
      ← singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict hT
        (Set.union_subset (hSU j) hT'U), ← hbb', map_sub,
      singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict,
      singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict, ha', sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj), Pi.neg_apply, map_neg]

/-- **Relative classes supported on finitely many disjoint closed sets are sums.** Let `S i`, for
`i` in a finite type `ι`, be pairwise disjoint closed subsets of `X`. Every class of
`Hⁿ(X, X ∖ ⋃ i, S i)` is a sum of restrictions of classes of the `Hⁿ(X, X ∖ S i)`. -/
theorem exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint [Fintype ι]
    (hS : ∀ i, IsClosed (S i)) (hd : Pairwise (Disjoint on S)) {n : ℕ}
    (c : (TopPair.ofSubset (⋃ i, S i)ᶜ).singularCohomology R k M n) :
    ∃ a : ∀ i, (TopPair.ofSubset (S i)ᶜ).singularCohomology R k M n,
      c = ∑ i, singularCohomologyComplRestrict R k M (Set.subset_iUnion S i) n (a i) := by
  obtain ⟨a, ha⟩ := exists_singularCohomologyComplRestrict_eq_sum hS hd (Set.subset_iUnion S)
    Finset.univ (by simp) subset_rfl c
  exact ⟨a, by rwa [singularCohomologyComplRestrict_self_apply] at ha⟩

/-- **A relative class supported on finitely many disjoint closed sets is a sum.** Let `S i`,
for `i` in a finite type `ι`, be pairwise disjoint closed subsets of `X`, and let `U i` be an open
neighbourhood of `S i` meeting the union of the `S j` only in `S i`. If
`c ∈ Hⁿ(X, X ∖ ⋃ i, S i)` has the same restriction as `a i ∈ Hⁿ(X, X ∖ S i)` to the pair
`(U i, U i ∖ S i)` for every `i`, then `c` is the sum of the restrictions of the `a i` to
`Hⁿ(X, X ∖ ⋃ i, S i)`.

Such classes `a i` exist and are unique, by excision onto `U i`
(`TopPair.surjective_singularCohomologyMap_excisionMap_of_isClosed_subset`,
`TopPair.injective_singularCohomologyMap_excisionMap_of_isClosed_subset`): the theorem computes a
class supported near the union from its local pieces near each `S i`. -/
theorem eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint [Fintype ι]
    (hS : ∀ i, IsClosed (S i)) (hd : Pairwise (Disjoint on S)) {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hSU : ∀ i, S i ⊆ U i) (hUS : ∀ i, U i ∩ (S i)ᶜ ⊆ (⋃ j, S j)ᶜ)
    {n : ℕ} (a : ∀ i, (TopPair.ofSubset (S i)ᶜ).singularCohomology R k M n)
    (c : (TopPair.ofSubset (⋃ i, S i)ᶜ).singularCohomology R k M n)
    (ha : ∀ i, TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopPair.interPairMapOfSubset (hUS i)) n c =
      TopPair.singularCohomologyMap (TopPair.excisionMap (U i) (S i)ᶜ) n (a i)) :
    c = ∑ i, singularCohomologyComplRestrict R k M (Set.subset_iUnion S i) n (a i) := by
  -- First `c` is some sum of restrictions of classes `a' i`.
  obtain ⟨a', ha'⟩ := exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint hS hd c
  -- Restricted to `(U i, U i ∖ S i)`, the sum only sees `a' i`, as `U i` misses the other `S j`;
  -- so `a' i` and `a i` have the same restriction there, and `a' i = a i` by excision.
  have key (i : ι) : a' i = a i := by
    have hUi (j : ι) (hji : j ≠ i) : U i ⊆ (S j)ᶜ := fun x hx hxj ↦
      hUS i ⟨hx, fun hxi ↦ Set.disjoint_left.1 (hd hji) hxj hxi⟩ (Set.mem_iUnion_of_mem j hxj)
    refine TopPair.injective_singularCohomologyMap_excisionMap_of_isClosed_subset (hU i) (hS i)
      (hSU i) n ?_
    rw [← ha i, ha', map_sum, Finset.sum_eq_single i (fun j _ hji ↦
        singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict_eq_zero _ _
          (hUi j hji) _) (by simp),
      singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict,
      TopPair.interPairMapOfSubset_eq_excisionMap]
  rw [ha']
  exact Finset.sum_congr rfl fun i _ ↦ by rw [key i]

section DisjointSum

variable {k : Type w} [CommRing k] (R M : ModuleCat.{w} k)
  {X : TopCat.{w}} {ι : Type*} [Fintype ι] (S : ι → Set X)

/-- Enlarge the support of each summand to the union and add the resulting classes. -/
@[expose] noncomputable def singularCohomologyDisjointSum (n : ℕ) :
    ((i : ι) → (TopPair.ofSubset (S i)ᶜ).singularCohomology R k M n) →ₗ[k]
      (TopPair.ofSubset (⋃ i, S i)ᶜ).singularCohomology R k M n where
  toFun a := ∑ i, (singularCohomologyComplRestrict R k M (Set.subset_iUnion S i) n).hom (a i)
  map_add' a b := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r a := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

@[simp]
lemma singularCohomologyDisjointSum_apply (n : ℕ)
    (a : (i : ι) → (TopPair.ofSubset (S i)ᶜ).singularCohomology R k M n) :
    singularCohomologyDisjointSum R M S n a =
      ∑ i, singularCohomologyComplRestrict R k M (Set.subset_iUnion S i) n (a i) := rfl

/-- The sum map is bijective for a finite family of pairwise disjoint closed supports. -/
theorem bijective_singularCohomologyDisjointSum (hS : ∀ i, IsClosed (S i))
    (hd : Pairwise (Disjoint on S)) (n : ℕ) :
    Function.Bijective (singularCohomologyDisjointSum R M S n) := by
  classical
  constructor
  · have hz (a : (i : ι) → (TopPair.ofSubset (S i)ᶜ).singularCohomology R k M n)
        (ha : singularCohomologyDisjointSum R M S n a = 0) : a = 0 := by
      funext i
      let U : Set X := (⋃ j : {j : ι // j ≠ i}, S j)ᶜ
      have hU : IsOpen U := (isClosed_iUnion_of_finite fun j : {j : ι // j ≠ i} ↦
        hS j).isOpen_compl
      have hSi : S i ⊆ U := by
        intro x hx hx'
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
        exact Set.disjoint_left.mp (hd j.property.symm) hx hj
      have hUS : U ∩ (S i)ᶜ ⊆ (⋃ j, S j)ᶜ := by
        rintro x ⟨hx, hxi⟩ hx'
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
        by_cases hji : j = i
        · exact hxi (hji ▸ hj)
        · exact hx (Set.mem_iUnion_of_mem (⟨j, hji⟩ : {j : ι // j ≠ i}) hj)
      have hUi (j : ι) (hji : j ≠ i) : U ⊆ (S j)ᶜ :=
        fun _ hx hxj ↦ hx (Set.mem_iUnion_of_mem (⟨j, hji⟩ : {j : ι // j ≠ i}) hxj)
      have hh := congrArg (fun c ↦
        TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
          (TopPair.interPairMapOfSubset hUS) n c) ha
      rw [singularCohomologyDisjointSum_apply, map_sum, map_zero] at hh
      rw [Finset.sum_eq_single i (fun j _ hji ↦
        singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict_eq_zero
          _ _ (hUi j hji) _) (by simp),
        singularCohomologyMap_interPairMapOfSubset_singularCohomologyComplRestrict,
        TopPair.interPairMapOfSubset_eq_excisionMap] at hh
      apply TopPair.injective_singularCohomologyMap_excisionMap_of_isClosed_subset
        hU (hS i) hSi n
      simpa using hh
    intro a b hab
    exact sub_eq_zero.mp (hz (a - b) (by rw [map_sub, hab, sub_self]))
  · intro c
    obtain ⟨a, ha⟩ := exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint
      hS hd c
    exact ⟨a, ha.symm⟩

/-- The canonical decomposition of cohomology supported on a finite disjoint union of closed
sets. The equivalence adds classes after enlarging their supports to the union, and its inverse
recovers the class on each individual set. -/
@[expose] noncomputable def singularCohomologyDisjointSumEquiv (hS : ∀ i, IsClosed (S i))
    (hd : Pairwise (Disjoint on S)) (n : ℕ) :
    ((i : ι) → (TopPair.ofSubset (S i)ᶜ).singularCohomology R k M n) ≃ₗ[k]
      (TopPair.ofSubset (⋃ i, S i)ᶜ).singularCohomology R k M n :=
  LinearEquiv.ofBijective (singularCohomologyDisjointSum R M S n)
    (bijective_singularCohomologyDisjointSum R M S hS hd n)

@[simp]
lemma singularCohomologyDisjointSumEquiv_apply (hS : ∀ i, IsClosed (S i))
    (hd : Pairwise (Disjoint on S)) (n : ℕ)
    (a : (i : ι) → (TopPair.ofSubset (S i)ᶜ).singularCohomology R k M n) :
    singularCohomologyDisjointSumEquiv R M S hS hd n a =
      ∑ i, singularCohomologyComplRestrict R k M (Set.subset_iUnion S i) n (a i) := rfl

section Single

variable [DecidableEq ι]

/-- Adding a class in a single summand is precisely enlargement of that support. -/
@[simp]
lemma singularCohomologyDisjointSumEquiv_single (hS : ∀ i, IsClosed (S i))
    (hd : Pairwise (Disjoint on S)) (n : ℕ) (i : ι)
    (a : (TopPair.ofSubset (S i)ᶜ).singularCohomology R k M n) :
    singularCohomologyDisjointSumEquiv R M S hS hd n (Pi.single i a) =
      singularCohomologyComplRestrict R k M (Set.subset_iUnion S i) n a := by
  classical
  rw [singularCohomologyDisjointSumEquiv_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, map_zero]
  · simp

@[simp]
lemma singularCohomologyDisjointSumEquiv_symm_restrict (hS : ∀ i, IsClosed (S i))
    (hd : Pairwise (Disjoint on S)) (n : ℕ) (i : ι)
    (a : (TopPair.ofSubset (S i)ᶜ).singularCohomology R k M n) :
    (singularCohomologyDisjointSumEquiv R M S hS hd n).symm
      (singularCohomologyComplRestrict R k M (Set.subset_iUnion S i) n a) = Pi.single i a := by
  apply (singularCohomologyDisjointSumEquiv R M S hS hd n).injective
  rw [LinearEquiv.apply_symm_apply, singularCohomologyDisjointSumEquiv_single]

end Single

/-- Enlargement of the individual supports commutes with addition and enlargement to the union. -/
lemma singularCohomologyDisjointSum_restrict {T : ι → Set X} (h : ∀ i, S i ⊆ T i)
    (n : ℕ) (a : (i : ι) → (TopPair.ofSubset (S i)ᶜ).singularCohomology R k M n) :
    singularCohomologyComplRestrict R k M (Set.iUnion_mono h) n
        (singularCohomologyDisjointSum R M S n a) =
      singularCohomologyDisjointSum R M T n
        (fun i ↦ singularCohomologyComplRestrict R k M (h i) n (a i)) := by
  simp only [singularCohomologyDisjointSum_apply, map_sum,
    singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict]

/-- The decomposition commutes with enlargement of each support, provided the enlarged supports
remain pairwise disjoint. -/
lemma singularCohomologyDisjointSumEquiv_symm_enlarge {T : ι → Set X}
    (h : ∀ i, S i ⊆ T i) (hS : ∀ i, IsClosed (S i)) (hdS : Pairwise (Disjoint on S))
    (hT : ∀ i, IsClosed (T i)) (hdT : Pairwise (Disjoint on T)) (n : ℕ)
    (c : (TopPair.ofSubset (⋃ i, S i)ᶜ).singularCohomology R k M n) :
    (singularCohomologyDisjointSumEquiv R M T hT hdT n).symm
        (singularCohomologyComplRestrict R k M (Set.iUnion_mono h) n c) =
      fun i ↦ singularCohomologyComplRestrict R k M (h i) n
        ((singularCohomologyDisjointSumEquiv R M S hS hdS n).symm c i) := by
  obtain ⟨a, rfl⟩ := (singularCohomologyDisjointSumEquiv R M S hS hdS n).surjective c
  rw [LinearEquiv.symm_apply_apply]
  change (singularCohomologyDisjointSumEquiv R M T hT hdT n).symm
      (singularCohomologyComplRestrict R k M (Set.iUnion_mono h) n
        (singularCohomologyDisjointSum R M S n a)) = _
  rw [singularCohomologyDisjointSum_restrict]
  change (singularCohomologyDisjointSumEquiv R M T hT hdT n).symm
      ((singularCohomologyDisjointSumEquiv R M T hT hdT n)
        (fun i ↦ singularCohomologyComplRestrict R k M (h i) n (a i))) = _
  rw [LinearEquiv.symm_apply_apply]

end DisjointSum

end TopCat
