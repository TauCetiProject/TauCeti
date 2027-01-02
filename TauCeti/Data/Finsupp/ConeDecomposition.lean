/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Order.WellQuasiOrder

/-!
# Cone decompositions of lower sets of exponents

The *cone* with vertex `h : σ →₀ ℕ` and free coordinates `u` is the translate
`(h + ·) '' {d | ↑d.support ⊆ u}` of a coordinate subspace: the exponents of the monomials
`x^h * m` with `m` a monomial in the variables of `u`. For finite `u` it has
`u.ncard.multichoose (n - deg h)` members of degree `n ≥ deg h`, and none of smaller degree.

In finitely many variables a lower set `L` of exponents, for example the standard monomials of an
ideal for a monomial order, is a disjoint union of finitely many cones. The cones can be chosen
*standard*: for each of them, of vertex `h`, and every degree `n ≤ deg h` there is a cone of the
family with vertex of degree `n` and at least as many free coordinates. Moreover, every nonzero
minimal exponent of the complement of `L` has degree at most one more than the vertex of some cone
of the family. In Dubé's method these are the properties from which the degree of a reduced
Gröbner basis is bounded.

The family is produced by Dubé's splitting algorithm. A cone that lies in `L` is kept, and a cone
with vertex outside `L` is disjoint from `L` and is discarded. Otherwise let `s ⊆ u` be of largest
size such that the cone with vertex `h` and free coordinates `s` lies in `L`, choose `i ∈ u \ s`,
and split the cone into the one with vertex `h` and free coordinates `u \ {i}` and the one with
vertex `h + eᵢ` and free coordinates `u`. In the first part there are fewer free coordinates; in
the second, the lower set `{c | h + c ∈ L}` gets strictly smaller, by the choice of `s`. Lower sets
of exponents are well-founded under inclusion (`LowerSet.instWellFoundedLT`), so the recursion ends.

## Main results

* `Finsupp.mem_image_add_support_subset_iff`: membership in a cone, coordinate by coordinate.
* `Finsupp.ncard_image_add_support_subset_inter_degree_eq`: the `ncard` of a degree slice of a cone.
* `Set.PairwiseDisjoint.ncard_biUnion_image_add_support_subset_inter_degree_eq`: the same for a
  finite disjoint union of cones.
* `IsLowerSet.exists_pairwiseDisjoint_biUnion_image_add_support_subset`: the standard cone
  decomposition of a lower set.

## References

* T. W. Dubé, *The structure of polynomial ideals and Gröbner bases*, SIAM J. Comput. 19 (1990),
  750–773, §4.
* Y. Liang, *Degree bounds for Gröbner bases of modules*, arXiv:1905.07517, Algorithm 1 and
  Lemmas 18 and 19.
* Adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
  `POLY/Groebner/ConeSplit.lean`, which keeps only the degrees and dimensions of the cones.
-/

public section

open Finset

namespace Finsupp

variable {σ : Type*}

/-- An exponent `a` lies in the cone with vertex `h` and free coordinates `u` exactly when `h ≤ a`
and `a` agrees with `h` outside `u`. -/
theorem mem_image_add_support_subset_iff {M : Type*} [AddZeroClass M] [LE M]
    [CanonicallyOrderedAdd M] {h a : σ →₀ M} {u : Set σ} :
    a ∈ (h + ·) '' {d : σ →₀ M | ↑d.support ⊆ u} ↔ h ≤ a ∧ ∀ i ∉ u, a i = h i := by
  classical
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨fun _ ↦ le_self_add, fun i hi ↦ by
      rw [add_apply, support_subset_iff.mp hd i hi, add_zero]⟩
  · rintro ⟨hle, hu⟩
    have hex (i : σ) : ∃ d, h i + d = a i ∧ (a i = h i → d = 0) := by
      by_cases hi : a i = h i
      · exact ⟨0, (add_zero _).trans hi.symm, fun _ ↦ rfl⟩
      obtain ⟨d, hd⟩ := exists_add_of_le (hle i)
      exact ⟨d, hd.symm, fun e ↦ absurd e hi⟩
    choose d hd hz using hex
    refine ⟨onFinset (a.support ∪ h.support) d ?_, support_subset_iff.mpr
      (fun i hi ↦ hz i (hu i hi)), ext fun i ↦ hd i⟩
    intro i hi
    by_contra hout
    simp only [mem_union, mem_support_iff, not_or, not_not] at hout
    exact hi (hz i (hout.1.trans hout.2.symm))

/-- The cone with vertex `h` and free coordinates `u` has `u.ncard.multichoose (n - h.degree)`
members of each degree `n ≥ h.degree`, and none of smaller degree. For `u = ∅` the only member is
`h`; for infinite `u` the two sides are zero by convention when `n > h.degree`. -/
theorem ncard_image_add_support_subset_inter_degree_eq (h : σ →₀ ℕ) (u : Set σ) (n : ℕ) :
    ((h + ·) '' {d : σ →₀ ℕ | ↑d.support ⊆ u} ∩ {a | a.degree = n}).ncard =
      if h.degree ≤ n then u.ncard.multichoose (n - h.degree) else 0 := by
  rw [← Set.image_inter_preimage, Set.ncard_image_of_injective _ (add_right_injective h)]
  split_ifs with hn
  · rw [← ncard_setOf_support_subset_degree_eq]
    refine congrArg Set.ncard (Set.ext fun d ↦ ?_)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, map_add,
      eq_tsub_iff_add_eq_of_le hn, add_comm h.degree]
  · have h0 : {d : σ →₀ ℕ | ↑d.support ⊆ u} ∩ (h + ·) ⁻¹' {a | a.degree = n} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun d hd ↦ ?_
      have hd2 : (h + d).degree = n := hd.2
      rw [map_add] at hd2
      omega
    rw [h0, Set.ncard_empty]

/-- The number of exponents of degree `n` in a finite disjoint union of cones, each with finitely
many free coordinates, is the sum of the numbers for the cones. -/
theorem _root_.Set.PairwiseDisjoint.ncard_biUnion_image_add_support_subset_inter_degree_eq
    {Q : Finset ((σ →₀ ℕ) × Finset σ)}
    (hQ : (Q : Set ((σ →₀ ℕ) × Finset σ)).PairwiseDisjoint
      (fun C ↦ (C.1 + ·) '' {d : σ →₀ ℕ | ↑d.support ⊆ (C.2 : Set σ)})) (n : ℕ) :
    ((⋃ C ∈ Q, (C.1 + ·) '' {d : σ →₀ ℕ | ↑d.support ⊆ (C.2 : Set σ)}) ∩
        {a | a.degree = n}).ncard =
      ∑ C ∈ Q, if C.1.degree ≤ n then (#C.2).multichoose (n - C.1.degree) else 0 := by
  have hfin (C : (σ →₀ ℕ) × Finset σ) :
      ((C.1 + ·) '' {d : σ →₀ ℕ | ↑d.support ⊆ (C.2 : Set σ)} ∩ {a | a.degree = n}).Finite := by
    classical
    refine ((C.1.support ∪ C.2).finsuppAntidiag n).finite_toSet.subset ?_
    rintro _ ⟨⟨d, hd, rfl⟩, hn⟩
    rw [Finset.mem_coe, Finset.mem_finsuppAntidiag_iff_degree]
    exact ⟨hn, support_add.trans (union_subset_union_right (Finset.coe_subset.1 hd))⟩
  have h := Q.finite_toSet.ncard_biUnion (fun C _ ↦ hfin C)
    (hQ.mono fun C ↦ Set.inter_subset_left)
  simp only [Finset.mem_coe] at h
  rw [Set.iUnion₂_inter, h, finsum_mem_finset_eq_sum]
  exact Finset.sum_congr rfl fun C _ ↦ by
    rw [ncard_image_add_support_subset_inter_degree_eq, Set.ncard_coe_finset]

end Finsupp

open Finsupp

namespace IsLowerSet

variable {σ : Type*} {L : Set (σ →₀ ℕ)}

/-- The cone with vertex `h` and free coordinates `u`. -/
private noncomputable def cone (h : σ →₀ ℕ) (u : Finset σ) : Set (σ →₀ ℕ) :=
  (h + ·) '' {d : σ →₀ ℕ | ↑d.support ⊆ (u : Set σ)}

private theorem mem_cone {h a : σ →₀ ℕ} {u : Finset σ} :
    a ∈ cone h u ↔ h ≤ a ∧ ∀ i ∉ u, a i = h i :=
  mem_image_add_support_subset_iff

private theorem self_mem_cone (h : σ →₀ ℕ) (u : Finset σ) : h ∈ cone h u :=
  mem_cone.2 ⟨le_rfl, fun _ _ ↦ rfl⟩

/-- A cone is split along a free coordinate `i` into its exponents with least `i`-th entry and
the rest. -/
private theorem mem_cone_iff_or [DecidableEq σ] {h a : σ →₀ ℕ} {u : Finset σ} {i : σ}
    (hi : i ∈ u) : a ∈ cone h u ↔ a ∈ cone h (u.erase i) ∨ a ∈ cone (h + single i 1) u := by
  simp only [mem_cone, mem_erase, not_and_or, not_not]
  refine ⟨fun ⟨hle, hu⟩ ↦ ?_, ?_⟩
  · rcases (hle i).eq_or_lt with hai | hai
    · exact Or.inl ⟨hle, fun j hj ↦ hj.elim (fun h' ↦ h' ▸ hai.symm) (hu j)⟩
    · refine Or.inr ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · rcases eq_or_ne j i with rfl | hji
        · simpa using hai
        · simpa [hji] using hle j
      · simp [hu j hj, ne_of_mem_of_not_mem hi hj]
  · rintro (⟨hle, hu⟩ | ⟨hle, hu⟩)
    · exact ⟨hle, fun j hj ↦ hu j (Or.inr hj)⟩
    · exact ⟨le_self_add.trans hle, fun j hj ↦ by simp [hu j hj, ne_of_mem_of_not_mem hi hj]⟩

private theorem disjoint_cone_erase [DecidableEq σ] (h : σ →₀ ℕ) (u : Finset σ) (i : σ) :
    Disjoint (cone h (u.erase i)) (cone (h + single i 1) u) := by
  refine Set.disjoint_left.2 fun a ha hb ↦ ?_
  have h1 := (mem_cone.1 ha).2 i (notMem_erase i u)
  have h2 := (mem_cone.1 hb).1 i
  rw [add_apply, single_eq_same] at h2
  omega

/-- If adding `1` at `i` to an exponent above `h` never leaves the set `L`, then `i` can be added
to the free coordinates of a cone with vertex `h` contained in `L`. -/
private theorem cone_insert_subset [DecidableEq σ] {h : σ →₀ ℕ} {s : Finset σ} {i : σ}
    (hs : cone h s ⊆ L) (hi : ∀ c, h + c ∈ L → h + single i 1 + c ∈ L) :
    cone h (insert i s) ⊆ L := by
  have key (n : ℕ) (c : σ →₀ ℕ) (hc : h + c ∈ L) : h + (single i n + c) ∈ L := by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      have := hi _ ih
      rwa [add_assoc, ← add_assoc (single i 1), ← single_add, add_comm 1 n] at this
  rintro _ ⟨d, hd, rfl⟩
  dsimp only
  rw [← single_add_erase i d]
  refine key _ _ (hs ⟨d.erase i, ?_, rfl⟩)
  rw [Set.mem_ofPred_eq, support_erase, Finset.coe_subset, ← subset_insert_iff]
  exact Finset.coe_subset.1 hd

/-- Properties guaranteed by Dubé's splitting algorithm for a lower set `L` and the cone with
vertex `h` and free coordinates `u`. When `h ∈ L`, the induction invariant `large` ensures that
for each `v ⊆ u` with `cone h v ⊆ L`, the family `Q` contains a cone with vertex of degree
`h.degree` and at least `#v` free coordinates. -/
private structure IsSplit (L : Set (σ →₀ ℕ)) (h : σ →₀ ℕ) (u : Finset σ)
    (Q : Finset ((σ →₀ ℕ) × Finset σ)) : Prop where
  biUnion_eq : ⋃ C ∈ Q, cone C.1 C.2 = cone h u ∩ L
  pairwiseDisjoint : (Q : Set ((σ →₀ ℕ) × Finset σ)).PairwiseDisjoint fun C ↦ cone C.1 C.2
  standard : ∀ C ∈ Q, ∀ n, h.degree ≤ n → n ≤ C.1.degree → ∃ D ∈ Q, D.1.degree = n ∧ #C.2 ≤ #D.2
  large : ∀ v ⊆ u, cone h v ⊆ L → ∃ C ∈ Q, C.1.degree = h.degree ∧ #v ≤ #C.2
  minimal : ∀ f, Minimal (· ∉ L) f → f ∈ cone h u → f ≠ h → ∃ C ∈ Q, f.degree ≤ C.1.degree + 1

/-- The cones of a split family lie in the given cone and in `L`. -/
private theorem IsSplit.cone_subset {h : σ →₀ ℕ} {u : Finset σ}
    {Q : Finset ((σ →₀ ℕ) × Finset σ)} (hQ : IsSplit L h u Q) {C : (σ →₀ ℕ) × Finset σ}
    (hC : C ∈ Q) : cone C.1 C.2 ⊆ cone h u ∩ L :=
  hQ.biUnion_eq ▸ Set.subset_biUnion_of_mem (s := (Q : Set ((σ →₀ ℕ) × Finset σ)))
    (u := fun C ↦ cone C.1 C.2) hC

/-- The free coordinates `C.2` of a member of a split family are among the given ones, and the cone
with the given vertex and free coordinates `C.2` lies in `L`. -/
private theorem IsSplit.subset {h : σ →₀ ℕ} {u : Finset σ} {Q : Finset ((σ →₀ ℕ) × Finset σ)}
    (hL : IsLowerSet L) (hQ : IsSplit L h u Q) {C : (σ →₀ ℕ) × Finset σ} (hC : C ∈ Q) :
    C.2 ⊆ u ∧ cone h C.2 ⊆ L := by
  have hsub := hQ.cone_subset hC
  have hC₁ := mem_cone.1 (hsub (self_mem_cone _ _)).1
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · by_contra hiu
    have h1 : C.1 + single i 1 ∈ cone C.1 C.2 :=
      ⟨single i 1, support_single_subset.trans (by simpa using hi), rfl⟩
    have h2 := (mem_cone.1 (hsub h1).1).2 i hiu
    have h3 := hC₁.2 i hiu
    simp [h3] at h2
  · rintro _ ⟨d, hd, rfl⟩
    exact hL (add_le_add_left hC₁.1 d) (hsub ⟨d, hd, rfl⟩).2

/-- A cone with vertex outside `L` is discarded. -/
private theorem isSplit_empty (hL : IsLowerSet L) {h : σ →₀ ℕ} {u : Finset σ} (hh : h ∉ L) :
    IsSplit L h u ∅ where
  biUnion_eq := by
    refine Eq.symm ?_
    simp only [notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact Set.eq_empty_of_forall_notMem fun a ha ↦ hh (hL (mem_cone.1 ha.1).1 ha.2)
  pairwiseDisjoint := by simp
  standard := by simp
  large v _ hvL := absurd (hvL (self_mem_cone h v)) hh
  minimal f hf hfc hfh := absurd (hf.eq_of_le hh (mem_cone.1 hfc).1).symm hfh

/-- A cone contained in `L` is kept. -/
private theorem isSplit_singleton {h : σ →₀ ℕ} {u : Finset σ} (hu : cone h u ⊆ L) :
    IsSplit L h u {(h, u)} where
  biUnion_eq := by simpa using hu
  pairwiseDisjoint := by simp
  standard := by simpa using fun n h1 h2 ↦ le_antisymm h1 h2
  large v hv _ := ⟨_, mem_singleton_self _, rfl, card_le_card hv⟩
  minimal f hf hfc _ := absurd (hu hfc) hf.prop

/-- The recursive step of the splitting algorithm. -/
private theorem IsSplit.union [DecidableEq σ] (hL : IsLowerSet L) {h : σ →₀ ℕ} {u s : Finset σ}
    {i : σ} {Q₁ Q₂ : Finset ((σ →₀ ℕ) × Finset σ)} (hi : i ∈ u) (hs : s ⊆ u.erase i)
    (hsL : cone h s ⊆ L) (hmax : ∀ v ⊆ u, cone h v ⊆ L → #v ≤ #s)
    (h₁ : IsSplit L h (u.erase i) Q₁) (h₂ : IsSplit L (h + single i 1) u Q₂) :
    IsSplit L h u (Q₁ ∪ Q₂) := by
  obtain ⟨C₀, hC₀, hC₀d, hC₀s⟩ := h₁.large s hs hsL
  have hdeg : (h + single i 1).degree = h.degree + 1 := by rw [map_add, degree_single]
  have hcard₂ : ∀ C ∈ Q₂, #C.2 ≤ #s := fun C hC ↦ by
    obtain ⟨hCu, hCL⟩ := h₂.subset hL hC
    refine hmax _ hCu ?_
    rintro _ ⟨d, hd, rfl⟩
    exact hL (add_le_add_left le_self_add d) (hCL ⟨d, hd, rfl⟩)
  refine ⟨?_, ?_, fun C hC n hn hnC ↦ ?_, fun v hv hvL ↦ ?_, fun f hf hfc hfh ↦ ?_⟩
  · rw [Finset.set_biUnion_union, h₁.biUnion_eq, h₂.biUnion_eq, ← Set.union_inter_distrib_right]
    congr 1
    exact Set.ext fun a ↦ (mem_cone_iff_or hi).symm
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    refine ⟨h₁.pairwiseDisjoint, h₂.pairwiseDisjoint, fun C hC D hD _ ↦ ?_⟩
    exact (disjoint_cone_erase h u i).mono (h₁.cone_subset hC |>.trans Set.inter_subset_left)
      (h₂.cone_subset hD |>.trans Set.inter_subset_left)
  · rcases mem_union.1 hC with hC | hC
    · obtain ⟨D, hD, h'⟩ := h₁.standard C hC n hn hnC
      exact ⟨D, mem_union_left _ hD, h'⟩
    · rcases hn.eq_or_lt with rfl | hlt
      · exact ⟨C₀, mem_union_left _ hC₀, hC₀d, (hcard₂ C hC).trans hC₀s⟩
      · obtain ⟨D, hD, h'⟩ := h₂.standard C hC n (by omega) hnC
        exact ⟨D, mem_union_right _ hD, h'⟩
  · exact ⟨C₀, mem_union_left _ hC₀, hC₀d, (hmax v hv hvL).trans hC₀s⟩
  · rcases (mem_cone_iff_or hi).1 hfc with hfc | hfc
    · obtain ⟨C, hC, h'⟩ := h₁.minimal f hf hfc hfh
      exact ⟨C, mem_union_left _ hC, h'⟩
    · rcases eq_or_ne f (h + single i 1) with rfl | hfe
      · exact ⟨C₀, mem_union_left _ hC₀, by rw [hdeg, hC₀d]⟩
      · obtain ⟨C, hC, h'⟩ := h₂.minimal f hf hfc hfe
        exact ⟨C, mem_union_right _ hC, h'⟩

/-- The exponents `c` with `h + c ∈ L`; it measures the recursion. -/
private def colon (hL : IsLowerSet L) (h : σ →₀ ℕ) : LowerSet (σ →₀ ℕ) where
  carrier := {c | h + c ∈ L}
  lower' _ _ hab ha := hL (add_le_add_right hab h) ha

/-- The splitting algorithm ends, by induction on the lower set `{c | h + c ∈ L}` and the set of
free coordinates. -/
private theorem exists_isSplit [Finite σ] (hL : IsLowerSet L) (p : (σ →₀ ℕ) × Finset σ) :
    ∃ Q, IsSplit L p.1 p.2 Q := by
  classical
  have wf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·))
      fun p : (σ →₀ ℕ) × Finset σ ↦ (hL.colon p.1, p.2)) :=
    InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
  induction p using wf.induction with | _ p ih
  obtain ⟨h, u⟩ := p
  by_cases hh : h ∈ L; swap
  · exact ⟨∅, isSplit_empty hL hh⟩
  by_cases hu : cone h u ⊆ L
  · exact ⟨_, isSplit_singleton hu⟩
  -- a set `s ⊆ u` of largest size such that the cone with vertex `h` lies in `L`
  obtain ⟨s, hsmem, hsmax⟩ := (u.powerset.filter (cone h · ⊆ L)).exists_max_image card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset u, fun a ha ↦ by
      obtain ⟨d, hd, rfl⟩ := ha
      simpa [show d = 0 by simpa using hd] using hh⟩⟩
  obtain ⟨hsu, hsL⟩ := mem_filter.1 hsmem
  rw [mem_powerset] at hsu
  have hmax (v : Finset σ) (hv : v ⊆ u) (hvL : cone h v ⊆ L) : #v ≤ #s :=
    hsmax v (mem_filter.2 ⟨mem_powerset.2 hv, hvL⟩)
  obtain ⟨i, hiu, his⟩ := exists_of_ssubset (hsu.ssubset_of_ne fun h' ↦ hu (h' ▸ hsL))
  have hlt : hL.colon (h + single i 1) < hL.colon h := by
    refine lt_of_le_not_ge (fun c hc ↦ hL (add_le_add_left le_self_add c) hc) fun hle ↦ ?_
    have := hmax _ (insert_subset hiu hsu) (cone_insert_subset hsL fun c hc ↦ hle hc)
    rw [card_insert_of_notMem his] at this
    omega
  obtain ⟨Q₁, h₁⟩ := ih (h, u.erase i) (Prod.Lex.right _ (erase_ssubset hiu))
  obtain ⟨Q₂, h₂⟩ := ih (h + single i 1, u) (Prod.Lex.left _ _ hlt)
  exact ⟨_, h₁.union hL hiu (subset_erase.2 ⟨hsu, his⟩) hsL hmax h₂⟩

/-- **Standard cone decomposition of a lower set of exponents** (Dubé). In finitely many variables,
let `L` be a lower set of exponents. There is a finite family `Q` of pairs `(h, u)`, a vertex and a
set of free coordinates, such that
* `L` is the disjoint union of the cones `(h + ·) '' {d | ↑d.support ⊆ u}`;
* for every member `(h, u)` and every degree `n ≤ h.degree` there is a member with vertex of degree
  `n` and at least `#u` free coordinates;
* every nonzero minimal exponent of the complement of `L` has degree at most `h.degree + 1` for some
  member `(h, u)`.

For `L = ∅` the family is empty, and the minimal exponent of the complement is `0`. -/
theorem exists_pairwiseDisjoint_biUnion_image_add_support_subset [Finite σ] (hL : IsLowerSet L) :
    ∃ Q : Finset ((σ →₀ ℕ) × Finset σ),
      L = ⋃ C ∈ Q, (C.1 + ·) '' {d : σ →₀ ℕ | ↑d.support ⊆ (C.2 : Set σ)} ∧
      (Q : Set ((σ →₀ ℕ) × Finset σ)).PairwiseDisjoint
        (fun C ↦ (C.1 + ·) '' {d : σ →₀ ℕ | ↑d.support ⊆ (C.2 : Set σ)}) ∧
      (∀ C ∈ Q, ∀ n ≤ C.1.degree, ∃ D ∈ Q, D.1.degree = n ∧ #C.2 ≤ #D.2) ∧
      ∀ f, Minimal (· ∉ L) f → f ≠ 0 → ∃ C ∈ Q, f.degree ≤ C.1.degree + 1 := by
  cases nonempty_fintype σ
  obtain ⟨Q, hQ⟩ := hL.exists_isSplit (0, univ)
  have huniv (a : σ →₀ ℕ) : a ∈ cone 0 univ :=
    mem_cone.2 ⟨zero_le, fun i hi ↦ absurd (mem_univ i) hi⟩
  refine ⟨Q, ?_, hQ.pairwiseDisjoint, fun C hC n hn ↦ hQ.standard C hC n (by simp) hn,
    fun f hf ↦ hQ.minimal f hf (huniv f)⟩
  exact (Set.inter_eq_right.2 fun a _ ↦ huniv a).symm.trans hQ.biUnion_eq.symm

end IsLowerSet
