/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Indexed
public import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Link
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph

/-!
# Connectivity of finite joins

Let `A₁, …, Aₙ` be nonempty finite sets, and let `J` be the realization of their join, the
indexed join `TauCeti.indexedJoin A`, whose faces contain at most one vertex over each index.
This file proves that `J` is `(n - 2)`-connected: it is path connected for `n ≥ 2`
(`TauCeti.pathConnectedSpace_realization_indexedJoin_of_two_le_card`), and its homotopy groups
`πₖ(J, x)` vanish for `k + 2 ≤ n` at every base point
(`TauCeti.subsingleton_homotopyGroup_realization_indexedJoin_of_card_add_two_le`). For two-point
sets `J` is the boundary of the `n`-dimensional cross-polytope, a sphere `Sⁿ⁻¹`, so the bound
cannot be improved.

The proof compares `J` with a contractible subcomplex containing its `(n - 2)`-skeleton. Choose a
base vertex `aᵢ ∈ Aᵢ` over each index and let `U` consist of the faces that, over some index `i`,
have no vertex other than `aᵢ`; it is the union of the closed stars of the base vertices. A face
with at most `n - 1` vertices misses some index, so `U` contains the `(n - 2)`-skeleton of `J`.

The complex `U` is collapsible, by induction on the number of indices. Over the indices
`{j} ∪ t`, the link of a vertex `b ≠ aⱼ` over `j` is the complex `U` of the indices in `t`, which
is collapsible by induction, so every such vertex can be collapsed away
(`PreAbstractSimplicialComplex.collapsesTo_deletion_vertex_of_collapsible_link`). What remains is
the closed star of `aⱼ`, a finite cone. Hence the polyhedron of `U` is contractible.

Every class in `πₖ(J, x)` for `k ≤ n - 2` comes from the `(n - 2)`-skeleton of the CW structure
of `J` (`TauCeti.surjective_homotopyGroupMap_skeletonLT`), and the inclusion of the skeleton
factors through the contractible polyhedron of `U`, so it is trivial.

For `n ≥ 2` the join is in fact homotopy equivalent to a wedge of `∏ᵢ (|Aᵢ| - 1)` spheres of
dimension `n - 1`: it is obtained from `U` by attaching one `(n - 1)`-cell for each face that
avoids every base vertex. That bouquet statement is not proved here.

## Main results

* `TauCeti.pathConnectedSpace_realization_indexedJoin_of_two_le_card`: the join of at least two
  nonempty finite sets is path connected.
* `TauCeti.subsingleton_homotopyGroup_realization_indexedJoin_of_card_add_two_le`: the join of
  `n` nonempty finite sets has trivial `πₖ` for `k + 2 ≤ n`.

## References

* F. Pham, *Formules de Picard–Lefschetz généralisées et ramification des intégrales*,
  Bull. Soc. Math. France **93** (1965), 333–367, Part I, §2.
* J. Milnor, *Construction of universal bundles. II*, Ann. of Math. **63** (1956), 430–436,
  §2 (connectivity of joins).
-/

public section

noncomputable section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex Topology.RelCWComplex

namespace TauCeti

universe u v

variable {ι : Type u} {A : ι → Type v}

attribute [local instance] Classical.decEq
attribute [-instance] Sigma.instDecidableEqSigma instDecidableEqSigma

/-! ### Faces avoiding the non-base vertices over some index -/

/-- The faces of the indexed join supported over the indices in `s`, all of whose vertices satisfy
`P`, and which have no vertex other than the base vertex `⟨i, a i⟩` over some index `i ∈ s`. -/
private def baseFaces (a : ∀ i, A i) (s : Finset ι) (P : (Σ i, A i) → Prop) :
    PreAbstractSimplicialComplex (Σ i, A i) where
  faces := {σ | σ ∈ indexedJoin A ∧ (∀ x ∈ σ, x.1 ∈ s ∧ P x) ∧
    ∃ i ∈ s, ∀ b : A i, (⟨i, b⟩ : Σ i, A i) ∈ σ → b = a i}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, hsP, i, hi, hgood⟩
    refine ⟨(mem_indexedJoin_iff.mp hσ).1, fun τ hτσ hτne => ⟨?_, fun x hx => hsP x (hτσ hx),
      i, hi, fun b hb => hgood b (hτσ hb)⟩⟩
    exact mem_indexedJoin_iff.mpr
      ⟨hτne, (mem_indexedJoin_iff.mp hσ).2.mono (Finset.coe_subset.mpr hτσ)⟩

variable {a : ∀ i, A i} {s : Finset ι} {P : (Σ i, A i) → Prop}

private theorem mem_baseFaces {σ : Finset (Σ i, A i)} :
    σ ∈ baseFaces a s P ↔ σ ∈ indexedJoin A ∧ (∀ x ∈ σ, x.1 ∈ s ∧ P x) ∧
      ∃ i ∈ s, ∀ b : A i, (⟨i, b⟩ : Σ i, A i) ∈ σ → b = a i :=
  Iff.rfl

/-- Over a single index, the only such face is the base vertex. -/
private theorem baseFaces_singleton (a : ∀ i, A i) (i : ι) :
    baseFaces a {i} (fun _ => True) = point ⟨i, a i⟩ := by
  refine SetLike.ext fun σ => ?_
  rw [mem_baseFaces, mem_point]
  constructor
  · rintro ⟨hσ, hs, j, hj, hgood⟩
    rw [Finset.mem_singleton] at hj
    subst hj
    -- Every vertex lies over `j` and is therefore the base vertex.
    have hall : ∀ x ∈ σ, x = ⟨j, a j⟩ := by
      rintro ⟨k, b⟩ hx
      obtain rfl : k = j := Finset.mem_singleton.mp (hs _ hx).1
      rw [hgood b hx]
    obtain ⟨x, hx⟩ := (mem_indexedJoin_iff.mp hσ).1
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hall x hx ▸ hx, hall⟩
  · rintro rfl
    refine ⟨mem_indexedJoin_iff.mpr ⟨Finset.singleton_nonempty _, by simp⟩, by simp, i,
      Finset.mem_singleton_self i, fun b hb => ?_⟩
    simpa using hb

/-- The vertex condition allowing, over the index `j`, only the base vertex and the vertices
of `W`. -/
private def AllowedOver (a : ∀ i, A i) (j : ι) (W : Set (Σ i, A i)) (x : Σ i, A i) : Prop :=
  x.1 = j → x = ⟨j, a j⟩ ∨ x ∈ W

/-- Allowing over `j` no vertex besides the base vertex: a vertex over `j` is the base vertex. -/
private theorem allowedOver_empty_iff {j : ι} {x : Σ i, A i} :
    AllowedOver a j ∅ x ↔ (x.1 = j → x = ⟨j, a j⟩) := by
  simp [AllowedOver]

/-- A vertex `⟨j, c⟩` allowed over `j` with no extra vertices has fibre component `a j`. -/
private theorem eq_of_allowedOver_empty {j : ι} {c : A j}
    (h : AllowedOver a j ∅ ⟨j, c⟩) : c = a j := by
  simpa using allowedOver_empty_iff.mp h rfl

/-- Over the indices `{j} ∪ t`, the link of a non-base vertex over `j` consists of the faces
over `t` that have no vertex other than the base vertex over some index of `t`. -/
private theorem link_baseFaces_cons {j : ι} {t : Finset ι} (hj : j ∉ t) {b : A j}
    (hb : b ≠ a j) {W : Set (Σ i, A i)} :
    link (baseFaces a (Finset.cons j t hj) (AllowedOver a j (insert ⟨j, b⟩ W))) {⟨j, b⟩} =
      baseFaces a t (fun _ => True) := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_link, Finset.disjoint_singleton_right, Finset.union_singleton, mem_baseFaces,
    mem_baseFaces, mem_baseFaces]
  constructor
  · rintro ⟨⟨hρ, -, -⟩, hvρ, hins, hsP, i, hi, hgood⟩
    -- No vertex of `ρ` lies over `j`, since `⟨j, b⟩ ∉ ρ` and `insert ⟨j, b⟩ ρ` is a face.
    have hfst : ∀ x ∈ ρ, x.1 ∈ t := by
      intro x hx
      rcases Finset.mem_cons.mp (hsP x (Finset.mem_insert_of_mem hx)).1 with hxj | hxt
      · exact absurd (eq_of_mem_indexedJoin hins (Finset.mem_insert_of_mem hx)
          (Finset.mem_insert_self _ _) hxj ▸ hx) hvρ
      · exact hxt
    rcases Finset.mem_cons.mp hi with rfl | hit
    · exact absurd (hgood b (Finset.mem_insert_self _ _)) hb
    · exact ⟨hρ, fun x hx => ⟨hfst x hx, trivial⟩, i, hit,
        fun c hc => hgood c (Finset.mem_insert_of_mem hc)⟩
  · rintro ⟨hρ, hs, i, hit, hgood⟩
    have hvρ : (⟨j, b⟩ : Σ i, A i) ∉ ρ := fun h => hj (hs _ h).1
    have hfst : ∀ x ∈ ρ, x.1 ≠ j := fun x hx hxj => hj (hxj ▸ (hs x hx).1)
    have hmem : ∀ x ∈ ρ, x.1 ∈ Finset.cons j t hj ∧ AllowedOver a j (insert ⟨j, b⟩ W) x :=
      fun x hx => ⟨Finset.mem_cons_of_mem (hs x hx).1, fun hxj => absurd hxj (hfst x hx)⟩
    refine ⟨⟨hρ, hmem, i, Finset.mem_cons_of_mem hit, hgood⟩, hvρ, ?_, ?_,
      i, Finset.mem_cons_of_mem hit, fun c hc => ?_⟩
    · refine mem_indexedJoin_iff.mpr ⟨Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.coe_insert, Set.injOn_insert (by exact_mod_cast hvρ)]
      refine ⟨(mem_indexedJoin_iff.mp hρ).2, ?_⟩
      rintro ⟨x, hx, hxj⟩
      exact hfst x hx hxj
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨Finset.mem_cons_self j t, fun _ => Or.inr (Set.mem_insert _ _)⟩
      · exact hmem x hx
    · rcases Finset.mem_insert.mp hc with hc | hc
      · have hij : i = j := congrArg Sigma.fst hc
        exact absurd (hij ▸ hit) hj
      · exact hgood c hc

/-- Deleting a non-base vertex `v ∉ W` over `j` removes it from the allowed vertices. -/
private theorem deletion_baseFaces_insert {j : ι} {b : A j} (hb : b ≠ a j)
    {W : Set (Σ i, A i)} (hW : (⟨j, b⟩ : Σ i, A i) ∉ W) :
    deletion (baseFaces a s (AllowedOver a j (insert ⟨j, b⟩ W))) {⟨j, b⟩} =
      baseFaces a s (AllowedOver a j W) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_deletion, mem_baseFaces, mem_baseFaces, Finset.singleton_subset_iff]
  constructor
  · rintro ⟨⟨hσ, hsP, hgood⟩, hvσ⟩
    refine ⟨hσ, fun x hx => ⟨(hsP x hx).1, fun hxj => ?_⟩, hgood⟩
    rcases (hsP x hx).2 hxj with h | h
    · exact Or.inl h
    · rcases Set.mem_insert_iff.mp h with rfl | h
      · exact absurd hx hvσ
      · exact Or.inr h
  · rintro ⟨hσ, hsP, hgood⟩
    refine ⟨⟨hσ, fun x hx => ⟨(hsP x hx).1, fun hxj => ?_⟩, hgood⟩, fun hvσ => ?_⟩
    · exact ((hsP x hx).2 hxj).imp_right (Set.mem_insert_of_mem _)
    · rcases (hsP _ hvσ).2 rfl with h | h
      · exact hb (by simpa using h)
      · exact hW h

/-- Allowing over `j` only the base vertex leaves a cone with apex that base vertex. -/
private theorem isCone_baseFaces_allowedOver_empty {j : ι} {t : Finset ι} (hj : j ∉ t) :
    IsCone (baseFaces a (Finset.cons j t hj) (AllowedOver a j ∅)) ⟨j, a j⟩ := by
  have hgoodj : ∀ {σ : Finset (Σ i, A i)}, (∀ x ∈ σ, AllowedOver a j ∅ x) →
      ∀ c : A j, (⟨j, c⟩ : Σ i, A i) ∈ σ → c = a j := fun hσ c hc =>
    eq_of_allowedOver_empty (hσ _ hc)
  refine ⟨⟨mem_indexedJoin_iff.mpr ⟨Finset.singleton_nonempty _, by simp⟩, ?_, j,
    Finset.mem_cons_self j t, fun c hc => by simpa using hc⟩, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact ⟨Finset.mem_cons_self j t, fun _ => Or.inl rfl⟩
  · rintro σ ⟨hσ, hsP, -⟩
    have hP : ∀ x ∈ insert ⟨j, a j⟩ σ, x.1 ∈ Finset.cons j t hj ∧ AllowedOver a j ∅ x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨Finset.mem_cons_self j t, fun _ => Or.inl rfl⟩
      · exact hsP x hx
    refine ⟨mem_indexedJoin_iff.mpr ⟨Finset.insert_nonempty _ _, ?_⟩, hP, j,
      Finset.mem_cons_self j t, hgoodj fun x hx => (hP x hx).2⟩
    -- A vertex of `σ` over `j` is the apex itself.
    intro x hx y hy hxy
    have hσ' : ∀ z ∈ (insert ⟨j, a j⟩ σ : Finset _), z.1 = j → z = ⟨j, a j⟩ :=
      fun z hz => allowedOver_empty_iff.mp (hP z hz).2
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
    · rfl
    · exact (hσ' y hy hxy.symm).symm
    · exact hσ' x hx hxy
    · exact (mem_indexedJoin_iff.mp hσ).2 hx' hy' hxy

/-- Allowing a vertex over `j` that is already allowed, or that lies over another index, does
not change the vertex condition over `j`. -/
private theorem allowedOver_insert_of_imp {j : ι} {v : Σ i, A i} {W : Set (Σ i, A i)}
    (hv : v.1 = j → v = ⟨j, a j⟩) : AllowedOver a j (insert v W) = AllowedOver a j W := by
  funext x
  refine propext ⟨fun h hx => ?_, fun h hx => (h hx).imp_right (Set.mem_insert_of_mem v)⟩
  rcases h hx with h | h
  · exact Or.inl h
  · rcases Set.mem_insert_iff.mp h with rfl | h
    · exact Or.inl (hv hx)
    · exact Or.inr h

/-- Over the indices `{j} ∪ t`, the non-base vertices over `j` in a finite set `W` can be
collapsed away one at a time, since each has collapsible link. -/
private theorem collapsesTo_baseFaces_allowedOver {j : ι} {t : Finset ι} (hj : j ∉ t)
    (ht : Collapsible (baseFaces a t fun _ => True)) (W : Finset (Σ i, A i)) :
    CollapsesTo (baseFaces a (Finset.cons j t hj) (AllowedOver a j W))
      (baseFaces a (Finset.cons j t hj) (AllowedOver a j ∅)) := by
  induction W using Finset.induction_on with
  | empty => rw [Finset.coe_empty]
  | @insert v W hvW ih =>
    rw [Finset.coe_insert]
    by_cases hv : v.1 = j → v = ⟨j, a j⟩
    · rw [allowedOver_insert_of_imp hv]
      exact ih
    -- Otherwise `v` is a non-base vertex over `j`, whose link is collapsible.
    obtain ⟨k, b⟩ := v
    obtain ⟨rfl, hb⟩ : k = j ∧ b ≠ a k := by
      refine ⟨not_imp.mp hv |>.1, fun hb => hv fun hk => ?_⟩
      subst hk hb
      rfl
    refine CollapsesTo.trans ?_ ih
    rw [← deletion_baseFaces_insert (s := Finset.cons k t hj) (W := ↑W) hb
      (by exact_mod_cast hvW)]
    apply collapsesTo_deletion_vertex_of_collapsible_link
    rwa [link_baseFaces_cons hj hb]

/-- **The faces avoiding the non-base vertices over some index form a collapsible complex.** -/
private theorem collapsible_baseFaces [Finite ι] [∀ i, Finite (A i)] (a : ∀ i, A i)
    {s : Finset ι} (hs : s.Nonempty) : Collapsible (baseFaces a s fun _ => True) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact baseFaces_singleton a i ▸ Collapsible.point _
  | cons j t hj _ ih =>
    have : Fintype (Σ i, A i) := Fintype.ofFinite _
    -- All vertices are allowed over `j`; collapse the non-base ones onto the cone at `⟨j, a j⟩`.
    have htop : (baseFaces a (Finset.cons j t hj) fun _ => True) =
        baseFaces a (Finset.cons j t hj)
          (AllowedOver a j ((Finset.univ : Finset (Σ i, A i)) : Set (Σ i, A i))) := by
      congr 1
      funext x
      simp [AllowedOver]
    rw [htop]
    exact Collapsible.of_collapsesTo (collapsesTo_baseFaces_allowedOver hj ih Finset.univ)
      ((isCone_baseFaces_allowedOver_empty hj).collapsible (Set.toFinite _))

/-! ### Connectivity -/

/-- A face with fewer vertices than there are indices misses some index, so it has no vertex
other than the base vertex over that index. -/
private theorem mem_baseFaces_univ_of_card_lt [Fintype ι] {σ : Finset (Σ i, A i)}
    (hσ : σ ∈ indexedJoin A) (hcard : σ.card < Fintype.card ι) :
    σ ∈ baseFaces a Finset.univ fun _ => True := by
  have hlt : (σ.image Sigma.fst).card < (Finset.univ : Finset ι).card :=
    Finset.card_image_le.trans_lt (by rwa [Finset.card_univ])
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨hσ, fun _ _ => ⟨Finset.mem_univ _, trivial⟩, i, Finset.mem_univ i,
    fun b hb => absurd (Finset.mem_image_of_mem Sigma.fst hb) hi⟩

/-- The homotopy groups `πₖ(J)` with `k + 2 ≤ n` of the join `J` of `n` nonempty finite sets
vanish at some base point. -/
private theorem exists_subsingleton_homotopyGroup [Finite ι] [Nonempty ι] [∀ i, Nonempty (A i)]
    [∀ i, Finite (A i)] {N : Type*} [Finite N] (hN : Nat.card N + 2 ≤ Nat.card ι) :
    ∃ x, Subsingleton (HomotopyGroup N (indexedJoin A).Realization x) := by
  have : Fintype ι := Fintype.ofFinite ι
  let J := indexedJoin A
  let a : ∀ i, A i := fun _ => Classical.arbitrary _
  let U := baseFaces a Finset.univ fun _ => True
  have hU : U ≤ J.toPreAbstractSimplicialComplex := fun σ hσ => hσ.1
  have := (collapsible_baseFaces a Finset.univ_nonempty).contractibleSpace hU
  let _ : LinearOrder (Σ i, A i) := IsWellOrder.linearOrder WellOrderingRel
  let _ := realizationCWComplex J
  -- A point with at most `n - 1` barycentric coordinates misses some index, so lies over `U`.
  let m := Nat.card ι - 2
  let S : Set J.Realization := skeletonLT (univ : Set J.Realization) (m + 1)
  have hS : S = {x | x.val.support.card ≤ m + 1} := by
    ext x
    simp only [S, skeletonLT_realizationCWComplex, mem_ofPred_eq]
    norm_cast
  have hSU : ∀ x ∈ S, x.val.support ∈ U := fun x hx => by
    rw [hS, mem_ofPred_eq] at hx
    exact mem_baseFaces_univ_of_card_lt (support_mem J x)
      (by rw [← Nat.card_eq_fintype_card]; omega)
  let v : Σ i, A i := ⟨Classical.arbitrary ι, Classical.arbitrary _⟩
  have hv : J.vertex v ∈ S := by
    rw [hS, mem_ofPred_eq, support_vertex, Finset.card_singleton]
    omega
  -- The inclusion of the `(n - 2)`-skeleton is onto on `πₖ` and factors through `U`.
  have hsurj := surjective_homotopyGroupMap_skeletonLT (C := (univ : Set J.Realization))
    (N := N) (n := m) (by omega) rfl (subset_univ S) ⟨_, hv⟩
  let h : C(S, {x : J.Realization // x.val.support ∈ U}) :=
    ⟨fun x => ⟨x.val, hSU x.val x.property⟩, continuous_subtypeVal.subtype_mk _⟩
  let g : C({x : J.Realization // x.val.support ∈ U}, (univ : Set J.Realization)) :=
    ⟨fun x => ⟨x.val, mem_univ _⟩, continuous_subtypeVal.subtype_mk _⟩
  let y := ContinuousMap.inclusion (subset_univ S) ⟨_, hv⟩
  have hcomp := HomotopyGroup.map_comp_map_of_comp_eq (N := N) (g := g) (f := h)
    (h := ContinuousMap.inclusion (subset_univ S)) (x := ⟨_, hv⟩) (z := y) rfl rfl rfl rfl
  have : Subsingleton (HomotopyGroup N (univ : Set J.Realization) y) := by
    refine ⟨fun c₁ c₂ => ?_⟩
    obtain ⟨b₁, rfl⟩ := hsurj c₁
    obtain ⟨b₂, rfl⟩ := hsurj c₂
    rw [← congrFun hcomp b₁, ← congrFun hcomp b₂, Function.comp_apply, Function.comp_apply,
      Subsingleton.elim (HomotopyGroup.map h rfl b₁)]
  exact ⟨_, (HomotopyGroup.homeomorphEquiv (N := N) (Homeomorph.Set.univ J.Realization)
    y).subsingleton_congr.mp this⟩

/-- **The join of at least two nonempty finite sets is path connected.** -/
theorem pathConnectedSpace_realization_indexedJoin_of_two_le_card [∀ i, Nonempty (A i)]
    [∀ i, Finite (A i)] (hι : 2 ≤ Nat.card ι) :
    PathConnectedSpace (indexedJoin A).Realization := by
  have : Finite ι := Nat.finite_of_card_ne_zero (by omega)
  have : Nonempty ι := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨x, hx⟩ := exists_subsingleton_homotopyGroup (A := A) (N := Fin 0) (by simpa using hι)
  exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) x).mpr hx

/-- **The join of `n` nonempty finite sets is `(n - 2)`-connected.** For a family of `n`
nonempty finite sets, the homotopy group `πₖ(J, x)` of the realization `J` of their join is
trivial at every base point `x`, where `k = Nat.card N` satisfies `k + 2 ≤ n`. For an infinite
index set `N`, the cardinality `Nat.card N` is `0` and the homotopy set is trivial anyway. -/
theorem subsingleton_homotopyGroup_realization_indexedJoin_of_card_add_two_le
    [∀ i, Nonempty (A i)] [∀ i, Finite (A i)] {N : Type*} (hN : Nat.card N + 2 ≤ Nat.card ι)
    (x : (indexedJoin A).Realization) :
    Subsingleton (HomotopyGroup N (indexedJoin A).Realization x) := by
  by_cases hfin : Finite N
  swap
  · -- for an infinite index set every homotopy set is trivial
    have := not_finite_iff_infinite.1 hfin
    infer_instance
  have : Finite ι := Nat.finite_of_card_ne_zero (by omega)
  have : Nonempty ι := (Nat.card_pos_iff.mp (by omega)).1
  have := pathConnectedSpace_realization_indexedJoin_of_two_le_card (A := A) (by omega)
  obtain ⟨y, hy⟩ := exists_subsingleton_homotopyGroup (A := A) hN
  exact subsingleton_homotopyGroup_of_pathConnectedSpace hy

end TauCeti
