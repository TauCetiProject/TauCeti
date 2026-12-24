/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.OrderDual
public import TauCeti.Topology.Order.NeighborhoodBasis
import Mathlib.Order.Interval.Set.Infinite

/-!
# Definable subsets of the line

Let `S` be an o-minimal structure on a linearly ordered type `R`. A definable subset `A` of `R`,
that is, a set for which `{x : Fin 1 → R | x 0 ∈ A}` is definable, is a finite union of points and
open intervals. This file collects the consequences used to study definable functions of one
variable. Although `R` need not be complete, nonempty bounded definable sets have suprema and
infima; near a point, and on a given side of it, a definable set contains everything or nothing; and
a definable property can be propagated along an interval as in real induction.

## Main results

* `TauCeti.OMinimalStructure.Definable.exists_finset_forall_subset_or_disjoint`: outside a finite
  set, an order-connected set lies in `A` or is disjoint from `A`.
* `TauCeti.OMinimalStructure.Definable.exists_isGLB`,
  `TauCeti.OMinimalStructure.Definable.exists_isLUB`: nonempty bounded definable sets have infima
  and suprema.
* `TauCeti.OMinimalStructure.Definable.inter_Ioi_subset`: definable induction on an interval.
* `TauCeti.OMinimalStructure.Definable.subset_or_subset_of_ordConnected`: if the order is dense, its
  order-connected subsets are definably connected in the order topology.
* `TauCeti.OMinimalStructure.Definable.eventually_nhdsWithin_or`,
  `TauCeti.OMinimalStructure.Definable.eventually_nhdsGT_or`,
  `TauCeti.OMinimalStructure.Definable.eventually_nhdsLT_or`: a definable set contains all or none
  of the points near `x` on a given side.
* `TauCeti.OMinimalStructure.Definable.finite_diff_interior`: all but finitely many points of a
  definable set are interior points.
* `TauCeti.OMinimalStructure.Definable.finite_frontier`: the frontier of a definable set is finite.
* `TauCeti.OMinimalStructure.Definable.setOf_mem_frontier_fiber`: the fibrewise frontier of a
  definable set is definable.
* `TauCeti.OMinimalStructure.Definable.setOf_infinite`: the points over which the vertical fibre of
  a definable set is infinite form a definable set.
* `TauCeti.OMinimalStructure.Definable.setOf_eventually_nhdsGT`,
  `TauCeti.OMinimalStructure.Definable.setOf_eventually_nhdsLT`: conditions of the form
  "`P x y` for all `y` near `x i` on a given side" are definable in `x`.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 1, §3.
-/

public section

open Filter OrderDual Set
open scoped Topology

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] {S : OMinimalStructure R} {A B I : Set R}

/-- For a definable subset `A` of the line there is a finite set `F` such that every order-connected
set avoiding `F` lies in `A` or is disjoint from `A`. -/
theorem Definable.exists_finset_forall_subset_or_disjoint (hA : S.Definable 1 {x | x 0 ∈ A}) :
    ∃ F : Finset R, ∀ I : Set R, I.OrdConnected → Disjoint I F → I ⊆ A ∨ Disjoint I A := by
  obtain ⟨F, J, hFJ⟩ := S.definable_one_iff.1 hA
  have hmem (t : R) : t ∈ A ↔
      t ∈ F ∨ ∃ p ∈ J, p.1 < (t : WithBot R) ∧ (t : WithTop R) < p.2 :=
    Set.ext_iff.1 hFJ fun _ => t
  -- The exceptional points are the isolated points and the finite endpoints of the intervals.
  have hE : ((F : Set R) ∪ ⋃ p ∈ J, ({t : R | (t : WithBot R) = p.1} ∪
      {t : R | (t : WithTop R) = p.2})).Finite := by
    refine F.finite_toSet.union (J.finite_toSet.biUnion fun p _ => ?_)
    refine Set.Finite.union ?_ ?_ <;> refine Set.Subsingleton.finite fun x hx y hy => ?_
    · exact WithBot.coe_injective (hx.trans hy.symm)
    · exact WithTop.coe_injective (hx.trans hy.symm)
  refine ⟨hE.toFinset, fun I hI hIE => or_iff_not_imp_right.2 fun hIA y hy => ?_⟩
  rw [Finite.coe_toFinset, disjoint_left] at hIE
  obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.1 hIA
  obtain hxF | ⟨p, hp, hpx, hxp⟩ := (hmem x).1 hxA
  · exact absurd (Or.inl hxF) (hIE hx)
  have hend (t : R) (ht : t ∈ I) : (t : WithBot R) ≠ p.1 ∧ (t : WithTop R) ≠ p.2 := by
    have := hIE ht
    simp only [mem_union, mem_iUnion, not_or, not_exists] at this
    exact this.2 p hp
  refine (hmem y).2 (Or.inr ⟨p, hp, ?_, ?_⟩)
  · by_contra! hyp
    obtain ⟨l, hl⟩ := WithBot.ne_bot_iff_exists.1 (fun h => by simp [h] at hyp : p.1 ≠ ⊥)
    rw [← hl, WithBot.coe_le_coe] at hyp
    rw [← hl, WithBot.coe_lt_coe] at hpx
    exact (hend l (hI.out hy hx ⟨hyp, hpx.le⟩)).1 hl
  · by_contra! hyp
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (fun h => by simp [h] at hyp : p.2 ≠ ⊤)
    rw [← hu, WithTop.coe_le_coe] at hyp
    rw [← hu, WithTop.coe_lt_coe] at hxp
    exact (hend u (hI.out hx hy ⟨hxp.le, hyp⟩)).2 hu

/-- A nonempty definable subset of the line that is bounded below has a greatest lower bound, even
though `R` need not be complete (van den Dries, Chapter 1, (3.3)). -/
theorem Definable.exists_isGLB (hA : S.Definable 1 {x | x 0 ∈ A}) (hne : A.Nonempty)
    (hb : BddBelow A) : ∃ s, IsGLB A s := by
  classical
  by_contra! hs
  obtain ⟨F, hF⟩ := hA.exists_finset_forall_subset_or_disjoint
  have hstep (l) (hl : l ∈ lowerBounds A) : ∃ l' ∈ lowerBounds A, l < l' := by
    by_contra! h
    exact hs l ⟨hl, h⟩
  -- A lower bound of `A` above every lower bound in `F`.
  obtain ⟨l, hl, hlF⟩ : ∃ l ∈ lowerBounds A, ∀ q ∈ F, q ∈ lowerBounds A → q < l := by
    let G := insert hb.some (F.filter (· ∈ lowerBounds A))
    have hG : G.Nonempty := Finset.insert_nonempty _ _
    have hGA : ∀ q ∈ G, q ∈ lowerBounds A := by simp [G, hb.some_mem]
    obtain ⟨l, hl, hlt⟩ := hstep _ (hGA _ (G.max'_mem hG))
    exact ⟨l, hl, fun q hq hqA => (G.le_max' q (by simp [G, hq, hqA])).trans_lt hlt⟩
  -- An element of `A` below every other point of `F`.
  obtain ⟨u, hu, huF⟩ : ∃ u ∈ A, ∀ q ∈ F, q ∉ lowerBounds A → u < q := by
    have hlt (q) (hq : q ∉ lowerBounds A) : ∃ a ∈ A, a < q := by simpa [mem_lowerBounds] using hq
    choose! a haA haq using hlt
    let G := insert hne.some ((F.filter (· ∉ lowerBounds A)).image a)
    have hG : G.Nonempty := Finset.insert_nonempty _ _
    have hGA : ∀ q ∈ G, q ∈ A := by
      simp only [G, Finset.forall_mem_insert, Finset.forall_mem_image, Finset.mem_filter]
      exact ⟨hne.some_mem, fun q hq => haA q hq.2⟩
    exact ⟨_, hGA _ (G.min'_mem hG), fun q hq hqA => (G.min'_le _ <| Finset.mem_insert_of_mem <|
      Finset.mem_image_of_mem a (by simp [hq, hqA])).trans_lt (haq q hqA)⟩
  have hlu : l ≤ u := hl hu
  have hdisj : Disjoint (Icc l u) (F : Set R) := disjoint_left.2 fun q hq hqF => by
    by_cases hqA : q ∈ lowerBounds A
    · exact (hlF q hqF hqA).not_ge hq.1
    · exact (huF q hqF hqA).not_ge hq.2
  rcases hF (Icc l u) ordConnected_Icc hdisj with h | h
  · exact hs l ⟨hl, fun b hb => hb (h (left_mem_Icc.2 hlu))⟩
  · exact disjoint_left.1 h (right_mem_Icc.2 hlu) hu

/-- A nonempty definable subset of the line that is bounded above has a least upper bound, even
though `R` need not be complete (van den Dries, Chapter 1, (3.3)). -/
theorem Definable.exists_isLUB (hA : S.Definable 1 {x | x 0 ∈ A}) (hne : A.Nonempty)
    (hb : BddAbove A) : ∃ s, IsLUB A s :=
  Definable.exists_isGLB (S := S.orderDual) (A := ofDual ⁻¹' A)
    (S.definable_orderDual_iff.2 hA) hne hb

/-- **Definable induction on the line.** Let `I` be order-connected and `x ∈ I`. A definable set
`B` contains every point of `I` above `x` as soon as it contains all points above and near `x`, it
contains `y ∈ I` whenever it contains all points strictly between `x` and `y`, and with each
`y ∈ I` above `x` it contains all points above and near `y`. -/
theorem Definable.inter_Ioi_subset [TopologicalSpace R] [OrderTopology R]
    (hB : S.Definable 1 {x | x 0 ∈ B}) (hI : I.OrdConnected) {x : R} (hx : x ∈ I)
    (hright : ∀ᶠ y in 𝓝[>] x, y ∈ B) (hlimit : ∀ y ∈ I, x < y → Ioo x y ⊆ B → y ∈ B)
    (hsucc : ∀ y ∈ I, x < y → y ∈ B → ∀ᶠ z in 𝓝[>] y, z ∈ B) : I ∩ Ioi x ⊆ B := by
  rintro y ⟨hy, hxy⟩
  by_contra hyB
  -- Let `s` be the infimum of the points above `x` outside `B`.
  have hN : S.Definable 1 {z | z 0 ∈ Ioi x ∩ Bᶜ} := (S.definable_setOf_const_lt 0 x).inter hB.compl
  obtain ⟨s, hs⟩ := hN.exists_isGLB ⟨y, hxy, hyB⟩ ⟨x, fun z hz => hz.1.le⟩
  have hxs : x ≤ s := hs.2 fun z hz => hz.1.le
  have hsy : s ≤ y := hs.1 ⟨hxy, hyB⟩
  have hsI : s ∈ I := hI.out hx hy ⟨hxs, hsy⟩
  have hsB (h : x < s) : s ∈ B := hlimit s hsI h fun z hz => by
    by_contra hzB
    exact (hs.1 ⟨hz.1, hzB⟩).not_gt hz.2
  have hsN : s ∉ Ioi x ∩ Bᶜ := fun h => h.2 (hsB h.1)
  have hsright : ∀ᶠ z in 𝓝[>] s, z ∈ B := by
    obtain rfl | hxs := hxs.eq_or_lt
    · exact hright
    · exact hsucc s hsI hxs (hsB hxs)
  have hsy' : s < y := hsy.lt_of_ne fun h => hsN (h ▸ ⟨hxy, hyB⟩)
  obtain ⟨u, hsu, hu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hsy').1 hsright
  obtain ⟨z, hz, hsz, hzu⟩ := hs.exists_between' hsN hsu
  exact hz.2 (hu ⟨hsz, hzu⟩)

section Topology

variable [TopologicalSpace R] [OrderTopology R]

/-- Near a point `x`, a definable set `A` contains all or none of the points of an order-connected
set `T` that does not contain `x`. -/
theorem Definable.eventually_nhdsWithin_or (hA : S.Definable 1 {x | x 0 ∈ A}) {T : Set R}
    (hT : T.OrdConnected) {x : R} (hx : x ∉ T) :
    (∀ᶠ y in 𝓝[T] x, y ∈ A) ∨ ∀ᶠ y in 𝓝[T] x, y ∉ A := by
  obtain ⟨F, hF⟩ := hA.exists_finset_forall_subset_or_disjoint
  obtain ⟨N, hN, hNo, hNF⟩ := F.finite_toSet.exists_ordConnected_mem_nhds x
  have hmem : N ∩ T ∈ 𝓝[T] x := inter_mem (mem_nhdsWithin_of_mem_nhds hN) self_mem_nhdsWithin
  refine (hF (N ∩ T) (hNo.inter hT) (disjoint_left.2 fun y hy hyF => ?_)).imp
    (mem_of_superset hmem) fun h => mem_of_superset hmem fun y hy => disjoint_left.1 h hy
  exact hx (hNF ⟨hy.1, hyF⟩ ▸ hy.2)

/-- A definable set contains all or none of the points above and near a given point. -/
theorem Definable.eventually_nhdsGT_or (hA : S.Definable 1 {x | x 0 ∈ A}) (x : R) :
    (∀ᶠ y in 𝓝[>] x, y ∈ A) ∨ ∀ᶠ y in 𝓝[>] x, y ∉ A :=
  hA.eventually_nhdsWithin_or ordConnected_Ioi self_notMem_Ioi

/-- A definable set contains all or none of the points below and near a given point. -/
theorem Definable.eventually_nhdsLT_or (hA : S.Definable 1 {x | x 0 ∈ A}) (x : R) :
    (∀ᶠ y in 𝓝[<] x, y ∈ A) ∨ ∀ᶠ y in 𝓝[<] x, y ∉ A :=
  hA.eventually_nhdsWithin_or ordConnected_Iio self_notMem_Iio

/-- Order-connected subsets of a dense line are definably connected: if two sets, the first of them
definable, are open in the order-connected set `I`, cover `I` and have disjoint traces on `I`, then
one of them contains `I`. -/
theorem Definable.subset_or_subset_of_ordConnected [DenselyOrdered R] {U V : Set R}
    (hU : S.Definable 1 {x | x 0 ∈ U}) (hI : I.OrdConnected)
    (hUo : IsOpen (Subtype.val ⁻¹' U : Set I)) (hVo : IsOpen (Subtype.val ⁻¹' V : Set I))
    (hIUV : I ⊆ U ∪ V) (hUV : Disjoint (I ∩ U) (I ∩ V)) : I ⊆ U ∨ I ⊆ V := by
  have hUn {z : R} (hz : z ∈ I) (hzU : z ∈ U) : ∀ᶠ w in 𝓝[I] z, w ∈ U :=
    (preimage_coe_mem_nhds_subtype (a := ⟨z, hz⟩)).1 (hUo.mem_nhds hzU)
  have hVn {z : R} (hz : z ∈ I) (hzU : z ∉ U) : ∀ᶠ w in 𝓝[I] z, w ∉ U := by
    filter_upwards [self_mem_nhdsWithin, (preimage_coe_mem_nhds_subtype (a := ⟨z, hz⟩)).1
      (hVo.mem_nhds ((hIUV hz).resolve_left hzU))] with w hw hwV hwU
    exact disjoint_left.1 hUV ⟨hw, hwU⟩ ⟨hw, hwV⟩
  -- A definable set `B` such that `B` and its complement are open in `I` is closed upwards in `I`.
  have key {B : Set R} (hB : S.Definable 1 {x | x 0 ∈ B})
      (hBn : ∀ z ∈ I, z ∈ B → ∀ᶠ w in 𝓝[I] z, w ∈ B)
      (hBn' : ∀ z ∈ I, z ∉ B → ∀ᶠ w in 𝓝[I] z, w ∉ B) {x y : R} (hx : x ∈ I) (hy : y ∈ I)
      (hxy : x < y) (hxB : x ∈ B) : y ∈ B := by
    have hsub {z w : R} (hz : z ∈ I) (hw : w ∈ I) : Ioo z w ⊆ I :=
      Ioo_subset_Icc_self.trans (hI.out hz hw)
    have hlimit (w : R) (hw : w ∈ I) (hxw : x < w) (hwB : Ioo x w ⊆ B) : w ∈ B := by
      by_contra hwB'
      have h := (hBn' w hw hwB').filter_mono (nhdsWithin_mono w (hsub hx hw))
      rw [nhdsWithin_Ioo_eq_nhdsLT hxw] at h
      obtain ⟨t, ht, htB⟩ := h.exists_mem_Ioo_left hxw
      exact htB (hwB ht)
    have hright (z : R) (hz : z ∈ I) (hzy : z < y) (hzB : z ∈ B) : ∀ᶠ w in 𝓝[>] z, w ∈ B := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hzy]
      exact (hBn z hz hzB).filter_mono (nhdsWithin_mono z (hsub hz hy))
    have hIco : Ico x y ⊆ I := Ico_subset_Icc_self.trans (hI.out hx hy)
    refine hlimit y hy hxy fun z hz => ?_
    exact hB.inter_Ioi_subset ordConnected_Ico (left_mem_Ico.2 hxy) (hright x hx hxy hxB)
      (fun w hw => hlimit w (hIco hw)) (fun w hw _ => hright w (hIco hw) hw.2)
      ⟨⟨hz.1.le, hz.2⟩, hz.1⟩
  by_contra! h
  obtain ⟨⟨y, hy, hyU⟩, x, hx, hxV⟩ := h.imp not_subset.1 not_subset.1
  have hxU := (hIUV hx).resolve_right hxV
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hyU (key hU (fun _ => hUn) (fun _ => hVn) hx hy hxy hxU)
  · exact hyU hxU
  · exact key (B := Uᶜ) hU.compl (fun _ => hVn)
      (fun z hz h => by simpa using hUn hz (not_not.1 h)) hy hx hyx hyU hxU

/-- All but finitely many points of a definable subset of the line are interior points. -/
theorem Definable.finite_diff_interior (hA : S.Definable 1 {x | x 0 ∈ A}) :
    (A \ interior A).Finite := by
  obtain ⟨F, hF⟩ := hA.exists_finset_forall_subset_or_disjoint
  refine F.finite_toSet.subset fun x hx => ?_
  by_contra hxF
  obtain ⟨N, hN, hNo, hNF⟩ := F.finite_toSet.exists_ordConnected_mem_nhds x
  rcases hF N hNo (disjoint_left.2 fun y hy hyF => hxF (hNF ⟨hy, hyF⟩ ▸ hyF)) with h | h
  · exact hx.2 (mem_interior_iff_mem_nhds.2 (mem_of_superset hN h))
  · exact disjoint_left.1 h (mem_of_mem_nhds hN) hx.1

/-- A definable subset of the line with empty interior is finite. -/
theorem Definable.finite_of_interior_eq_empty (hA : S.Definable 1 {x | x 0 ∈ A})
    (h : interior A = ∅) : A.Finite := by
  simpa [h] using hA.finite_diff_interior

/-- The frontier of a definable subset of the line is finite. -/
theorem Definable.finite_frontier (hA : S.Definable 1 {x | x 0 ∈ A}) : (frontier A).Finite := by
  refine (hA.finite_diff_interior.union (Definable.finite_diff_interior (S := S) (A := Aᶜ)
    hA.compl)).subset fun x hx => ?_
  by_cases hxA : x ∈ A
  · exact .inl ⟨hxA, (mem_frontier_iff_notMem_interior hxA).1 hx⟩
  · exact .inr ⟨hxA, (mem_frontier_iff_notMem_interior (mem_compl hxA)).1 (frontier_compl A ▸ hx)⟩

/-- If `P x y` is a definable condition, then so is the condition that `P x y` holds for all `y`
above and near the coordinate `x i`. The variable `y` is placed in coordinate `0`. -/
theorem Definable.setOf_eventually_nhdsGT {n : ℕ} {P : (Fin n → R) → R → Prop}
    (hP : S.Definable (n + 1) {z | P (Fin.tail z) (z 0)}) (i : Fin n) :
    S.Definable n {x | ∀ᶠ y in 𝓝[>] (x i), P x y} := by
  -- If `x i` is not the greatest element, the condition is
  -- `∃ b, x i < b ∧ ∀ y, x i < y → y < b → P x y`, with `y`, `b` in coordinates `0`, `1`.
  have hP' : S.Definable (n + 1 + 1) {z | P (Fin.tail (Fin.tail z)) (z 0)} := by
    convert hP.preimage_comp (Fin.cons 0 fun j => j.succ.succ : Fin (n + 1) → Fin (n + 1 + 1))
      using 1
    ext z
    have : Fin.tail (z ∘ (Fin.cons 0 fun j => j.succ.succ : Fin (n + 1) → Fin (n + 1 + 1))) =
      Fin.tail (Fin.tail z) := funext fun j => by simp [Fin.tail]
    simp [this]
  have h := (S.definable_setOf_lt i.succ 0).exists_cons.setOf_imp
    ((S.definable_setOf_lt i.succ 0).inter ((S.definable_setOf_lt i.succ.succ 0).setOf_imp
      ((S.definable_setOf_lt 0 1).setOf_imp hP')).forall_cons).exists_cons
  convert h using 1
  ext x
  have key : (∀ᶠ y in 𝓝[>] (x i), P x y) ↔
      ∀ b, x i < b → ∃ u, x i < u ∧ ∀ y, x i < y → y < u → P x y := by
    constructor
    · intro h b hb
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hb).1 h
      exact ⟨u, hu, fun y hxy hyu => hsub ⟨hxy, hyu⟩⟩
    · intro h
      by_cases hx : ∃ b, x i < b
      · obtain ⟨b, hb⟩ := hx
        obtain ⟨u, hu, hsub⟩ := h b hb
        exact mem_of_superset (Ioo_mem_nhdsGT hu) fun y hy => hsub y hy.1 hy.2
      · rw [Ioi_eq_empty_iff.2 fun b _ => not_lt.1 fun h => hx ⟨b, h⟩, nhdsWithin_empty]
        exact eventually_bot
  simpa using key

/-- If `P x y` is a definable condition, then so is the condition that `P x y` holds for all `y`
below and near the coordinate `x i`. The variable `y` is placed in coordinate `0`. -/
theorem Definable.setOf_eventually_nhdsLT {n : ℕ} {P : (Fin n → R) → R → Prop}
    (hP : S.Definable (n + 1) {z | P (Fin.tail z) (z 0)}) (i : Fin n) :
    S.Definable n {x | ∀ᶠ y in 𝓝[<] (x i), P x y} := by
  have h := S.definable_orderDual_iff.1 <| Definable.setOf_eventually_nhdsGT
    (P := fun x y => P (ofDual ∘ x) (ofDual y)) (S.definable_orderDual_iff.2 hP) i
  -- The points above and near `toDual (x i)` are those below and near `x i`.
  convert h using 1
  ext x
  simp [eventually_nhdsWithin_iff, nhds_toDual, ← Function.comp_assoc]

/-- If `P x y` is a definable condition, then so is the condition that `P x y` holds for all `y`
near the coordinate `x i`. The variable `y` is placed in coordinate `0`. -/
theorem Definable.setOf_eventually_nhds_apply {n : ℕ} {P : (Fin n → R) → R → Prop}
    (hP : S.Definable (n + 1) {z | P (Fin.tail z) (z 0)}) (i : Fin n) :
    S.Definable n {x | ∀ᶠ y in 𝓝 (x i), P x y} := by
  have h : S.Definable n {x | P x (x i)} := by
    simpa [Fin.comp_cons, preimage] using hP.preimage_comp (Fin.cons i id)
  convert (h.inter (Definable.setOf_eventually_nhdsLT hP i)).inter
    (Definable.setOf_eventually_nhdsGT hP i) using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff]
  rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, eventually_sup, eventually_sup, eventually_pure]
  tauto

/-- The fibrewise frontier of a definable set is definable: for a definable `s`, the points `z`
whose coordinate `0` lies on the frontier of the vertical fibre `{t | Fin.cons t (Fin.tail z) ∈ s}`
form a definable set. -/
theorem Definable.setOf_mem_frontier_fiber {n : ℕ} {s : Set (Fin (n + 1) → R)}
    (hs : S.Definable (n + 1) s) : S.Definable (n + 1)
      {z | z 0 ∈ frontier {t : R | (Fin.cons t (Fin.tail z) : Fin (n + 1) → R) ∈ s}} := by
  have hs' : S.Definable (n + 1 + 1)
      {z | (Fin.cons (z 0) (Fin.tail (Fin.tail z)) : Fin (n + 1) → R) ∈ s} := by
    simpa only [Fin.tail_def, Function.comp_def] using
      hs.setOf_cons_comp_mem 0 fun j => j.succ.succ
  have h₁ := Definable.setOf_eventually_nhds_apply
    (P := fun z t => (Fin.cons t (Fin.tail z) : Fin (n + 1) → R) ∈ s) hs' 0
  have h₂ := Definable.setOf_eventually_nhds_apply
    (P := fun z t => (Fin.cons t (Fin.tail z) : Fin (n + 1) → R) ∉ s) hs'.compl 0
  convert (h₁.union h₂).compl using 1
  ext z
  rw [mem_ofPred_eq, frontier_eq_closure_inter_closure, mem_inter_iff,
    mem_closure_iff_frequently, mem_closure_iff_frequently]
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_eventually, not_not, and_comm]

/-- For a definable `s`, the points `x` over which the vertical fibre `{t | Fin.cons t x ∈ s}` is
infinite form a definable set. -/
theorem Definable.setOf_infinite [DenselyOrdered R] {n : ℕ} {s : Set (Fin (n + 1) → R)}
    (hs : S.Definable (n + 1) s) :
    S.Definable n {x | {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s}.Infinite} := by
  -- The fibre is infinite exactly when it contains an interval `(p, q)`. The points `t`, `q`, `p`
  -- are placed in coordinates `0`, `1`, `2`. Coordinate `2` is written `Fin.succ 1`, so that
  -- `Fin.cons_succ` evaluates it.
  have h := (((S.definable_setOf_lt 1 0).inter (((S.definable_setOf_lt (Fin.succ 1) 0).setOf_imp
    ((S.definable_setOf_lt 0 1).setOf_imp (hs.setOf_cons_comp_mem 0
      fun j => j.succ.succ.succ))).forall_cons)).exists_cons).exists_cons
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, Function.comp_def, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  constructor
  · intro h
    have := nontrivial_of_nontrivial h.nontrivial
    obtain ⟨p, q, hpq, hsub⟩ := isOpen_interior.exists_Ioo_subset <|
      ne_empty_iff_nonempty.1 fun h' => h ((hs.setOf_cons_mem x).finite_of_interior_eq_empty h')
    exact ⟨p, q, hpq, fun t hpt htq =>
      interior_subset (s := {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s}) (hsub ⟨hpt, htq⟩)⟩
  · rintro ⟨p, q, hpq, hsub⟩
    exact (Ioo_infinite hpq).mono fun t (ht : t ∈ Ioo p q) => hsub t ht.1 ht.2

end Topology

end TauCeti.OMinimalStructure
