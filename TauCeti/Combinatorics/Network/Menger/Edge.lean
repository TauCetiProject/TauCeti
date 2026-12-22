/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Network.Decomposition
public import TauCeti.Combinatorics.Network.SetFlow
import TauCeti.Combinatorics.Network.Path.Trimming
import Mathlib.Tactic.Linarith

/-!
# Menger's theorem for arrow-disjoint directed paths

Let `Q` be an arrow family on a vertex type `V`, and let `s ≠ t`. A family of directed `s`–`t`
paths is *arrow-disjoint* when no arrow identity is traversed by two of its members; parallel
arrows are distinct arrows. A set `F` of arrows *separates* `t` from `s` when every walk from `s`
to `t` traverses an arrow of `F`, that is, when `t` is not reachable from `s` without the arrows
of `F`.

This file proves the local edge form of Menger's theorem for directed networks with finitely many
vertices and arrows: the largest number of arrow-disjoint `s`–`t` paths equals the least number of
arrows separating `t` from `s`. Weak duality, that every arrow-disjoint family of `s`–`t` walks is
finite and has at most as many members as every finite separating set of arrows, needs no
finiteness of the vertex or arrow types, nor of the family: each member traverses an arrow of the
separating set, and different members traverse different arrows.

It also proves the set-to-set form for disjoint vertex sets `A` and `B`. An *`A`–`B` path* runs from
a vertex of `A` to a vertex of `B` and has no other vertex in `A` or `B`; arrow-disjoint `A`–`B`
paths may share their endpoints. A set of arrows *separates* `B` from `A` when after deleting it no
vertex of `B` is reachable from a vertex of `A`. The largest number of arrow-disjoint `A`–`B` paths
equals the least number of arrows separating `B` from `A`; weak duality for families and finite
separating sets again needs no finiteness of the vertex or arrow types, nor of the family.

Attainment is reduced to the max-flow/min-cut theorem over `ℤ` with capacity one on every arrow,
between the vertex sets `A` and `B` (`TauCeti.SetFlow.exists_val_eq_arrowSum`). A maximum flow has
the value of a cut `S`, which is the number of arrows leaving `S`; those arrows separate `B` from
`A`. A path–cycle decomposition of the flow has paths from supply to demand vertices whose weights
add up to the value. Every arrow carries at most one unit, so every path has weight one and no two
paths share an arrow (`TauCeti.PathCycleDecomposition.pairwise_disjoint_arrows`). Each path is
finally trimmed to an `A`–`B` path, which traverses only arrows of the original path
(`TauCeti.ArrowWalk.trimToSets`). The `s`–`t` theorem is the case of the singleton terminal sets
`A = {s}` and `B = {t}`.

## Main results

* `TauCeti.natCard_sub_one_le_card_of_completeCut`: a finite set of arrows containing every
  arrow across a nontrivial complete directed cut has at least one fewer member than the number
  of vertices.
* `TauCeti.finite_of_not_reachableWithout` and `TauCeti.natCard_le_card_of_not_reachableWithout`:
  **weak duality**, an arrow-disjoint family of `s`–`t` walks is finite and has at most as many
  members as any finite set of arrows separating `t` from `s`.
* `TauCeti.SetFlow.exists_paths_card_eq_val`: an integer `A`–`B` flow carrying at most one unit on
  every arrow carries as many arrow-disjoint paths from `A` to `B` as its value.
* `TauCeti.finite_of_forall_not_reachableWithout` and
  `TauCeti.natCard_le_card_of_forall_not_reachableWithout`: weak duality for arrow-disjoint
  families of walks from `A` to `B` and finite sets of arrows separating `B` from `A`.
* `TauCeti.exists_paths_setArrowSeparator_card_eq`: **Menger's theorem** for arrow-disjoint
  directed paths between disjoint vertex sets, in witness form.
* `TauCeti.forall_exists_reachableWithout_iff_exists_paths`: its predicate form.
* `TauCeti.exists_paths_arrowSeparator_card_eq`: **Menger's theorem** for arrow-disjoint directed
  paths, in witness form: there are a family of arrow-disjoint `s`–`t` paths and a set of arrows
  separating `t` from `s` of the same size.
* `TauCeti.forall_reachableWithout_iff_exists_paths`: the predicate form, `t` stays reachable from
  `s` after deleting any fewer than `k` arrows exactly when there are `k` arrow-disjoint `s`–`t`
  paths.

## References

* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927).
* L. R. Ford, D. R. Fulkerson, *Maximal flow through a network*, Canad. J. Math. 8 (1956).
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003,
  Section 9.1.
-/
public section

namespace TauCeti

open Finset

universe u v

variable {V : Type u} {Q : V → V → Type v} {s t : V}

/-- If every vertex of `C` has an arrow to every vertex outside `C`, then any finite set containing
all arrows leaving `C` has at least `Nat.card V - 1` members, provided `C` and its complement are
nonempty. -/
theorem natCard_sub_one_le_card_of_completeCut {C : Set V} (hs : s ∈ C) (ht : t ∉ C)
    (hC : ∀ u ∈ C, ∀ w ∉ C, Nonempty (Q u w)) {F : Finset (Σ x y, Q x y)}
    (hF : ∀ ⦃v w : V⦄ (e : Q v w), v ∈ C → w ∉ C → ⟨v, w, e⟩ ∈ F) :
    Nat.card V - 1 ≤ #F := by
  classical
  rcases finite_or_infinite V with hV | hV
  swap
  · simp [Nat.card_eq_zero_of_infinite]
  let _ := Fintype.ofFinite V
  set D : Finset V := {v | v ∈ C}
  have hsub : D ×ˢ Dᶜ ⊆ ({a ∈ F | a.1 ∈ C ∧ a.2.1 ∉ C}).image fun a ↦ (a.1, a.2.1) := by
    rintro ⟨v, w⟩ hvw
    simp only [D, mem_product, mem_compl, mem_filter, mem_univ, true_and] at hvw
    obtain ⟨e⟩ := hC v hvw.1 w hvw.2
    exact mem_image.2 ⟨⟨v, w, e⟩, mem_filter.2 ⟨hF e hvw.1 hvw.2, hvw.1, hvw.2⟩, rfl⟩
  have hcard := (card_le_card hsub).trans (card_image_le.trans (card_filter_le _ _))
  rw [card_product] at hcard
  have hD : 1 ≤ #D := card_pos.2 ⟨s, by simpa [D] using hs⟩
  have hDc : 1 ≤ #Dᶜ := card_pos.2 ⟨t, by simpa [D] using ht⟩
  rw [Nat.sub_le_iff_le_add, Nat.card_eq_fintype_card, ← card_add_card_compl D]
  nlinarith

/-- Each member of an arrow-disjoint family of walks from `A` to `B` traverses an arrow of a
separating finite set `F`, and different members traverse different arrows. -/
private theorem exists_injective_arrow_of_forall_not_reachableWithout {A B : Set V} {ι : Type*}
    {a b : ι → V} {P : ∀ i, ArrowWalk Q (a i) (b i)} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    (hP : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) {F : Finset (Σ x y, Q x y)}
    (hF : ∀ a ∈ A, ∀ b ∈ B, ¬ReachableWithout (F : Set (Σ x y, Q x y)) a b) :
    ∃ g : ι → F, Function.Injective g := by
  have h (i : ι) : ∃ e ∈ (P i).arrows, e ∈ F := by
    by_contra! h
    exact hF _ (ha i) _ (hb i) (reachableWithout_def.2 ⟨P i, fun e he heF ↦ h e he heF⟩)
  choose g hg hgF using h
  refine ⟨fun i ↦ ⟨g i, hgF i⟩, fun i j hij ↦ ?_⟩
  by_contra hne
  have hgij : g i = g j := congrArg Subtype.val hij
  exact hP hne (hg i) (hgij ▸ hg j)

/-- **Weak duality for arrow-disjoint set-to-set walks, finiteness.** A family of walks, each from
a vertex of `A` to a vertex of `B`, of which no two traverse a common arrow, is finite if some
finite set of arrows has a deletion that leaves no vertex of `B` reachable from a vertex of `A`. -/
theorem finite_of_forall_not_reachableWithout {A B : Set V} {ι : Type*}
    {a b : ι → V} {P : ∀ i, ArrowWalk Q (a i) (b i)} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    (hP : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) {F : Finset (Σ x y, Q x y)}
    (hF : ∀ a ∈ A, ∀ b ∈ B, ¬ReachableWithout (F : Set (Σ x y, Q x y)) a b) : Finite ι :=
  have ⟨_, hg⟩ := exists_injective_arrow_of_forall_not_reachableWithout ha hb hP hF
  Finite.of_injective _ hg

/-- **Weak duality for arrow-disjoint set-to-set walks.** A family of walks, each from a vertex of
`A` to a vertex of `B`, of which no two traverse a common arrow, has at most as many members as any
finite set of arrows whose deletion leaves no vertex of `B` reachable from a vertex of `A`. -/
theorem natCard_le_card_of_forall_not_reachableWithout {A B : Set V} {ι : Type*}
    {a b : ι → V} {P : ∀ i, ArrowWalk Q (a i) (b i)} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    (hP : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) {F : Finset (Σ x y, Q x y)}
    (hF : ∀ a ∈ A, ∀ b ∈ B, ¬ReachableWithout (F : Set (Σ x y, Q x y)) a b) :
    Nat.card ι ≤ #F := by
  obtain ⟨g, hg⟩ := exists_injective_arrow_of_forall_not_reachableWithout ha hb hP hF
  simpa using Nat.card_le_card_of_injective _ hg

/-- **Weak duality for arrow-disjoint walks, finiteness.** A family of `s`–`t` walks of which no
two traverse a common arrow is finite if some finite set of arrows has a deletion that leaves `t`
unreachable from `s`. -/
theorem finite_of_not_reachableWithout {ι : Type*} {P : ι → ArrowWalk Q s t}
    (hP : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) {F : Finset (Σ x y, Q x y)}
    (hF : ¬ReachableWithout (F : Set (Σ x y, Q x y)) s t) : Finite ι :=
  finite_of_forall_not_reachableWithout (A := {s}) (B := {t}) (a := fun _ ↦ s)
    (b := fun _ ↦ t) (P := P) (fun _ ↦ Set.mem_singleton s) (fun _ ↦ Set.mem_singleton t) hP
    (by simpa using hF)

/-- **Weak duality for arrow-disjoint walks.** A family of `s`–`t` walks of which no two traverse a
common arrow has at most as many members as any finite set of arrows whose deletion leaves `t`
unreachable from `s`. -/
theorem natCard_le_card_of_not_reachableWithout {ι : Type*} {P : ι → ArrowWalk Q s t}
    (hP : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) {F : Finset (Σ x y, Q x y)}
    (hF : ¬ReachableWithout (F : Set (Σ x y, Q x y)) s t) : Nat.card ι ≤ #F :=
  natCard_le_card_of_forall_not_reachableWithout (A := {s}) (B := {t}) (a := fun _ ↦ s)
    (b := fun _ ↦ t) (P := P) (fun _ ↦ Set.mem_singleton s) (fun _ ↦ Set.mem_singleton t) hP
    (by simpa using hF)

/-- Any arrow set containing all arrows leaving an admissible terminal cut separates its sink
terminals from its source terminals. -/
theorem TerminalCut.IsAdmissible.not_reachableWithout_of_cut_subset {A B S : Finset V}
    (hS : TerminalCut.IsAdmissible A B S) {F : Set (Σ x y, Q x y)}
    (hF : ∀ ⦃v w : V⦄ (e : Q v w), v ∈ S → w ∉ S → ⟨v, w, e⟩ ∈ F)
    (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ B) : ¬ReachableWithout F a b := by
  intro h
  exact disjoint_left.1 hS.disjoint
    (h.mem_of_mem (C := (S : Set V)) (hS.subset ha) fun v w e hv he ↦ by
      by_contra hw
      exact he (hF e hv hw)) hb

/-- Every finite arrow separator gives an admissible original source side whose unit cut capacity
is at most the size of the separator. -/
theorem exists_isAdmissible_arrowSum_one_le_card_of_separator
    [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {A B : Finset V}
    (F : Finset (Σ x y, Q x y))
    (hF : ∀ a ∈ A, ∀ b ∈ B, ¬ReachableWithout (F : Set (Σ x y, Q x y)) a b) :
    ∃ R : Finset V, TerminalCut.IsAdmissible A B R ∧
      arrowSum (1 : Assignment Q ℤ) R Rᶜ ≤ (#F : ℤ) := by
  classical
  let R : Finset V := {v | ∃ a ∈ A, ReachableWithout (F : Set (Σ x y, Q x y)) a v}
  have hR : TerminalCut.IsAdmissible A B R := TerminalCut.isAdmissible_iff.2 ⟨
    fun a ha ↦ by
      simp only [R, mem_filter, mem_univ, true_and]
      exact ⟨a, ha, ReachableWithout.refl _ _⟩,
    disjoint_left.2 fun b hb hbB ↦ by
      obtain ⟨a, ha, hab⟩ := by simpa [R] using hb
      exact hF a ha b hbB hab⟩
  refine ⟨R, hR, ?_⟩
  rw [arrowSum_one, Nat.cast_le]
  apply card_le_card
  intro e he
  simp only [mem_filter, mem_univ, true_and, mem_compl] at he
  obtain ⟨a, ha, hae⟩ := by simpa [R] using he.1
  by_contra heF
  apply he.2
  simp only [R, mem_filter, mem_univ, true_and]
  exact ⟨a, ha, hae.tail e.2.2 heF⟩

/-! ### Arrow-disjoint paths between vertex sets -/

/-- An integer `A`–`B` flow carrying at most one unit on every arrow carries as many directed paths
as its value, each from a vertex of `A` to a vertex of `B`, with no internal vertex in either
terminal set and no arrow shared by two paths. Every arrow of an extracted path carries exactly
one unit of the flow. -/
theorem SetFlow.exists_paths_card_eq_val [Fintype V] [∀ x y, Fintype (Q x y)]
    {cap : Assignment Q ℤ} {A B : Finset V} (f : SetFlow cap A B)
    (hf : ∀ ⦃x y : V⦄ (e : Q x y), f.toFun e ≤ 1) :
    ∃ (k : ℕ) (a b : Fin k → V) (P : ∀ i, ArrowWalk Q (a i) (b i)), (k : ℤ) = f.val ∧
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).vertices, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      (∀ i, ∀ e ∈ (P i).arrows, f.toFun e.2.2 = 1) ∧
      Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := by
  classical
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition (f := f.toFun) fun _ _ e ↦ f.nonneg e
  -- Every path of the decomposition starts at a supply vertex, which lies in `A` but not in `B`,
  -- and ends at a demand vertex, which lies in `B`.
  have hsource (p : WeightedWalk Q ℤ) (hp : p ∈ D.paths) : p.source ∈ A ∧ p.source ∉ B := by
    refine ⟨by_contra fun hA ↦ D.source_ne_of_mem_paths hp ?_ rfl,
      fun hB ↦ D.source_ne_of_mem_paths hp (f.excessAt_nonneg _ hB) rfl⟩
    by_cases hB : p.source ∈ B
    · exact f.excessAt_nonneg _ hB
    · exact (f.conserve _ hA hB).ge
  have htarget (p : WeightedWalk Q ℤ) (hp : p ∈ D.paths) : p.target ∈ B := by
    by_contra hB
    refine D.target_ne_of_mem_paths hp ?_ rfl
    by_cases hA : p.target ∈ A
    · exact f.excessAt_nonpos _ hA
    · exact (f.conserve _ hA hB).le
  let P (i : Fin D.paths.length) := D.paths[(i : ℕ)].walk
  have hA (i : Fin D.paths.length) : D.paths[(i : ℕ)].source ∈ (A : Set V) :=
    (hsource _ (List.getElem_mem i.isLt)).1
  have hB (i : Fin D.paths.length) : D.paths[(i : ℕ)].target ∈ (B : Set V) :=
    htarget _ (List.getElem_mem i.isLt)
  refine ⟨D.paths.length, fun i ↦ (P i).trimToSetsSource (hA i) (hB i),
    fun i ↦ (P i).trimToSetsTarget (hA i) (hB i), fun i ↦ (P i).trimToSets (hA i) (hB i), ?_,
    fun i ↦ (P i).trimToSetsSource_mem (hA i) (hB i),
    fun i ↦ (P i).trimToSetsTarget_mem (hA i) (hB i),
    fun i ↦ (D.isPath_walk _ (List.getElem_mem i.isLt)).trimToSets _ _,
    fun i _ hv ↦ (P i).notMem_and_notMem_of_mem_vertices_trimToSets (hA i) (hB i) hv,
    fun i e he ↦ D.apply_eq_one_of_mem_arrows (List.getElem_mem _)
      ((P i).arrows_trimToSets_subset (hA i) (hB i) he) (hf _),
    ArrowWalk.pairwise_disjoint_arrows_trimToSets (D.pairwise_disjoint_arrows hf) hA hB⟩
  -- The value is the total weight of the paths ending in `B`, each of weight one.
  have hval := WeightedWalk.sum_excessAt_sum_map_assignment D.paths B
  rw [← D.pathAssignment_def, List.filter_eq_self.2 fun p hp ↦ decide_eq_true (htarget p hp),
    List.filter_eq_nil_iff.2 fun p hp ↦ by simpa using (hsource p hp).2] at hval
  simp only [D.excessAt_pathAssignment, List.map_nil, List.sum_nil, sub_zero] at hval
  rw [f.val_def, hval,
    List.map_congr_left fun p hp ↦ D.weight_eq_one_of_mem_paths hp fun _ _ ↦ hf _,
    List.map_const', List.sum_replicate, nsmul_one]

/-- **Menger's theorem for arrow-disjoint directed paths between vertex sets.** Let `A` and `B` be
disjoint sets of vertices of a finite arrow family. Some family of `k` directed paths, the `i`-th
from `a i ∈ A` to `b i ∈ B` with its other vertices in neither `A` nor `B`, no two of which
traverse a common arrow, and some set of `k` arrows whose deletion leaves no vertex of `B` reachable
from a vertex of `A` exist. By `TauCeti.natCard_le_card_of_forall_not_reachableWithout`, the family
is then largest and the set of arrows smallest. -/
theorem exists_paths_setArrowSeparator_card_eq [Finite V] [∀ x y, Finite (Q x y)]
    {A B : Finset V} (hAB : Disjoint A B) :
    ∃ (k : ℕ) (a b : Fin k → V) (P : ∀ i, ArrowWalk Q (a i) (b i)) (F : Finset (Σ x y, Q x y)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).vertices, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      (Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ReachableWithout (F : Set (Σ x y, Q x y)) a b) ∧ #F = k := by
  classical
  have := Fintype.ofFinite V
  have (x y : V) : Fintype (Q x y) := Fintype.ofFinite _
  -- A maximum `A`–`B` flow for unit capacities has the value of an `A`–`B` cut `S`: the number of
  -- arrows leaving `S`, which separate `B` from `A`.
  obtain ⟨f, S, hS, hval⟩ :=
    SetFlow.exists_val_eq_arrowSum hAB (cap := (1 : Assignment Q ℤ)) fun _ _ _ ↦ zero_le_one
  obtain ⟨k, a, b, P, hk, ha, hb, hP, hint, -, hdisj⟩ :=
    f.exists_paths_card_eq_val fun _ _ e ↦ f.le_cap e
  refine ⟨k, a, b, P, ({e : Σ x y, Q x y | e.1 ∈ S ∧ e.2.1 ∈ Sᶜ} : Finset _), ha, hb,
    hP, hint, hdisj, fun a ha b hb ↦ hS.not_reachableWithout_of_cut_subset
      (by intro v w e hv hw; simpa using ⟨hv, hw⟩) a ha b hb, ?_⟩
  rw [← Nat.cast_inj (R := ℤ), hk, hval, arrowSum_one]

/-- **Menger's theorem for arrow-disjoint directed paths between vertex sets, predicate form.** Let
`A` and `B` be sets of vertices of a finite arrow family. After deleting any fewer than
`k` arrows, some vertex of `B` stays reachable from some vertex of `A` exactly when there are `k`
directed paths, each from a vertex of `A` to a vertex of `B` with its other vertices in neither `A`
nor `B`, no two of which traverse a common arrow. -/
theorem forall_exists_reachableWithout_iff_exists_paths [Finite V] [∀ x y, Finite (Q x y)]
    {A B : Finset V} (k : ℕ) :
    (∀ F : Finset (Σ x y, Q x y), #F < k →
        ∃ a ∈ A, ∃ b ∈ B, ReachableWithout (F : Set (Σ x y, Q x y)) a b) ↔
      ∃ (a b : Fin k → V) (P : ∀ i, ArrowWalk Q (a i) (b i)), (∀ i, a i ∈ A) ∧
        (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ v ∈ (P i).vertices, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
        Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := by
  refine ⟨fun h ↦ ?_, fun ⟨a, b, P, ha, hb, _, _, hP⟩ F hF ↦ ?_⟩
  · -- If `A` and `B` share a vertex `v`, take `k` copies of the trivial path at `v`.
    rcases em' (Disjoint A B) with hAB | hAB
    · obtain ⟨v, hvA, hvB⟩ := not_disjoint_iff.1 hAB
      exact ⟨fun _ ↦ v, fun _ ↦ v, fun _ ↦ .nil v, fun _ ↦ hvA, fun _ ↦ hvB,
        fun _ ↦ ArrowWalk.isPath_nil v, fun _ w hw h _ ↦ absurd (by simpa using hw) h,
        fun _ _ _ ↦ by simp⟩
    obtain ⟨m, a, b, P, F, ha, hb, hP, hint, hdisj, hF, hFm⟩ :=
      exists_paths_setArrowSeparator_card_eq (Q := Q) hAB
    have hkm : k ≤ m := hFm ▸ not_lt.1 fun hlt ↦
      let ⟨a, ha, b, hb, hab⟩ := h F hlt
      hF a ha b hb hab
    exact ⟨fun i ↦ a (Fin.castLE hkm i), fun i ↦ b (Fin.castLE hkm i),
      fun i ↦ P (Fin.castLE hkm i), fun i ↦ ha _, fun i ↦ hb _, fun i ↦ hP _,
      fun i ↦ hint _, hdisj.comp_of_injective (Fin.castLE_injective hkm)⟩
  · by_contra h
    push Not at h
    exact hF.not_ge (by simpa using natCard_le_card_of_forall_not_reachableWithout ha hb hP h)

/-! ### Arrow-disjoint paths between two vertices -/

/-- **Menger's theorem for arrow-disjoint directed paths.** For distinct vertices `s` and `t` of a
finite arrow family, some family of directed `s`–`t` paths, no two of which traverse a common
arrow, has as many members as some set of arrows whose deletion leaves `t` unreachable from `s`.
By `TauCeti.natCard_le_card_of_not_reachableWithout`, the family is then largest and the set of
arrows smallest. This is the case of one source and one sink terminal of
`TauCeti.exists_paths_setArrowSeparator_card_eq`. -/
theorem exists_paths_arrowSeparator_card_eq [Finite V] [∀ x y, Finite (Q x y)] (hst : s ≠ t) :
    ∃ (k : ℕ) (P : Fin k → ArrowWalk Q s t) (F : Finset (Σ x y, Q x y)),
      (∀ i, (P i).IsPath) ∧ (Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) ∧
      ¬ReachableWithout (F : Set (Σ x y, Q x y)) s t ∧ #F = k := by
  obtain ⟨k, a, b, P, F, ha, hb, hP, -, hdisj, hF, hk⟩ :=
    exists_paths_setArrowSeparator_card_eq (Q := Q) (disjoint_singleton.2 hst)
  obtain rfl : a = fun _ ↦ s := funext fun i ↦ mem_singleton.1 (ha i)
  obtain rfl : b = fun _ ↦ t := funext fun i ↦ mem_singleton.1 (hb i)
  exact ⟨k, P, F, hP, hdisj, hF s (mem_singleton_self s) t (mem_singleton_self t), hk⟩

/-- **Menger's theorem for arrow-disjoint directed paths, predicate form.** For vertices `s` and
`t` of a finite arrow family, `t` stays reachable from `s` after deleting any fewer than `k` arrows
exactly when there are `k` directed `s`–`t` paths, no two of which traverse a common arrow. -/
theorem forall_reachableWithout_iff_exists_paths [Finite V] [∀ x y, Finite (Q x y)] (k : ℕ) :
    (∀ F : Finset (Σ x y, Q x y), #F < k → ReachableWithout (F : Set (Σ x y, Q x y)) s t) ↔
      ∃ P : Fin k → ArrowWalk Q s t, (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := by
  have h := forall_exists_reachableWithout_iff_exists_paths (Q := Q) (A := {s}) (B := {t}) k
  simp only [mem_singleton, exists_eq_left] at h
  refine h.trans ⟨fun ⟨a, b, P, ha, hb, hP, _, hdisj⟩ ↦ ?_, fun ⟨P, hP, hdisj⟩ ↦ ?_⟩
  · obtain rfl : a = fun _ ↦ s := funext ha
    obtain rfl : b = fun _ ↦ t := funext hb
    exact ⟨P, hP, hdisj⟩
  · exact ⟨fun _ ↦ s, fun _ ↦ t, P, fun _ ↦ rfl, fun _ ↦ rfl, hP,
      fun _ _ _ hs ht ↦ ⟨hs, ht⟩, hdisj⟩

end TauCeti
