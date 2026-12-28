/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.MinorSparse.Labelling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.LayerCake
import Mathlib.Tactic.Linarith

/-!
# Merging rounds

Merging rounds coarsen a partition of the vertices of a multigraph while making definite progress
on the number of edges it cuts. The partition is given by a labelling `p : V(G) → ι`. The load of a
label is `Q` times the number of edges leaving its part plus the number of vertices in the part. A
merging round sends some labels to others, called centres. A label may be sent to a centre only if
its load is small compared with the number of edges joining the two parts, and any two centres are
joined by few edges compared with their loads.

Merging the parts along a merging round keeps connected parts connected, multiplies the maximal
load by at most `C + 1`, and removes from the cut the edges between each label and its centre. If
the labelling is `(c, k)`-sparse, only few of the cut edges join two centres, so for `C > 2 c` the
cut shrinks by a constant factor up to an error which is linear in the number of vertices and in
`k`.

## Main definitions

* `Graph.labelLoad`: the load of a label.
* `Graph.IsMergingRound`: merging rounds with constants `C` and `Q`.

## Main results

* `Graph.exists_isMergingRound`: every labelling has a merging round.
* `Graph.sum_labelLoad`: the sum of all loads.
* `Graph.IsMergingRound.isConnectedLabelling_comp`: merging keeps the parts connected.
* `Graph.IsMergingRound.labelLoad_comp_le_mul`: the growth of the loads.
* `Graph.IsMergingRound.ncard_labelCut_comp_add_sum_le`: the edges removed from the cut.
* `Graph.IsMergingRound.mul_ncard_labelCut_sdiff_le`: the bound on the edges between centres.
* `Graph.IsMergingRound.sq_mul_ncard_labelCut_comp_le`: progress in one round.
-/

public section

open Finset

namespace Graph

variable {V E ι κ : Type*} {G : Graph V E} {p : V(G) → ι} {f : ι → ι} {i j : ι} {C Q M : ℕ}
  {c k : ℝ}

/-- The load of the label `i` of a labelling `p`: `Q` times the number of edges leaving the part
labelled `i`, plus the number of vertices of that part. -/
noncomputable def labelLoad (G : Graph V E) (Q : ℕ) (p : V(G) → ι) (i : ι) : ℕ :=
  Q * (G.edgeCut (labelPart p i)).ncard + (labelPart p i).ncard

theorem labelLoad_def (Q : ℕ) (p : V(G) → ι) (i : ι) : G.labelLoad Q p i =
    Q * (G.edgeCut (labelPart p i)).ncard + (labelPart p i).ncard := (rfl)

/-- The number of vertices of a part is at most the load of its label. -/
theorem ncard_labelPart_le_labelLoad (Q : ℕ) (p : V(G) → ι) (i : ι) :
    (labelPart p i).ncard ≤ G.labelLoad Q p i :=
  Nat.le_add_left _ _

/-- A merging round with constants `C` and `Q` on a labelling `p` of the vertices of a multigraph
is an idempotent map `f` of the labels. Its fixed points are called centres. A label `i` that is not
a centre has load less than `C * Q` times the number of edges joining its part to the part of
`f i`, and for two distinct centres this multiple of the number of edges joining their parts is at
most the load of each. -/
structure IsMergingRound (G : Graph V E) (C Q : ℕ) (p : V(G) → ι) (f : ι → ι) : Prop where
  /-- Every label is sent to a centre. -/
  map_map : ∀ i, f (f i) = f i
  /-- A label which is not a centre is heavily joined to its centre. -/
  labelLoad_lt : ∀ i, f i ≠ i → G.labelLoad Q p i <
    C * Q * (G.edgesBetween (labelPart p i) (labelPart p (f i))).ncard
  /-- Distinct centres are lightly joined. -/
  le_labelLoad : ∀ i j, i ≠ j → f i = i → f j = j →
    C * Q * (G.edgesBetween (labelPart p i) (labelPart p j)).ncard ≤ G.labelLoad Q p i

/-! ### Existence -/

/-- The greedy construction, for a symmetric function `w` on pairs of labels: in order of
non-increasing load, send a label to an earlier centre if possible, and make it a centre
otherwise. -/
private theorem exists_greedy [Finite ι] (l : ι → ℕ) (w : ι → ι → ℕ) (hw : ∀ i j, w i j = w j i) :
    ∃ f : ι → ι, (∀ i, f (f i) = f i) ∧ (∀ i, f i ≠ i → l i < w i (f i)) ∧
      ∀ i j, i ≠ j → f i = i → f j = j → w i j ≤ l i := by
  classical
  have := Fintype.ofFinite ι
  -- The statement for the labels in a set `s`, which `f` preserves.
  suffices h : ∀ s : Finset ι, ∃ f : ι → ι, (∀ i ∈ s, f i ∈ s) ∧ (∀ i ∈ s, f (f i) = f i) ∧
      (∀ i ∈ s, f i ≠ i → l i < w i (f i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = i → f j = j → w i j ≤ l i by
    obtain ⟨f, -, h₁, h₂, h₃⟩ := h univ
    exact ⟨f, fun i ↦ h₁ i (mem_univ i), fun i ↦ h₂ i (mem_univ i),
      fun i j ↦ h₃ i (mem_univ i) j (mem_univ j)⟩
  intro s
  induction s using Finset.induction_on_min_value l with
  | empty => exact ⟨id, by simp⟩
  | @insert a s ha hl ih =>
    obtain ⟨f, h₀, h₁, h₂, h₃⟩ := ih
    have hne : ∀ i ∈ s, i ≠ a := fun i hi h ↦ ha (h ▸ hi)
    by_cases h : ∃ j ∈ s, f j = j ∧ l a < w a j
    · obtain ⟨j, hj, hfj, hlj⟩ := h
      refine ⟨Function.update f a j, ?_⟩
      grind [Function.update_apply]
    · push Not at h
      refine ⟨Function.update f a a, ?_⟩
      grind [Function.update_apply]

/-- Every labelling with finitely many labels has a merging round, for all constants. -/
theorem exists_isMergingRound [Finite ι] (C Q : ℕ) (p : V(G) → ι) :
    ∃ f, G.IsMergingRound C Q p f := by
  obtain ⟨f, h₁, h₂, h₃⟩ := exists_greedy (G.labelLoad Q p)
    (fun i j ↦ C * Q * (G.edgesBetween (labelPart p i) (labelPart p j)).ncard)
    fun i j ↦ by rw [edgesBetween_comm]
  exact ⟨f, h₁, h₂, h₃⟩

namespace IsMergingRound

/-- A label that is not a centre has an edge joining its part to the part of its centre. -/
theorem edgesBetween_nonempty (hf : G.IsMergingRound C Q p f) (hi : f i ≠ i) :
    (G.edgesBetween (labelPart p i) (labelPart p (f i))).Nonempty := by
  by_contra h
  simpa [Set.not_nonempty_iff_eq_empty.mp h] using hf.labelLoad_lt i hi

/-- A label with an empty part is a centre. -/
theorem map_eq_self_of_notMem_range (hf : G.IsMergingRound C Q p f) (hi : i ∉ Set.range p) :
    f i = i := by
  by_contra h
  obtain ⟨e, he⟩ := hf.edgesBetween_nonempty h
  obtain ⟨x, hx, -⟩ := mem_edgesBetween.mp he
  exact hi (labelPart_nonempty_iff.mp ⟨x, hx⟩)

/-- Merging the parts of a connected labelling along a merging round gives a connected
labelling. -/
theorem isConnectedLabelling_comp (hf : G.IsMergingRound C Q p f)
    (hp : G.IsConnectedLabelling p) : G.IsConnectedLabelling (f ∘ p) :=
  hp.comp hf.map_map fun _ _ hi ↦ hf.edgesBetween_nonempty hi

end IsMergingRound

/-! ### Counting edges by the labels of their ends -/

section Counting

variable [Fintype E(G)] [DecidableEq ι]

private theorem ncard_labelCut (p : V(G) → ι) :
    (G.labelCut p).ncard = #{e : E(G) | ¬ ((G.edgeEnds e).map p).IsDiag} := by
  rw [labelCut_eq_image, Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_coe_finset, coe_filter_univ]

private theorem ncard_edgesBetween (p : V(G) → ι) (i j : ι) :
    (G.edgesBetween (labelPart p i) (labelPart p j)).ncard =
      #{e : E(G) | (G.edgeEnds e).map p = s(i, j)} := by
  rw [edgesBetween_labelPart, Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_coe_finset, coe_filter_univ]

private theorem ncard_edgeCut (p : V(G) → ι) (i : ι) : (G.edgeCut (labelPart p i)).ncard =
    #{e : E(G) | ¬ ((G.edgeEnds e).map p).IsDiag ∧ i ∈ (G.edgeEnds e).map p} := by
  rw [edgeCut_labelPart, Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_coe_finset, coe_filter_univ]

end Counting

private theorem ncard_labelPart [Fintype V(G)] [DecidableEq ι] (p : V(G) → ι) (i : ι) :
    (labelPart p i).ncard = #{x : V(G) | p x = i} := by
  rw [labelPart_def, Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset,
    coe_filter_univ]
  rfl

/-- The loads of a labelling add up to twice `Q` times the number of cut edges plus the number of
vertices, since every cut edge leaves two parts. -/
theorem sum_labelLoad [Finite V(G)] [Finite E(G)] [Fintype ι] (Q : ℕ) (p : V(G) → ι) :
    ∑ i, G.labelLoad Q p i = 2 * (Q * (G.labelCut p).ncard) + V(G).ncard := by
  classical
  have := Fintype.ofFinite V(G)
  have := Fintype.ofFinite E(G)
  have hedges : ∑ i, (G.edgeCut (labelPart p i)).ncard = 2 * (G.labelCut p).ncard := by
    simp_rw [ncard_edgeCut, ncard_labelCut, ← filter_filter, card_filter _ (filter _ univ)]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he ↦ ?_
    rw [← card_filter, ← Sym2.card_toFinset_of_not_isDiag _ (mem_filter.mp he).2]
    congr 1
    ext i
    simp
  have hverts : ∑ i, (labelPart p i).ncard = V(G).ncard := by
    simp_rw [ncard_labelPart, ← card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := p)
      fun _ _ ↦ mem_coe.mpr (mem_univ _)]
    rw [card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  simp_rw [labelLoad, sum_add_distrib, ← mul_sum, hedges, hverts]
  ring

/-! ### The merged labelling -/

/-- Relabelling along a map `f` gives each label at most the sum of the loads of the labels merged
into it. -/
theorem labelLoad_comp_le [Finite E(G)] [Fintype ι] [DecidableEq κ] (Q : ℕ)
    (p : V(G) → ι) (f : ι → κ) (a : κ) :
    G.labelLoad Q (f ∘ p) a ≤ ∑ i with f i = a, G.labelLoad Q p i := by
  classical
  have := Fintype.ofFinite E(G)
  have hedges : (G.edgeCut (labelPart (f ∘ p) a)).ncard ≤
      ∑ i with f i = a, (G.edgeCut (labelPart p i)).ncard := by
    simp_rw [ncard_edgeCut]
    refine (card_le_card fun e he ↦ ?_).trans card_biUnion_le
    simp only [mem_filter, mem_univ, true_and, ← Sym2.map_map, Sym2.mem_map, mem_biUnion] at he ⊢
    obtain ⟨hdiag, i, hi, rfl⟩ := he
    exact ⟨i, rfl, fun h ↦ hdiag h.map, hi⟩
  have hverts : (labelPart (f ∘ p) a).ncard ≤ ∑ i with f i = a, (labelPart p i).ncard := by
    have hunion : labelPart (f ∘ p) a = ⋃ i ∈ ({i | f i = a} : Finset ι), labelPart p i := by
      simp [labelPart_comp]
    rw [hunion]
    exact set_ncard_biUnion_le _ _
  simp_rw [labelLoad, sum_add_distrib, ← mul_sum]
  gcongr

namespace IsMergingRound

/-- The labels merged into a centre `i` have total load at most `C + 1` times the load of `i`. -/
theorem sum_labelLoad_le [Finite E(G)] [Fintype ι] [DecidableEq ι]
    (hf : G.IsMergingRound C Q p f) (hi : f i = i) :
    ∑ j with f j = i, G.labelLoad Q p j ≤ (C + 1) * G.labelLoad Q p i := by
  classical
  have := Fintype.ofFinite E(G)
  have hmem : i ∈ ({j | f j = i} : Finset ι) := by simpa using hi
  have hdeg : ∑ j ∈ ({j | f j = i} : Finset ι).erase i,
      (G.edgesBetween (labelPart p j) (labelPart p i)).ncard ≤
        (G.edgeCut (labelPart p i)).ncard := by
    simp_rw [ncard_edgesBetween, ncard_edgeCut]
    rw [← card_biUnion]
    · refine card_le_card fun e he ↦ ?_
      simp only [mem_biUnion, mem_erase, mem_filter, mem_univ, true_and] at he ⊢
      obtain ⟨j, ⟨hj, -⟩, he⟩ := he
      simp [he, hj]
    · intro j _ j' _ hne
      refine disjoint_left.mpr fun e he he' ↦ hne ?_
      simp only [mem_filter, mem_univ, true_and] at he he'
      grind [Sym2.eq_iff]
  calc ∑ j with f j = i, G.labelLoad Q p j
      = G.labelLoad Q p i + ∑ j ∈ ({j | f j = i} : Finset ι).erase i, G.labelLoad Q p j :=
        (add_sum_erase _ _ hmem).symm
    _ ≤ G.labelLoad Q p i + ∑ j ∈ ({j | f j = i} : Finset ι).erase i,
          C * Q * (G.edgesBetween (labelPart p j) (labelPart p i)).ncard := by
        gcongr with j hj
        obtain ⟨hji, hj⟩ := mem_erase.mp hj
        obtain rfl := (mem_filter.mp hj).2
        exact (hf.labelLoad_lt j hji.symm).le
    _ ≤ G.labelLoad Q p i + C * (Q * (G.edgeCut (labelPart p i)).ncard) := by
        rw [← mul_sum, mul_assoc]
        gcongr
    _ ≤ (C + 1) * G.labelLoad Q p i := by
        rw [labelLoad]
        nlinarith [Nat.zero_le (C * (labelPart p i).ncard)]

/-- Merging along a merging round multiplies a bound on the loads by at most `C + 1`. -/
theorem labelLoad_comp_le_mul [Finite E(G)] [Finite ι]
    (hf : G.IsMergingRound C Q p f) (hM : ∀ i, G.labelLoad Q p i ≤ M) (i : ι) :
    G.labelLoad Q (f ∘ p) i ≤ (C + 1) * M := by
  classical
  have := Fintype.ofFinite ι
  refine (labelLoad_comp_le Q p f i).trans ?_
  by_cases hi : f i = i
  · exact (hf.sum_labelLoad_le hi).trans (by gcongr; exact hM i)
  · rw [filter_eq_empty_iff.mpr fun j _ (hj : f j = i) ↦ hi (hj ▸ hf.map_map j)]
    simp

/-- The edges joining a label that is not a centre to its centre are no longer cut after the
merging round, and these sets of edges are disjoint for distinct labels. -/
theorem ncard_labelCut_comp_add_sum_le [Finite E(G)] [Fintype ι] [DecidableEq ι]
    (hf : G.IsMergingRound C Q p f) :
    (G.labelCut (f ∘ p)).ncard +
      ∑ i with f i ≠ i, (G.edgesBetween (labelPart p i) (labelPart p (f i))).ncard ≤
        (G.labelCut p).ncard := by
  classical
  have := Fintype.ofFinite E(G)
  simp_rw [ncard_labelCut, ncard_edgesBetween, ← Sym2.map_map]
  rw [← card_biUnion, ← card_union_of_disjoint]
  · refine card_le_card fun e he ↦ ?_
    simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and] at he ⊢
    obtain he | ⟨i, hi, he⟩ := he
    · exact fun h ↦ he h.map
    · simpa [he] using Ne.symm hi
  · refine disjoint_left.mpr fun e he he' ↦ ?_
    simp only [mem_biUnion, mem_filter, mem_univ, true_and] at he he'
    obtain ⟨i, -, he'⟩ := he'
    simp [he', hf.map_map i] at he
  · intro i hi j hj hne
    refine disjoint_left.mpr fun e he he' ↦ hne ?_
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_filter] at hi hj he he'
    have := hf.map_map
    grind [Sym2.eq_iff]

end IsMergingRound

/-! ### Progress -/

/-- A label with positive load has a nonempty part. -/
theorem mem_range_of_labelLoad_pos (h : 0 < G.labelLoad Q p i) : i ∈ Set.range p := by
  by_contra hi
  have hempty : labelPart p i = ∅ := by
    rwa [← Set.not_nonempty_iff_eq_empty, labelPart_nonempty_iff]
  have hcut : G.edgeCut ∅ = ∅ := by simp [Set.eq_empty_iff_forall_notMem, mem_edgeCut_iff]
  simp [labelLoad, hempty, hcut] at h

namespace IsMergingRound

/-- For `t` a natural number, the pairs of centres joined by more than `t / (C * Q)` edges are
edges of the quotient graph between labels of load more than `t`. -/
private theorem card_centres_le [Fintype E(G)] [Fintype ι] [DecidableEq ι]
    (hf : G.IsMergingRound C Q p f) (hp : G.IsSparseLabelling p c k) (t : ℕ) :
    (#{z : Sym2 ι | (¬ z.IsDiag ∧ ∀ i ∈ z, f i = i) ∧
      t < C * Q * #{e : E(G) | (G.edgeEnds e).map p = z}} : ℝ) ≤
        c * (#{i | t < G.labelLoad Q p i} + k) := by
  have hrange : (({i | t < G.labelLoad Q p i} : Finset ι) : Set ι) ∩ Set.range p =
      ({i | t < G.labelLoad Q p i} : Finset ι) := Set.inter_eq_left.mpr fun i hi ↦
    mem_range_of_labelLoad_pos (t.zero_le.trans_lt (by simpa using hi))
  have h := isSparseLabelling_iff.mp hp {i | t < G.labelLoad Q p i}
  rw [hrange, Set.ncard_coe_finset] at h
  refine le_trans (mod_cast ?_) h
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun z hz ↦ ?_) (Set.toFinite _)
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
  obtain ⟨⟨hz, hcentre⟩, ht⟩ := hz
  refine ⟨mem_edgeSet_map_toSimpleGraph.mpr ⟨hz, ?_⟩, ?_⟩
  · have hpos : 0 < #{e : E(G) | (G.edgeEnds e).map p = z} :=
      Nat.pos_of_ne_zero fun h ↦ by rw [h] at ht; simp at ht
    obtain ⟨e, he⟩ := card_pos.mp hpos
    exact ⟨e, (mem_filter.mp he).2⟩
  · induction z with
    | mk i j =>
      have hij : i ≠ j := by simpa using hz
      have hi := hcentre i (by simp)
      have hj := hcentre j (by simp)
      have h₁ := hf.le_labelLoad i j hij hi hj
      have h₂ := hf.le_labelLoad j i hij.symm hj hi
      rw [ncard_edgesBetween] at h₁ h₂
      rw [Sym2.eq_swap (a := j)] at h₂
      simpa using ⟨ht.trans_le h₁, ht.trans_le h₂⟩

/-- **The centres are sparsely joined.** Let the loads of a `(c, k)`-sparse labelling be at most
`M`. The edges joining the parts of distinct centres of a merging round are the cut edges that
leave no part of another label, and `C * Q` times their number is at most `c` times the total load
plus `c * M * k`. -/
theorem mul_ncard_labelCut_sdiff_le [Finite V(G)] [Finite E(G)] [Finite ι]
    (hf : G.IsMergingRound C Q p f) (hM : ∀ i, G.labelLoad Q p i ≤ M)
    (hp : G.IsSparseLabelling p c k) :
    (C * (Q * (G.labelCut p \ ⋃ i ∈ {i | f i ≠ i}, G.edgeCut (labelPart p i)).ncard) : ℝ) ≤
      c * (2 * (Q * (G.labelCut p).ncard) + V(G).ncard + M * k) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite E(G)
  set P : Finset (Sym2 ι) := {z | ¬ z.IsDiag ∧ ∀ i ∈ z, f i = i} with hP
  have hset : G.labelCut p \ ⋃ i ∈ {i | f i ≠ i}, G.edgeCut (labelPart p i) =
      Subtype.val '' {e : E(G) | (G.edgeEnds e).map p ∈ P} := by
    ext e
    simp only [labelCut_eq_image, edgeCut_labelPart, hP, Set.mem_sdiff, Set.mem_iUnion,
      Set.mem_image, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
    grind
  have hcount : (G.labelCut p \ ⋃ i ∈ {i | f i ≠ i}, G.edgeCut (labelPart p i)).ncard =
      ∑ z ∈ P, #{e : E(G) | (G.edgeEnds e).map p = z} := by
    rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective, ← coe_filter_univ,
      Set.ncard_coe_finset, card_eq_sum_card_fiberwise (f := fun e ↦ (G.edgeEnds e).map p)
        (t := P) fun e he ↦ by simpa using he]
    refine sum_congr rfl fun z hz ↦ ?_
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h ↦ h ▸ hz
  have hle : ∀ z ∈ P, C * Q * #{e : E(G) | (G.edgeEnds e).map p = z} ≤ M := fun z hz ↦ by
    induction z with
    | mk i j =>
      simp only [hP, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff] at hz
      have h := hf.le_labelLoad i j hz.1 (hz.2 i (by simp)) (hz.2 j (by simp))
      rw [ncard_edgesBetween] at h
      exact h.trans (hM i)
  have hloads := sum_range_card_filter_lt univ (G.labelLoad Q p) fun i _ ↦ hM i
  rw [sum_labelLoad] at hloads
  calc (C * (Q * (G.labelCut p \ ⋃ i ∈ {i | f i ≠ i}, G.edgeCut (labelPart p i)).ncard) : ℝ)
      = ((∑ z ∈ P, C * Q * #{e : E(G) | (G.edgeEnds e).map p = z} : ℕ) : ℝ) := by
        rw [hcount, ← mul_sum]
        push_cast
        ring
    _ = ∑ t ∈ range M, (#{z ∈ P | t < C * Q * #{e : E(G) | (G.edgeEnds e).map p = z}} : ℝ) := by
        rw [← sum_range_card_filter_lt P _ hle]
        push_cast
        rfl
    _ ≤ ∑ t ∈ range M, c * (#{i | t < G.labelLoad Q p i} + k) := by
        refine sum_le_sum fun t _ ↦ ?_
        rw [hP, filter_filter]
        exact hf.card_centres_le hp t
    _ = c * (2 * (Q * (G.labelCut p).ncard) + V(G).ncard + M * k) := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        congr 2
        exact_mod_cast hloads

/-- **Progress of a merging round.** Let the loads of a `(c, k)`-sparse labelling be at most `M`,
let `x` be `Q` times its number of cut edges and `y` the same quantity after a merging round with
constants `C` and `Q`. Then `C² y ≤ (C² - C + 2 c) x + c (n + M k)`, where `n` is the number of
vertices. This bounds `y` by a proper fraction of `x`, up to an additive error, when `C > 2 c`. -/
theorem sq_mul_ncard_labelCut_comp_le [Finite V(G)] [Finite E(G)] [Finite ι]
    (hf : G.IsMergingRound C Q p f) (hM : ∀ i, G.labelLoad Q p i ≤ M)
    (hp : G.IsSparseLabelling p c k) :
    (C ^ 2 * (Q * (G.labelCut (f ∘ p)).ncard) : ℝ) ≤
      (C ^ 2 - C + 2 * c) * (Q * (G.labelCut p).ncard) + c * (V(G).ncard + M * k) := by
  classical
  have := Fintype.ofFinite ι
  set U : Set E := ⋃ i ∈ {i | f i ≠ i}, G.edgeCut (labelPart p i) with hU
  have hUcard : U.ncard ≤ ∑ i with f i ≠ i, (G.edgeCut (labelPart p i)).ncard := by
    have : U = ⋃ i ∈ ({i | f i ≠ i} : Finset ι), G.edgeCut (labelPart p i) := by simp [hU]
    rw [this]
    exact set_ncard_biUnion_le _ _
  have hcut : (G.labelCut p).ncard ≤ (G.labelCut p \ U).ncard + U.ncard :=
    Set.ncard_le_ncard_sdiff_add_ncard _ _ (E(G).toFinite.subset <| by
      simpa [hU] using fun i _ ↦ G.edgeCut_subset_edgeSet)
  have hQU : Q * U.ncard ≤
      C * (Q * ∑ i with f i ≠ i, (G.edgesBetween (labelPart p i) (labelPart p (f i))).ncard) :=
    calc Q * U.ncard ≤ ∑ i with f i ≠ i, Q * (G.edgeCut (labelPart p i)).ncard := by
          rw [← mul_sum]; gcongr
      _ ≤ ∑ i with f i ≠ i,
          C * Q * (G.edgesBetween (labelPart p i) (labelPart p (f i))).ncard :=
          sum_le_sum fun i hi ↦ (Nat.le_add_right _ _).trans
            (hf.labelLoad_lt i (mem_filter.mp hi).2).le
      _ = _ := by rw [← mul_sum, mul_assoc]
  have hmerge := hf.ncard_labelCut_comp_add_sum_le
  set z := ∑ i with f i ≠ i, (G.edgesBetween (labelPart p i) (labelPart p (f i))).ncard
  have hx : (Q * (G.labelCut p).ncard : ℝ) ≤ Q * (G.labelCut p \ U).ncard + C * (Q * z) := by
    exact_mod_cast (Nat.mul_le_mul_left Q hcut).trans (by rw [mul_add]; gcongr)
  have hz : (Q * (G.labelCut (f ∘ p)).ncard + Q * z : ℝ) ≤ Q * (G.labelCut p).ncard := by
    exact_mod_cast (mul_add Q _ z).symm.trans_le (Nat.mul_le_mul_left Q hmerge)
  have hC : (0 : ℝ) ≤ C := C.cast_nonneg
  have h₁ := mul_le_mul_of_nonneg_left hx hC
  have h₂ := mul_le_mul_of_nonneg_left hz (sq_nonneg (C : ℝ))
  have h₃ := hf.mul_ncard_labelCut_sdiff_le hM hp
  linarith

end IsMergingRound

end Graph
