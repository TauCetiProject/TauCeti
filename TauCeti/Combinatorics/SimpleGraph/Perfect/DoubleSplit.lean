/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Double split graphs

A double split graph consists of a matching on the left and the complement of a matching
on the right. Between each left pair and each right pair there is a perfect matching.
These graphs form one of the basic classes in the decomposition theorem for Berge graphs.

* `TauCeti.doubleSplitGraph` encodes the choices of cross edges by a Boolean matrix.
  Its complement exchanges the sides and negates the transposed matrix.
* `TauCeti.isPerfect_doubleSplitGraph` proves perfection even for arbitrary index types.
  On a finite induced subgraph, start with one colour per represented right pair.
  A left vertex can use the colour of any pair in which its neighbour is absent.
  When there is at least one represented right pair and a left vertex sees them all,
  it extends a transversal clique. Splitting one right pair across two colours then
  suffices. With no right vertices the induced graph is bipartite.
* `SimpleGraph.IsDoubleSplit` is the isomorphism-invariant class with at least two
  and finitely many pairs on each side.

## References

* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
  Annals of Mathematics 164 (2006), 51–229, pp. 52–53.
-/

open SimpleGraph Sum

namespace TauCeti

variable {ι κ : Type*} (ε : ι → κ → Bool)

/-- The double split graph with left pairs indexed by `ι` and right pairs indexed by `κ`.
Between pairs `i` and `j`, equal bits are matched if `ε i j` is false and opposite bits
are matched if it is true. -/
public def doubleSplitGraph : SimpleGraph ((ι × Bool) ⊕ (κ × Bool)) where
  Adj
    | inl (i, a), inl (i', b) => i = i' ∧ a ≠ b
    | inr (j, _), inr (j', _) => j ≠ j'
    | inl (i, a), inr (j, b) => (a ^^ ε i j) = b
    | inr (j, b), inl (i, a) => (a ^^ ε i j) = b
  symm := by
    constructor
    rintro (⟨i, a⟩ | ⟨j, b⟩) (⟨k, c⟩ | ⟨l, d⟩) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact Ne.symm h
  loopless := by
    constructor
    rintro (⟨i, a⟩ | ⟨j, b⟩) h
    · exact h.2 rfl
    · exact h rfl

@[simp]
public theorem doubleSplitGraph_adj_inl_inl {x y : ι × Bool} :
    (doubleSplitGraph ε).Adj (inl x) (inl y) ↔ x.1 = y.1 ∧ x.2 ≠ y.2 :=
  Iff.rfl

@[simp]
public theorem doubleSplitGraph_adj_inr_inr {x y : κ × Bool} :
    (doubleSplitGraph ε).Adj (inr x) (inr y) ↔ x.1 ≠ y.1 :=
  Iff.rfl

@[simp]
public theorem doubleSplitGraph_adj_inl_inr {x : ι × Bool} {y : κ × Bool} :
    (doubleSplitGraph ε).Adj (inl x) (inr y) ↔ (x.2 ^^ ε x.1 y.1) = y.2 :=
  Iff.rfl

@[simp]
public theorem doubleSplitGraph_adj_inr_inl {x : ι × Bool} {y : κ × Bool} :
    (doubleSplitGraph ε).Adj (inr y) (inl x) ↔ (x.2 ^^ ε x.1 y.1) = y.2 :=
  Iff.rfl

/-- Exchanging the sides identifies the complement with the double split graph of the
negated transpose. -/
public def doubleSplitGraphComplIso :
    (doubleSplitGraph ε)ᶜ ≃g doubleSplitGraph (fun j i ↦ !ε i j) where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    rintro (⟨i, a⟩ | ⟨j, b⟩) (⟨k, c⟩ | ⟨l, d⟩)
    · simp [compl_adj]
      grind
    · cases a <;> cases d <;> cases h : ε i l <;> simp [compl_adj, h, Bool.xor]
    · cases b <;> cases c <;> cases h : ε k j <;> simp [compl_adj, h, Bool.xor]
    · simp [compl_adj]
      grind

@[simp]
public theorem doubleSplitGraphComplIso_apply (x : (ι × Bool) ⊕ (κ × Bool)) :
    doubleSplitGraphComplIso ε x = x.swap :=
  (rfl)

@[simp]
public theorem doubleSplitGraphComplIso_symm_apply (x : (κ × Bool) ⊕ (ι × Bool)) :
    (doubleSplitGraphComplIso ε).symm x = x.swap :=
  (rfl)

variable (s : Set ((ι × Bool) ⊕ (κ × Bool)))

/-- The indices of right pairs with at least one vertex in the induced subgraph. -/
private def rightIndices : Set κ := {j | ∃ b, inr (j, b) ∈ s}

private theorem isBipartite_induce_of_no_right (h : IsEmpty (rightIndices s)) :
    ((doubleSplitGraph ε).induce s).IsBipartite := by
  let c : s → Bool := fun x ↦ Sum.elim Prod.snd Prod.snd x.val
  have hl : ∀ j b, inr (j, b) ∉ s := fun j b hb ↦ h.false ⟨j, b, hb⟩
  have hc : ((doubleSplitGraph ε).induce s).Coloring Bool := by
    apply Coloring.mk c
    rintro ⟨⟨i, a⟩ | ⟨j, a⟩, hx⟩ ⟨⟨k, b⟩ | ⟨l, b⟩, hy⟩ hadj
    · exact ((doubleSplitGraph_adj_inl_inl ε).mp (induce_adj.mp hadj)).2
    · exact (hl l b hy).elim
    · exact (hl j a hx).elim
    · exact (hl j a hx).elim
  simpa using hc.colorable

/-- If every left vertex misses its neighbour in some represented right pair, use the
index of such a pair as its colour. The two ends of a left edge cannot miss the same pair. -/
private theorem exists_coloring_of_missing
    (h : ∀ i a, inl (i, a) ∈ s → ∃ j : rightIndices s, inr (j.val, a ^^ ε i j) ∉ s) :
    Nonempty (((doubleSplitGraph ε).induce s).Coloring (rightIndices s)) := by
  choose f hf using h
  let c : s → rightIndices s
    | ⟨inl (i, a), hx⟩ => f i a hx
    | ⟨inr (j, b), hx⟩ => ⟨j, b, hx⟩
  have hcross (i : ι) (a : Bool) (hx : inl (i, a) ∈ s)
      (j : κ) (b : Bool) (hy : inr (j, b) ∈ s) (hab : (a ^^ ε i j) = b) :
      f i a hx ≠ ⟨j, b, hy⟩ := by
    intro he
    have hm := hf i a hx
    rw [he] at hm
    exact hm (hab.symm ▸ hy)
  refine ⟨Coloring.mk c ?_⟩
  rintro ⟨⟨i, a⟩ | ⟨j, a⟩, hx⟩ ⟨⟨k, b⟩ | ⟨l, b⟩, hy⟩ hadj
  all_goals simp only [induce_adj, doubleSplitGraph_adj_inl_inl, doubleSplitGraph_adj_inr_inr,
    doubleSplitGraph_adj_inl_inr, doubleSplitGraph_adj_inr_inl] at hadj
  · obtain ⟨rfl, hab⟩ := hadj
    dsimp [c]
    intro he
    have ha := hf i a hx
    rw [he] at ha
    have := hf i b hy
    obtain ⟨t, ht⟩ := (f i b hy).property
    have hne : (a ^^ ε i (f i b hy)) ≠ (b ^^ ε i (f i b hy)) :=
      mt Bool.xor_left_inj.mp hab
    grind
  · exact hcross i a hx l b hy hadj
  · exact (hcross k b hy j a hx hadj).symm
  · exact fun he ↦ hadj (congrArg Subtype.val he)

/-- Split a chosen right colour into two colours. A left vertex takes the colour of the
endpoint it misses, whether or not that endpoint belongs to the induced subgraph. -/
private theorem exists_coloring_option (j₀ : rightIndices s) :
    Nonempty (((doubleSplitGraph ε).induce s).Coloring (Option (rightIndices s))) := by
  classical
  let c : s → Option (rightIndices s)
    | ⟨inl (i, a), _⟩ => if a ^^ ε i j₀ then some j₀ else none
    | ⟨inr (j, b), hx⟩ => if j = j₀.val ∧ b then none else some ⟨j, b, hx⟩
  refine ⟨Coloring.mk c ?_⟩
  rintro ⟨⟨i, a⟩ | ⟨j, a⟩, hx⟩ ⟨⟨k, b⟩ | ⟨l, b⟩, hy⟩ hadj
  all_goals
    simp only [induce_adj, doubleSplitGraph_adj_inl_inl, doubleSplitGraph_adj_inr_inr,
      doubleSplitGraph_adj_inl_inr, doubleSplitGraph_adj_inr_inl] at hadj
    dsimp [c]
  · obtain ⟨rfl, hab⟩ := hadj
    have hne : (a ^^ ε i j₀) ≠ (b ^^ ε i j₀) := mt Bool.xor_left_inj.mp hab
    grind
  all_goals grind

/-- Every double split construction is perfect, including the cases with fewer than
two pairs on either side. -/
public theorem isPerfect_doubleSplitGraph : (doubleSplitGraph ε).IsPerfect := by
  classical
  refine isPerfect_iff_forall_colorable.mpr fun t ↦ ?_
  let S := (t : Set ((ι × Bool) ⊕ (κ × Bool)))
  cases isEmpty_or_nonempty (rightIndices S) with
  | inl h => exact (isBipartite_induce_of_no_right ε S h).isPerfect.colorable_cliqueNum
  | inr h =>
    -- A colouring and a clique indexed by the same type certify optimality.
    have optimal {α : Type _} (c : ((doubleSplitGraph ε).induce S).Coloring α)
        (f : completeGraph α →g (doubleSplitGraph ε).induce S) :
        ((doubleSplitGraph ε).induce S).Colorable ((doubleSplitGraph ε).induce S).cliqueNum := by
      have := Finite.of_injective f (Hom.injective_of_top_hom f)
      have := Fintype.ofFinite α
      rw [cliqueNum_eq_of_hom_of_hom c f, completeGraph_eq_top, cliqueNum_top,
        Nat.card_eq_fintype_card]
      exact c.colorable
    by_cases hm : ∀ i a, inl (i, a) ∈ S →
        ∃ j : rightIndices S, inr (j.val, a ^^ ε i j) ∉ S
    · -- Any transversal of the represented pairs is a clique.
      obtain ⟨c⟩ := exists_coloring_of_missing ε S hm
      choose b hb using fun j : rightIndices S ↦ j.property
      refine optimal c ⟨fun j ↦ ⟨inr (j.val, b j), hb j⟩, ?_⟩
      intro j k hjk
      exact induce_adj.mpr ((doubleSplitGraph_adj_inr_inr ε).mpr
        (mt Subtype.ext ((top_adj j k).mp hjk)))
    · -- The neighbours of a full left vertex form a transversal that it extends.
      push Not at hm
      obtain ⟨i, a, hx, hfull⟩ := hm
      obtain ⟨j₀⟩ := h
      obtain ⟨c⟩ := exists_coloring_option ε S j₀
      let f : Option (rightIndices S) → S
        | none => ⟨inl (i, a), hx⟩
        | some j => ⟨inr (j.val, a ^^ ε i j), hfull j⟩
      refine optimal c ⟨f, ?_⟩
      rintro (_ | j) (_ | k) hjk <;>
        simp_all [completeGraph_eq_top, f, Subtype.val_inj]

end TauCeti

namespace SimpleGraph

open TauCeti

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A double split graph is isomorphic to a double split construction with at least
two left pairs and at least two right pairs. -/
public def IsDoubleSplit (G : SimpleGraph V) : Prop :=
  ∃ (m n : ℕ) (ε : Fin m → Fin n → Bool), 2 ≤ m ∧ 2 ≤ n ∧ Nonempty (G ≃g doubleSplitGraph ε)

public theorem isDoubleSplit_def :
    G.IsDoubleSplit ↔ ∃ (m n : ℕ) (ε : Fin m → Fin n → Bool),
      2 ≤ m ∧ 2 ≤ n ∧ Nonempty (G ≃g doubleSplitGraph ε) :=
  Iff.rfl

/-- The construction belongs to the double split class when each side has at least two pairs. -/
public theorem _root_.TauCeti.isDoubleSplit_doubleSplitGraph {m n : ℕ} (ε : Fin m → Fin n → Bool)
    (hm : 2 ≤ m) (hn : 2 ≤ n) : (doubleSplitGraph ε).IsDoubleSplit :=
  ⟨m, n, ε, hm, hn, ⟨Iso.refl⟩⟩

/-- Being a double split graph is invariant under isomorphism. -/
public theorem Iso.isDoubleSplit_iff (e : G ≃g H) : G.IsDoubleSplit ↔ H.IsDoubleSplit := by
  constructor
  · rintro ⟨m, n, ε, hm, hn, ⟨f⟩⟩
    exact ⟨m, n, ε, hm, hn, ⟨e.symm.trans f⟩⟩
  · rintro ⟨m, n, ε, hm, hn, ⟨f⟩⟩
    exact ⟨m, n, ε, hm, hn, ⟨e.trans f⟩⟩

/-- The complement of a double split graph is double split. -/
public theorem IsDoubleSplit.compl (hG : G.IsDoubleSplit) : Gᶜ.IsDoubleSplit := by
  obtain ⟨m, n, ε, hm, hn, ⟨e⟩⟩ := hG
  exact (Iso.isDoubleSplit_iff (e.compl.trans (doubleSplitGraphComplIso ε))).mpr
    (isDoubleSplit_doubleSplitGraph _ hn hm)

@[simp]
public theorem isDoubleSplit_compl_iff : Gᶜ.IsDoubleSplit ↔ G.IsDoubleSplit :=
  ⟨fun h ↦ by simpa using h.compl, IsDoubleSplit.compl⟩

/-- Every double split graph is perfect. -/
public theorem IsDoubleSplit.isPerfect (hG : G.IsDoubleSplit) : G.IsPerfect := by
  obtain ⟨m, n, ε, _, _, ⟨e⟩⟩ := hG
  exact e.isPerfect_iff.mpr (isPerfect_doubleSplitGraph ε)

end SimpleGraph
