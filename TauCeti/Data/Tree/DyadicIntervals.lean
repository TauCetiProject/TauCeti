/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Tree.Basic
public import TauCeti.Data.List.DyadicSubdivision
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary trees and dyadic subdivisions

Bisection at each internal node assigns a closed interval to each leaf. Starting at
`[0, 1]`, the resulting list `BinaryTree.dyadicIntervals` identifies unlabelled binary
trees with ordered subdivisions into standard dyadic intervals.

This is the subdivision model used in tree pair diagrams for Thompson's group F
(see S. Cleary, *Thompson's group*, in Clay and Margalit, *Office Hours with a Geometric
Group Theorist*, §16.2). The endpoints of a single tree can accommodate any finite set
of dyadic breakpoints in the unit interval.
-/

public section

open Real Set

namespace BinaryTree

variable {α : Type*} {a b : ℝ}

/-- The endpoint pairs of the leaf intervals, in left-to-right order, with root `[a, b]`.
Each internal node splits its interval into two equal halves. -/
noncomputable def leafIntervals : BinaryTree α → ℝ → ℝ → List (ℝ × ℝ)
  | nil, a, b => [(a, b)]
  | node _ S T, a, b =>
    S.leafIntervals a ((a + b) / 2) ++ T.leafIntervals ((a + b) / 2) b

@[simp]
theorem leafIntervals_nil (a b : ℝ) : (nil : BinaryTree α).leafIntervals a b = [(a, b)] := by
  rw [leafIntervals]

@[simp]
theorem leafIntervals_node (v : α) (S T : BinaryTree α) (a b : ℝ) :
    (node v S T).leafIntervals a b =
      S.leafIntervals a ((a + b) / 2) ++ T.leafIntervals ((a + b) / 2) b := by
  rw [leafIntervals]

@[simp]
theorem length_leafIntervals (T : BinaryTree α) (a b : ℝ) :
    (T.leafIntervals a b).length = T.numLeaves := by
  induction T generalizing a b <;> simp [*]

/-- Repeated bisection of a standard interval gives an ordered dyadic subdivision. -/
theorem isDyadicSubdivision_leafIntervals (T : BinaryTree α) (hab : IsDyadicInterval a b) :
    (T.leafIntervals a b).IsDyadicSubdivision a b := by
  induction T generalizing a b with
  | nil => simp [hab]
  | node v S T ihS ihT =>
    rw [leafIntervals_node]
    exact (ihS hab.halves.1).append (ihT hab.halves.2)

/-- The leaf intervals of a binary tree rooted at the unit interval. -/
noncomputable def dyadicIntervals (T : BinaryTree α) : List (ℝ × ℝ) :=
  T.leafIntervals 0 1

theorem dyadicIntervals_def (T : BinaryTree α) : T.dyadicIntervals = T.leafIntervals 0 1 :=
  (rfl)

@[simp]
theorem dyadicIntervals_nil : (nil : BinaryTree α).dyadicIntervals = [(0, 1)] := by
  rw [dyadicIntervals_def, leafIntervals_nil]

@[simp]
theorem dyadicIntervals_node (v : α) (S T : BinaryTree α) :
    (node v S T).dyadicIntervals = S.leafIntervals 0 (1 / 2) ++ T.leafIntervals (1 / 2) 1 := by
  simp [dyadicIntervals_def]

@[simp]
theorem length_dyadicIntervals (T : BinaryTree α) : T.dyadicIntervals.length = T.numLeaves := by
  rw [dyadicIntervals_def, length_leafIntervals]

/-- The leaves subdivide the unit interval into consecutive standard dyadic intervals. -/
@[simp]
theorem isDyadicSubdivision_dyadicIntervals (T : BinaryTree α) :
    T.dyadicIntervals.IsDyadicSubdivision 0 1 := by
  rw [dyadicIntervals_def]
  exact T.isDyadicSubdivision_leafIntervals isDyadicInterval_zero_one

/-- For each depth there is a tree with all leaf intervals of the corresponding length. -/
theorem exists_forall_mem_dyadicIntervals_sub_eq_one_div_two_pow (n : ℕ) :
    ∃ T : BinaryTree Unit, ∀ I ∈ T.dyadicIntervals, I.2 - I.1 = 1 / 2 ^ n := by
  suffices ∃ T : BinaryTree Unit, ∀ a b : ℝ, ∀ I ∈ T.leafIntervals a b,
      I.2 - I.1 = (b - a) / 2 ^ n by
    obtain ⟨T, hT⟩ := this
    exact ⟨T, by simpa [dyadicIntervals_def] using hT 0 1⟩
  induction n with
  | zero => exact ⟨nil, by simp⟩
  | succ n ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T △ T, fun a b I hI => ?_⟩
    rw [leafIntervals_node, List.mem_append] at hI
    rcases hI with hi | hi <;> rw [hT _ _ _ hi, pow_succ] <;> ring

end BinaryTree

open BinaryTree

namespace List.IsDyadicSubdivision

variable {a b : ℝ} {L : List (ℝ × ℝ)}

/-- Every subdivision of a standard dyadic interval into standard intervals comes from
a unique unlabelled binary tree with that root interval. -/
theorem existsUnique_leafIntervals_eq (h : L.IsDyadicSubdivision a b)
    (hab : IsDyadicInterval a b) :
    ∃! T : BinaryTree Unit, T.leafIntervals a b = L := by
  induction hn : L.length using Nat.strong_induction_on generalizing L a b with
  | _ n ih =>
    have hpos := List.length_pos_iff.mpr (h.lt_iff_ne_nil.mp hab.lt)
    by_cases hlen : 1 < L.length
    · obtain ⟨P, Q, rfl, hP, hQ⟩ := h.exists_eq_append_add_div_two hab hlen
      rw [List.length_append] at hn
      have hp := List.length_pos_iff.mpr (hP.lt_iff_ne_nil.mp hab.halves.1.lt)
      have hq := List.length_pos_iff.mpr (hQ.lt_iff_ne_nil.mp hab.halves.2.lt)
      obtain ⟨S, hS, uS⟩ := ih P.length (by omega) hP hab.halves.1 rfl
      obtain ⟨T, hT, uT⟩ := ih Q.length (by omega) hQ hab.halves.2 rfl
      refine ⟨S △ T, by simp only [leafIntervals_node, hS, hT], ?_⟩
      rintro (_ | ⟨v, U, V⟩) heq
      · rw [← heq, leafIntervals_nil] at hlen
        simp at hlen
      · rw [leafIntervals_node] at heq
        obtain ⟨hU, hV⟩ := (U.isDyadicSubdivision_leafIntervals hab.halves.1).append_inj hP heq
        rw [uS U hU, uT V hV]
    · obtain ⟨⟨c, d⟩, rfl⟩ := List.length_eq_one_iff.mp (show L.length = 1 by omega)
      simp only [isDyadicSubdivision_cons, isDyadicSubdivision_nil] at h
      obtain ⟨rfl, -, rfl⟩ := h
      refine ⟨BinaryTree.nil, leafIntervals_nil _ _, ?_⟩
      rintro (_ | ⟨v, S, T⟩) heq
      · rfl
      · have he := congrArg List.length heq
        simp only [length_leafIntervals, numLeaves_eq_numNodes_succ, numNodes,
          List.length_singleton] at he
        omega

/-- Every ordered dyadic subdivision of the unit interval comes from a unique unlabelled
binary tree. -/
theorem existsUnique_dyadicIntervals_eq (h : L.IsDyadicSubdivision 0 1) :
    ∃! T : BinaryTree Unit, T.dyadicIntervals = L := by
  simp only [dyadicIntervals_def]
  exact h.existsUnique_leafIntervals_eq isDyadicInterval_zero_one

end List.IsDyadicSubdivision

/-- Unlabelled binary trees are determined by their dyadic subdivisions. -/
theorem BinaryTree.dyadicIntervals_injective :
    Function.Injective (dyadicIntervals (α := Unit)) := by
  intro S T heq
  exact T.isDyadicSubdivision_dyadicIntervals.existsUnique_dyadicIntervals_eq.unique heq rfl

/-- Any finite set of dyadic points in the unit interval occurs among the endpoints of
one binary tree, including either boundary point if requested. -/
theorem Set.Finite.exists_forall_mem_exists_mem_dyadicIntervals_eq_fst_or_eq_snd
    {s : Set ℝ} (hs : s.Finite)
    (hsub : s ⊆ Icc 0 1) (hd : ∀ x ∈ s, x.IsDyadic) :
    ∃ T : BinaryTree Unit, ∀ x ∈ s, ∃ I ∈ T.dyadicIntervals, x = I.1 ∨ x = I.2 := by
  have := hs.to_subtype
  choose k n hn using fun x : s => isDyadic_iff.mp (hd x x.property)
  obtain ⟨N, hN⟩ := _root_.Finite.exists_le n
  obtain ⟨T, hT⟩ := exists_forall_mem_dyadicIntervals_sub_eq_one_div_two_pow N
  refine ⟨T, fun x hx => ?_⟩
  have h := T.isDyadicSubdivision_dyadicIntervals
  obtain ⟨I, hI, hl, hr⟩ := h.exists_mem_Icc zero_lt_one (hsub hx)
  have hlen : I.2 - I.1 ≤ 1 / 2 ^ n ⟨x, hx⟩ := by
    rw [hT I hI]
    exact one_div_pow_le_one_div_pow_of_le one_le_two (hN _)
  have hcut := (h.isDyadicInterval hI).le_div_two_pow_or_div_two_pow_le_of_sub_le hlen (k ⟨x, hx⟩)
  rw [← hn ⟨x, hx⟩] at hcut
  exact ⟨I, hI, hcut.symm.imp (le_antisymm · hl) (le_antisymm hr ·)⟩

/-! ### Examples

The two three-leaf trees in the diagram of the first generator of Thompson's group F
give distinct subdivisions. The interval from one quarter to three quarters has dyadic
endpoints but crosses the midpoint and so cannot be a leaf of either tree or any other.
-/

example : (nil △ (nil △ nil)).dyadicIntervals = [(0, 1 / 2), (1 / 2, 3 / 4), (3 / 4, 1)] := by
  norm_num

example : ((nil △ nil) △ nil).dyadicIntervals = [(0, 1 / 4), (1 / 4, 1 / 2), (1 / 2, 1)] := by
  norm_num

example (T : BinaryTree Unit) : T.dyadicIntervals ≠ [(0, 1 / 4), (1 / 4, 3 / 4), (3 / 4, 1)] := by
  intro heq
  have h := T.isDyadicSubdivision_dyadicIntervals
  rw [heq] at h
  have hI : IsDyadicInterval (1 / 4) (3 / 4) :=
    h.isDyadicInterval (I := (1 / 4, 3 / 4)) (by simp)
  have := isDyadicInterval_zero_one.le_add_div_two_or_add_div_two_le hI (by norm_num)
  norm_num at this
