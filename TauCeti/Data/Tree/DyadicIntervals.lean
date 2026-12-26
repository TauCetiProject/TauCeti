/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.Data.List.DyadicSubdivision
public import TauCeti.Data.Tree.Basic
public import TauCeti.Data.Tree.Perfect
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary trees and dyadic subdivisions

Bisection at each internal node assigns a closed interval to each leaf. Starting at
`[0, 1]`, the resulting list `BinaryTree.dyadicIntervals` identifies unlabelled binary
trees with ordered subdivisions into standard dyadic intervals.

These subdivisions are how pairs of binary trees describe the elements of Thompson's group `F`:
such an element maps the intervals of one tree affinely onto the intervals of the other. The
endpoints of a single tree can accommodate any finite set of dyadic breakpoints in the unit
interval: those of the perfect tree `BinaryTree.perfect n` do for every large enough height `n`.

## Main definitions

* `BinaryTree.leafIntervals T a b`: the intervals of the leaves of `T`, from left to right, when
  the root has the interval `[a, b]`.
* `BinaryTree.dyadicIntervals T`: the case of the unit interval.

## Main results

* `BinaryTree.isDyadicSubdivision_dyadicIntervals`: the intervals of a tree form a dyadic
  subdivision of `[0, 1]`.
* `BinaryTree.exists_eq_of_mem_dyadicIntervals`: every interval of a tree is
  `[a / 2 ^ n, (a + 1) / 2 ^ n]` with `a < 2 ^ n`.
* `BinaryTree.map_sub_dyadicIntervals`: the interval of a leaf of depth `d` has length `1 / 2 ^ d`.
* `BinaryTree.dyadicIntervals_injective`: a tree without labels is determined by its intervals.
* `List.IsDyadicSubdivision.existsUnique_leafIntervals_eq`,
  `List.IsDyadicSubdivision.existsUnique_dyadicIntervals_eq`,
  `List.isDyadicSubdivision_zero_one_iff`: every dyadic subdivision comes from a unique tree
  without labels.
* `BinaryTree.dyadicIntervals_perfect`: the intervals of the perfect tree of height `n`.
* `BinaryTree.eventually_forall_exists_mem_dyadicIntervals_perfect`,
  `Set.Finite.exists_forall_mem_exists_mem_dyadicIntervals_eq_fst_or_eq_snd`: every finite set of
  dyadic numbers in `[0, 1]` consists of endpoints of the intervals of a tree.

## References

* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, §2 (standard dyadic partitions and binary trees).
* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*), §16.2.
-/

public section

open Filter Real Set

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

/-- An affine map applied to the root interval is applied to every leaf interval. -/
theorem map_leafIntervals (T : BinaryTree α) (a b c d : ℝ) :
    (T.leafIntervals a b).map (Prod.map (fun x ↦ (x + c) / d) (fun x ↦ (x + c) / d)) =
      T.leafIntervals ((a + c) / d) ((b + c) / d) := by
  induction T generalizing a b with
  | nil => simp
  | node v S T ihS ihT =>
    rw [leafIntervals_node, leafIntervals_node, List.map_append, ihS, ihT,
      show ((a + b) / 2 + c) / d = ((a + c) / d + (b + c) / d) / 2 by ring]

/-- Repeated bisection of a standard interval gives an ordered dyadic subdivision. -/
theorem isDyadicSubdivision_leafIntervals (T : BinaryTree α) (hab : IsDyadicInterval a b) :
    (T.leafIntervals a b).IsDyadicSubdivision a b := by
  induction T generalizing a b with
  | nil => simp [hab]
  | node v S T ihS ihT =>
    rw [leafIntervals_node]
    exact (ihS hab.halves.1).append (ihT hab.halves.2)

/-- A binary tree whose nodes carry no information, such as a `BinaryTree Unit`, is determined
by its leaf intervals in a given standard dyadic interval. -/
theorem leafIntervals_injective [Subsingleton α] (hab : IsDyadicInterval a b) :
    Function.Injective fun T : BinaryTree α ↦ T.leafIntervals a b := by
  intro T T' h
  dsimp only at h
  induction T generalizing T' a b with
  | nil =>
    cases T' with
    | nil => rfl
    | node v U V =>
      have := congrArg List.length h
      simp only [length_leafIntervals, numLeaves] at this
      have := U.numLeaves_pos
      have := V.numLeaves_pos
      omega
  | node v S T ihS ihT =>
    cases T' with
    | nil =>
      have := congrArg List.length h
      simp only [length_leafIntervals, numLeaves] at this
      have := S.numLeaves_pos
      have := T.numLeaves_pos
      omega
    | node w U V =>
      rw [leafIntervals_node, leafIntervals_node] at h
      obtain ⟨hU, hV⟩ := (S.isDyadicSubdivision_leafIntervals hab.halves.1).append_inj
        (U.isDyadicSubdivision_leafIntervals hab.halves.1) h
      rw [Subsingleton.elim v w, ihS hab.halves.1 hU, ihT hab.halves.2 hV]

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

/-- The intervals of a node are the intervals of its left subtree, moved to `[0, 1 / 2]`, followed
by those of its right subtree, moved to `[1 / 2, 1]`. -/
theorem dyadicIntervals_node_eq_map (v : α) (S T : BinaryTree α) :
    (node v S T).dyadicIntervals = S.dyadicIntervals.map (Prod.map (· / 2) (· / 2)) ++
      T.dyadicIntervals.map (Prod.map (fun x ↦ (x + 1) / 2) (fun x ↦ (x + 1) / 2)) := by
  have hS := S.map_leafIntervals 0 1 0 2
  have hT := T.map_leafIntervals 0 1 1 2
  norm_num at hS hT
  rw [dyadicIntervals_node, dyadicIntervals_def, dyadicIntervals_def, hS, hT]

@[simp]
theorem length_dyadicIntervals (T : BinaryTree α) : T.dyadicIntervals.length = T.numLeaves := by
  rw [dyadicIntervals_def, length_leafIntervals]

/-- The leaves subdivide the unit interval into consecutive standard dyadic intervals. -/
@[simp]
theorem isDyadicSubdivision_dyadicIntervals (T : BinaryTree α) :
    T.dyadicIntervals.IsDyadicSubdivision 0 1 := by
  rw [dyadicIntervals_def]
  exact T.isDyadicSubdivision_leafIntervals isDyadicInterval_zero_one

/-- Every interval of a binary tree is a standard dyadic interval `[a / 2 ^ n, (a + 1) / 2 ^ n]`
in `[0, 1]`, that is, with `a < 2 ^ n`. -/
theorem exists_eq_of_mem_dyadicIntervals {T : BinaryTree α} {I : ℝ × ℝ}
    (hI : I ∈ T.dyadicIntervals) :
    ∃ a n : ℕ, a < 2 ^ n ∧ I = ((a : ℝ) / 2 ^ n, ((a : ℝ) + 1) / 2 ^ n) := by
  induction T generalizing I with
  | nil => exact ⟨0, 0, by simp, by simpa using hI⟩
  | node _ l r hl hr =>
    simp only [dyadicIntervals_node_eq_map, List.mem_append, List.mem_map] at hI
    rcases hI with ⟨J, hJ, rfl⟩ | ⟨J, hJ, rfl⟩
    · obtain ⟨a, n, ha, rfl⟩ := hl hJ
      refine ⟨a, n + 1, ha.trans_le (Nat.pow_le_pow_right two_pos n.le_succ), ?_⟩
      simp only [Prod.map, Prod.mk.injEq, pow_succ]
      constructor <;> field_simp
    · obtain ⟨a, n, ha, rfl⟩ := hr hJ
      refine ⟨2 ^ n + a, n + 1, by rw [pow_succ]; omega, ?_⟩
      simp only [Prod.map, Prod.mk.injEq, pow_succ]
      push_cast
      constructor <;> field_simp <;> ring

/-- The intervals of a binary tree have positive length. -/
theorem fst_lt_snd_of_mem_dyadicIntervals {T : BinaryTree α} {I : ℝ × ℝ}
    (hI : I ∈ T.dyadicIntervals) : I.1 < I.2 :=
  T.isDyadicSubdivision_dyadicIntervals.fst_lt_snd hI

/-- The intervals of a binary tree lie in `[0, 1]`. -/
theorem mem_Icc_of_mem_dyadicIntervals {T : BinaryTree α} {I : ℝ × ℝ}
    (hI : I ∈ T.dyadicIntervals) : I.1 ∈ Icc (0 : ℝ) 1 ∧ I.2 ∈ Icc (0 : ℝ) 1 :=
  T.isDyadicSubdivision_dyadicIntervals.mem_Icc hI

/-- A binary tree whose nodes carry no information, such as a `BinaryTree Unit`, is determined
by its intervals. -/
theorem dyadicIntervals_injective [Subsingleton α] :
    Function.Injective (dyadicIntervals (α := α)) := by
  intro S T h
  rw [dyadicIntervals_def, dyadicIntervals_def] at h
  exact leafIntervals_injective isDyadicInterval_zero_one h

/-- When the root has the interval `[a, b]`, a leaf of depth `d` has an interval of length
`(b - a) / 2 ^ d`. -/
theorem map_sub_leafIntervals (T : BinaryTree α) (a b : ℝ) :
    (T.leafIntervals a b).map (fun I ↦ I.2 - I.1) =
      T.leafDepths.map fun d ↦ (b - a) / 2 ^ d := by
  induction T generalizing a b with
  | nil => simp
  | node v l r hl hr =>
    rw [leafIntervals_node, List.map_append, hl, hr, leafDepths_node, List.map_map,
      List.map_append]
    congr 1 <;> refine List.map_congr_left fun d _ ↦ ?_ <;>
      simp only [Function.comp_apply, pow_succ] <;> ring

/-- A leaf of depth `d` has an interval of length `1 / 2 ^ d` in the subdivision of `[0, 1]`. -/
theorem map_sub_dyadicIntervals (T : BinaryTree α) :
    T.dyadicIntervals.map (fun I ↦ I.2 - I.1) = T.leafDepths.map fun d ↦ 1 / 2 ^ d := by
  rw [dyadicIntervals_def, map_sub_leafIntervals, sub_zero]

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

/-- A list of intervals is a dyadic subdivision of `[0, 1]` if and only if it is the list of
intervals of a binary tree. -/
theorem List.isDyadicSubdivision_zero_one_iff {L : List (ℝ × ℝ)} :
    L.IsDyadicSubdivision 0 1 ↔ ∃ T : BinaryTree Unit, T.dyadicIntervals = L :=
  ⟨fun h ↦ h.existsUnique_dyadicIntervals_eq.exists,
    fun ⟨T, hT⟩ ↦ hT ▸ T.isDyadicSubdivision_dyadicIntervals⟩

namespace BinaryTree

/-! ### Perfect trees and the endpoints of their intervals -/

/-- The intervals of the perfect tree of height `n` are the `[a / 2 ^ n, (a + 1) / 2 ^ n]`,
`a < 2 ^ n`. -/
theorem dyadicIntervals_perfect (n : ℕ) :
    (perfect n).dyadicIntervals =
      (List.range (2 ^ n)).map fun a : ℕ ↦ ((a : ℝ) / 2 ^ n, ((a : ℝ) + 1) / 2 ^ n) := by
  induction n with
  | zero => simp [List.range_one]
  | succ n ih =>
    rw [perfect_succ, dyadicIntervals_node_eq_map, ih, show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring,
      List.range_add, List.map_append, List.map_map, List.map_map, List.map_map]
    congr 1 <;> refine List.map_congr_left fun a _ ↦ ?_ <;>
      simp only [Function.comp_apply, Prod.map, Prod.mk.injEq] <;> push_cast <;>
      constructor <;> field_simp <;> ring

/-- The number `k / 2 ^ n`, for `k ≤ 2 ^ n`, is an endpoint of an interval of the perfect tree of
height `n`. -/
theorem exists_mem_dyadicIntervals_perfect {n k : ℕ} (hk : k ≤ 2 ^ n) :
    ∃ I ∈ (perfect n).dyadicIntervals, I.1 = k / 2 ^ n ∨ I.2 = k / 2 ^ n := by
  simp only [dyadicIntervals_perfect, List.mem_map, List.mem_range]
  rcases hk.lt_or_eq with hk | rfl
  · exact ⟨_, ⟨k, hk, rfl⟩, Or.inl rfl⟩
  · refine ⟨_, ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega, rfl⟩, Or.inr ?_⟩
    rw [Nat.cast_sub Nat.one_le_two_pow]
    simp

/-- A dyadic number in `[0, 1]` is an endpoint of an interval of the perfect tree of every large
enough height. -/
theorem eventually_exists_mem_dyadicIntervals_perfect {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hd : x.IsDyadic) :
    ∀ᶠ n in atTop, ∃ I ∈ (perfect n).dyadicIntervals, I.1 = x ∨ I.2 = x := by
  obtain ⟨a, m, rfl⟩ := Real.isDyadic_iff.1 hd
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have ha0 : 0 ≤ a := by
    have := hx.1
    rw [le_div_iff₀ h2, zero_mul] at this
    exact_mod_cast this
  have ha1 : a ≤ 2 ^ m := by
    have := hx.2
    rw [div_le_one h2] at this
    exact_mod_cast this
  lift a to ℕ using ha0
  refine eventually_atTop.2 ⟨m, fun n hn ↦ ?_⟩
  obtain ⟨I, hI, h⟩ := exists_mem_dyadicIntervals_perfect (n := n) (k := a * 2 ^ (n - m)) (by
    rw [← Nat.pow_sub_mul_pow 2 hn, mul_comm]
    exact Nat.mul_le_mul_left _ (by exact_mod_cast ha1))
  refine ⟨I, hI, ?_⟩
  convert h using 2 <;>
  · rw [← pow_sub_mul_pow (2 : ℝ) hn]
    push_cast
    field_simp

/-- Every finite set of dyadic numbers in `[0, 1]` consists of endpoints of the intervals of the
perfect tree of every large enough height. -/
theorem eventually_forall_exists_mem_dyadicIntervals_perfect {S : Finset ℝ}
    (hS : ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1 ∧ x.IsDyadic) :
    ∀ᶠ n in atTop, ∀ x ∈ S, ∃ I ∈ (perfect n).dyadicIntervals, I.1 = x ∨ I.2 = x :=
  (eventually_all_finset S).2 fun x hx ↦
    eventually_exists_mem_dyadicIntervals_perfect (hS x hx).1 (hS x hx).2

end BinaryTree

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
