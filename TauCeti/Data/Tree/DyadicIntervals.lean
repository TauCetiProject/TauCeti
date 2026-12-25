/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.Data.List.Consecutive
public import TauCeti.Data.Real.Dyadic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic subdivisions of `[0, 1]` and binary trees

A *standard dyadic interval* is an interval `[a / 2 ^ n, (a + 1) / 2 ^ n]` with `a : ℤ` and
`n : ℕ`. A finite binary tree `T` subdivides `[0, 1]` into standard dyadic intervals: the root gets
`[0, 1]`, and the two children of a node get the left and the right half of its interval. The
intervals of the leaves, from left to right, form the list `T.dyadicIntervals`.

Conversely, every subdivision of `[0, 1]` into consecutive standard dyadic intervals comes from
exactly one tree without labels, and every finite set of dyadic numbers in `[0, 1]` consists of
endpoints of the intervals of a tree: of the perfect tree `BinaryTree.perfect n` of every large
enough height `n`, whose intervals are the `[a / 2 ^ n, (a + 1) / 2 ^ n]`, `a < 2 ^ n`.

These subdivisions are how pairs of binary trees describe the elements of Thompson's group `F`:
such an element maps the intervals of one tree affinely onto the intervals of the other.

## Main definitions

* `List.IsDyadicSubdivision L`: the list `L` of intervals, each given by the pair of its
  endpoints, is a subdivision of `[0, 1]` into consecutive standard dyadic intervals
  (`List.IsConsecutive L 0 1`), so listed from left to right.
* `BinaryTree.dyadicIntervals T`: the intervals of the leaves of `T`, from left to right.
* `BinaryTree.perfect n`: the perfect binary tree of height `n`, without labels.

## Main results

* `List.IsDyadicSubdivision.pairwise_snd_le_fst`: the intervals of a dyadic subdivision are listed
  from left to right.
* `BinaryTree.length_dyadicIntervals`: a tree has as many intervals as leaves.
* `BinaryTree.exists_eq_of_mem_dyadicIntervals`: every interval of a tree is
  `[a / 2 ^ n, (a + 1) / 2 ^ n]` with `a < 2 ^ n`.
* `BinaryTree.isDyadicSubdivision_dyadicIntervals`: the intervals of a tree form a dyadic
  subdivision of `[0, 1]`.
* `BinaryTree.dyadicIntervals_injective`: a tree without labels is determined by its intervals.
* `List.isDyadicSubdivision_iff`, `List.IsDyadicSubdivision.existsUnique_dyadicIntervals_eq`:
  every dyadic subdivision of `[0, 1]` comes from a unique tree without labels.
* `BinaryTree.dyadicIntervals_perfect`: the intervals of the perfect tree of height `n`.
* `BinaryTree.eventually_forall_exists_mem_dyadicIntervals_perfect`,
  `BinaryTree.exists_forall_exists_mem_dyadicIntervals`: every finite set of dyadic numbers in
  `[0, 1]` consists of endpoints of the intervals of a tree.

## References

* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, §2 (standard dyadic partitions and binary trees).
* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*), §16.2.
-/

public section

noncomputable section

open Filter Set

/-- The standard dyadic interval `[a / 2 ^ n, (a + 1) / 2 ^ n]` has positive length. -/
private theorem div_two_pow_lt_add_one_div (a : ℝ) (n : ℕ) : a / 2 ^ n < (a + 1) / 2 ^ n := by
  gcongr
  linarith

namespace List

/-- A list `L` of pairs `(a, b)`, read as the intervals `[a, b]`, is a *dyadic subdivision* of
`[0, 1]` (a standard dyadic partition in the terminology of Cannon, Floyd and Parry) when its
intervals are consecutive from `0` to `1` and each of them is a standard dyadic interval
`[a / 2 ^ n, (a + 1) / 2 ^ n]`.

Consecutiveness (`List.IsConsecutive L 0 1`) is the equation `[a₀, …, aₖ, 1] = [0, b₀, …, bₖ]` for
`L = [(a₀, b₀), …, (aₖ, bₖ)]`: the first interval starts at `0`, each interval starts where the
previous one ends, and the last one ends at `1`. Since standard dyadic intervals have positive
length, the intervals are then listed from left to right
(`List.IsDyadicSubdivision.pairwise_snd_le_fst`). -/
structure IsDyadicSubdivision (L : List (ℝ × ℝ)) : Prop where
  /-- The intervals are consecutive from `0` to `1`. -/
  isConsecutive : L.IsConsecutive 0 1
  /-- Each interval is a standard dyadic interval. -/
  exists_eq : ∀ I ∈ L, ∃ (a : ℤ) (n : ℕ), I = ((a : ℝ) / 2 ^ n, ((a : ℝ) + 1) / 2 ^ n)

namespace IsDyadicSubdivision

variable {L : List (ℝ × ℝ)}

/-- The intervals of a dyadic subdivision have positive length. -/
theorem fst_lt_snd (hL : L.IsDyadicSubdivision) : ∀ I ∈ L, I.1 < I.2 := fun I hI ↦ by
  obtain ⟨a, n, rfl⟩ := hL.exists_eq I hI
  exact div_two_pow_lt_add_one_div _ n

/-- The intervals of a dyadic subdivision lie in `[0, 1]`. -/
theorem mem_Icc (hL : L.IsDyadicSubdivision) :
    ∀ I ∈ L, I.1 ∈ Icc (0 : ℝ) 1 ∧ I.2 ∈ Icc (0 : ℝ) 1 := fun I hI ↦ by
  have h := hL.isConsecutive.le_fst_and_snd_le (fun J hJ ↦ (hL.fst_lt_snd J hJ).le) I hI
  have hI' := (hL.fst_lt_snd I hI).le
  exact ⟨⟨h.1, hI'.trans h.2⟩, ⟨h.1.trans hI', h.2⟩⟩

/-- The intervals of a dyadic subdivision are listed from left to right: each one ends before
every later one starts. -/
theorem pairwise_snd_le_fst (hL : L.IsDyadicSubdivision) : L.Pairwise fun I J ↦ I.2 ≤ J.1 :=
  hL.isConsecutive.pairwise_snd_le_fst fun I hI ↦ (hL.fst_lt_snd I hI).le

/-- The left endpoints of the intervals of a dyadic subdivision are strictly increasing. -/
theorem pairwise_fst_lt (hL : L.IsDyadicSubdivision) : (L.map Prod.fst).Pairwise (· < ·) :=
  hL.isConsecutive.pairwise_fst_lt hL.fst_lt_snd

end IsDyadicSubdivision

end List

namespace BinaryTree

/-! ### The intervals of a binary tree -/

variable {α : Type*}

/-- The intervals of the leaves of a binary tree, from left to right, each recorded as the pair
of its endpoints: the root has the interval `[0, 1]`, and the left and right children of a node
have the left and right halves of its interval. -/
def dyadicIntervals : BinaryTree α → List (ℝ × ℝ)
  | nil => [(0, 1)]
  | node _ l r => l.dyadicIntervals.map (Prod.map (· / 2) (· / 2)) ++
      r.dyadicIntervals.map (Prod.map (fun x ↦ (x + 1) / 2) (fun x ↦ (x + 1) / 2))

@[simp]
theorem dyadicIntervals_nil : (nil : BinaryTree α).dyadicIntervals = [(0, 1)] := by
  rw [dyadicIntervals]

@[simp]
theorem dyadicIntervals_node (a : α) (l r : BinaryTree α) :
    (node a l r).dyadicIntervals = l.dyadicIntervals.map (Prod.map (· / 2) (· / 2)) ++
      r.dyadicIntervals.map (Prod.map (fun x ↦ (x + 1) / 2) (fun x ↦ (x + 1) / 2)) := by
  rw [dyadicIntervals]

/-- A binary tree has as many intervals as leaves. -/
@[simp]
theorem length_dyadicIntervals (T : BinaryTree α) : T.dyadicIntervals.length = T.numLeaves := by
  induction T with
  | nil => simp
  | node _ l r hl hr => simp [hl, hr]

/-- Every interval of a binary tree is a standard dyadic interval `[a / 2 ^ n, (a + 1) / 2 ^ n]`
in `[0, 1]`, that is, with `a < 2 ^ n`. -/
theorem exists_eq_of_mem_dyadicIntervals {T : BinaryTree α} {I : ℝ × ℝ}
    (hI : I ∈ T.dyadicIntervals) :
    ∃ a n : ℕ, a < 2 ^ n ∧ I = ((a : ℝ) / 2 ^ n, ((a : ℝ) + 1) / 2 ^ n) := by
  induction T generalizing I with
  | nil => exact ⟨0, 0, by simp, by simpa using hI⟩
  | node _ l r hl hr =>
    simp only [dyadicIntervals_node, List.mem_append, List.mem_map] at hI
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
    (hI : I ∈ T.dyadicIntervals) : I.1 < I.2 := by
  obtain ⟨a, n, -, rfl⟩ := exists_eq_of_mem_dyadicIntervals hI
  exact div_two_pow_lt_add_one_div _ n

/-- The intervals of a binary tree lie in `[0, 1]`. -/
theorem mem_Icc_of_mem_dyadicIntervals {T : BinaryTree α} {I : ℝ × ℝ}
    (hI : I ∈ T.dyadicIntervals) : I.1 ∈ Icc (0 : ℝ) 1 ∧ I.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, n, ha, rfl⟩ := exists_eq_of_mem_dyadicIntervals hI
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have ha' : (a : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast ha
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩ <;>
    rw [div_le_one h2] <;> linarith

private theorem isConsecutive_dyadicIntervals (T : BinaryTree α) :
    T.dyadicIntervals.IsConsecutive 0 1 := by
  induction T with
  | nil => simp
  | node _ l r hl hr =>
    rw [dyadicIntervals_node]
    refine List.IsConsecutive.append (w := 1 / 2) ?_ ?_
    · convert hl.map (· / 2) using 1
      norm_num
    · convert hr.map (fun x ↦ (x + 1) / 2) using 1 <;> norm_num

/-- The intervals of a binary tree form a dyadic subdivision of `[0, 1]`. -/
theorem isDyadicSubdivision_dyadicIntervals (T : BinaryTree α) :
    T.dyadicIntervals.IsDyadicSubdivision where
  isConsecutive := isConsecutive_dyadicIntervals T
  exists_eq I hI := by
    obtain ⟨a, n, -, rfl⟩ := exists_eq_of_mem_dyadicIntervals hI
    exact ⟨a, n, by simp⟩

/-- The intervals of the left subtree of a node, halved, start before `1 / 2`, and those of the
right subtree start at or after `1 / 2`. So the two halves of the intervals of a node can be
recovered from them. -/
private theorem filter_dyadicIntervals_node (a : α) (l r : BinaryTree α) :
    (node a l r).dyadicIntervals.filter (fun I ↦ I.1 < 1 / 2) =
      l.dyadicIntervals.map (Prod.map (· / 2) (· / 2)) ∧
    (node a l r).dyadicIntervals.filter (fun I ↦ ¬I.1 < 1 / 2) =
      r.dyadicIntervals.map (Prod.map (fun x ↦ (x + 1) / 2) (fun x ↦ (x + 1) / 2)) := by
  have hl : ∀ I ∈ l.dyadicIntervals, I.1 / 2 < 1 / 2 := fun I hI ↦ by
    linarith [(mem_Icc_of_mem_dyadicIntervals hI).2.2, fst_lt_snd_of_mem_dyadicIntervals hI]
  have hr : ∀ I ∈ r.dyadicIntervals, ¬(I.1 + 1) / 2 < 1 / 2 := fun I hI ↦ by
    linarith [(mem_Icc_of_mem_dyadicIntervals hI).1.1]
  set L := l.dyadicIntervals.map (Prod.map (· / 2) (· / 2))
  set R := r.dyadicIntervals.map (Prod.map (fun x ↦ (x + 1) / 2) (fun x ↦ (x + 1) / 2))
  have hL : ∀ I ∈ L, I.1 < 1 / 2 := by simpa [L] using hl
  have hR : ∀ I ∈ R, ¬I.1 < 1 / 2 := by simpa [R] using hr
  rw [dyadicIntervals_node, List.filter_append, List.filter_append,
    (List.filter_eq_self (l := L)).2 (by simpa using hL),
    (List.filter_eq_nil_iff (l := R)).2 (by simpa using hR),
    (List.filter_eq_nil_iff (l := L)).2 (by simpa using hL),
    (List.filter_eq_self (l := R)).2 (by simpa using hR), List.append_nil, List.nil_append]
  exact ⟨rfl, rfl⟩

private theorem map_halve_injective :
    Function.Injective (List.map (Prod.map (fun x : ℝ ↦ x / 2) (fun x : ℝ ↦ x / 2))) := by
  refine List.map_injective_iff.2 (Function.Injective.prodMap ?_ ?_) <;>
    exact fun x y h ↦ by simpa using h

private theorem map_halve_add_injective :
    Function.Injective
      (List.map (Prod.map (fun x : ℝ ↦ (x + 1) / 2) (fun x : ℝ ↦ (x + 1) / 2))) := by
  refine List.map_injective_iff.2 (Function.Injective.prodMap ?_ ?_) <;>
    exact fun x y h ↦ by simpa using h

/-- A node has more than one interval, so not the same intervals as a leaf. -/
private theorem dyadicIntervals_node_ne_nil (a : α) (l r : BinaryTree α) :
    (node a l r).dyadicIntervals ≠ (nil : BinaryTree α).dyadicIntervals := fun h ↦ by
  have := congrArg List.length h
  simp only [dyadicIntervals_nil, List.length_singleton, length_dyadicIntervals, numLeaves] at this
  linarith [l.numLeaves_pos, r.numLeaves_pos]

/-- A binary tree whose nodes carry no information, such as a `BinaryTree Unit`, is determined
by its intervals. -/
theorem dyadicIntervals_injective [Subsingleton α] :
    Function.Injective (dyadicIntervals (α := α)) := by
  intro T T' h
  induction T generalizing T' with
  | nil =>
    cases T' with
    | nil => rfl
    | node a l r => exact absurd h.symm (dyadicIntervals_node_ne_nil a l r)
  | node a l r hl hr =>
    cases T' with
    | nil => exact absurd h (dyadicIntervals_node_ne_nil a l r)
    | node a' l' r' =>
      obtain ⟨h₁, h₂⟩ := filter_dyadicIntervals_node a l r
      obtain ⟨h₁', h₂'⟩ := filter_dyadicIntervals_node a' l' r'
      rw [h, h₁'] at h₁
      rw [h, h₂'] at h₂
      rw [Subsingleton.elim a a', hl (map_halve_injective h₁).symm,
        hr (map_halve_add_injective h₂).symm]

/-! ### Every dyadic subdivision comes from a tree -/

/-- In a dyadic subdivision of `[0, 1]` into more than one interval, every interval has length
at most `1 / 2`, so it is `[a / 2 ^ (n + 1), (a + 1) / 2 ^ (n + 1)]`. -/
private theorem exists_eq_two_pow_succ {I J : ℝ × ℝ} {K : List (ℝ × ℝ)}
    (hL : (I :: J :: K).IsDyadicSubdivision) :
    ∀ I' ∈ I :: J :: K,
      ∃ (a : ℤ) (n : ℕ), I' = ((a : ℝ) / 2 ^ (n + 1), ((a : ℝ) + 1) / 2 ^ (n + 1)) := by
  have hpos := hL.fst_lt_snd
  have hcons := List.isConsecutive_cons.1 hL.isConsecutive
  have hbounds := hL.mem_Icc
  -- The second interval starts after `0`, and the first one ends before `1`.
  have hJ := hcons.2.le_fst_and_snd_le fun I' hI' ↦ (hpos I' (List.mem_cons_of_mem I hI')).le
  have hI1 : I.2 < 1 := (hJ J List.mem_cons_self).1.trans_lt (hpos J (by simp)) |>.trans_le
    (hJ J List.mem_cons_self).2
  intro I' hI'
  obtain ⟨a, n, rfl⟩ := hL.exists_eq I' hI'
  rcases n with _ | n
  · -- An interval `[a, a + 1]` in `[0, 1]` is `[0, 1]`, which is neither the first interval nor
    -- one of the others.
    exfalso
    have h0 := (hbounds _ hI').1.1
    have h1 := (hbounds _ hI').2.2
    simp only [pow_zero, div_one] at h0 h1
    have ha : a = 0 := by
      have : (0 : ℤ) ≤ a := by exact_mod_cast h0
      have : a + 1 ≤ 1 := by exact_mod_cast h1
      omega
    subst ha
    rcases List.mem_cons.1 hI' with hI' | hI'
    · rw [← hI'] at hI1
      norm_num at hI1
    · have := (hJ _ hI').1
      simp only [Int.cast_zero, pow_zero, div_one] at this
      linarith [hpos I List.mem_cons_self, hcons.1]
  · exact ⟨a, n, rfl⟩

/-- A standard dyadic interval of length at most `1 / 2` does not contain `1 / 2` in its
interior. -/
private theorem not_lt_half_lt (a : ℤ) (n : ℕ) :
    ¬((a : ℝ) / 2 ^ (n + 1) < 1 / 2 ∧ 1 / 2 < ((a : ℝ) + 1) / 2 ^ (n + 1)) := by
  rintro ⟨h₁, h₂⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_succ] at h₁ h₂
  have h₁ : a < 2 ^ n := by exact_mod_cast (by linarith : (a : ℝ) < 2 ^ n)
  have h₂ : 2 ^ n < a + 1 := by exact_mod_cast (by linarith : (2 : ℝ) ^ n < a + 1)
  omega

/-- Consecutive intervals from `0` to `1 / 2` of the form
`[a / 2 ^ (n + 1), (a + 1) / 2 ^ (n + 1)]`, doubled, form a dyadic subdivision of `[0, 1]`. -/
private theorem isDyadicSubdivision_map_two_mul {A : List (ℝ × ℝ)}
    (hA : A.IsConsecutive 0 (1 / 2))
    (hform : ∀ I ∈ A,
      ∃ (a : ℤ) (n : ℕ), I = ((a : ℝ) / 2 ^ (n + 1), ((a : ℝ) + 1) / 2 ^ (n + 1))) :
    (A.map (Prod.map (2 * ·) (2 * ·))).IsDyadicSubdivision where
  isConsecutive := by convert hA.map (2 * ·) using 1 <;> norm_num
  exists_eq := by
    simp only [List.mem_map]
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨a, n, rfl⟩ := hform I hI
    refine ⟨a, n, ?_⟩
    simp only [Prod.map, Prod.mk.injEq, pow_succ]
    constructor <;> field_simp

/-- Consecutive intervals from `1 / 2` to `1` of the form
`[a / 2 ^ (n + 1), (a + 1) / 2 ^ (n + 1)]`, doubled and moved back by `1`, form a dyadic
subdivision of `[0, 1]`. -/
private theorem isDyadicSubdivision_map_two_mul_sub_one {B : List (ℝ × ℝ)}
    (hB : B.IsConsecutive (1 / 2) 1)
    (hform : ∀ I ∈ B,
      ∃ (a : ℤ) (n : ℕ), I = ((a : ℝ) / 2 ^ (n + 1), ((a : ℝ) + 1) / 2 ^ (n + 1))) :
    (B.map (Prod.map (2 * · - 1) (2 * · - 1))).IsDyadicSubdivision where
  isConsecutive := by convert hB.map (2 * · - 1) using 1 <;> norm_num
  exists_eq := by
    simp only [List.mem_map]
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨a, n, rfl⟩ := hform I hI
    refine ⟨a - 2 ^ n, n, ?_⟩
    simp only [Prod.map, Prod.mk.injEq, pow_succ]
    push_cast
    constructor
    · field_simp
    · field_simp
      ring

/-- Every dyadic subdivision of `[0, 1]` comes from a binary tree. -/
theorem _root_.List.IsDyadicSubdivision.exists_dyadicIntervals_eq {L : List (ℝ × ℝ)}
    (hL : L.IsDyadicSubdivision) : ∃ T : BinaryTree Unit, T.dyadicIntervals = L := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | _ m ih =>
  subst hlen
  match L, hL with
  | [], hL => simpa using hL.isConsecutive
  | [I], hL =>
    refine ⟨nil, ?_⟩
    obtain ⟨h0, h1⟩ := List.isConsecutive_cons.1 hL.isConsecutive
    simp [← h0, ← List.isConsecutive_nil.1 h1]
  | I :: J :: K, hL =>
    have hform := exists_eq_two_pow_succ hL
    -- Split the subdivision at `1 / 2`.
    obtain ⟨A, B, hAB, hA, hB⟩ := hL.isConsecutive.exists_append (w := 1 / 2) (by norm_num)
      (by norm_num) fun I' hI' ↦ by obtain ⟨a, n, rfl⟩ := hform I' hI'; exact not_lt_half_lt a n
    have hA0 : A ≠ [] := by rintro rfl; norm_num at hA
    have hB0 : B ≠ [] := by rintro rfl; norm_num at hB
    have hlenA : A.length < (I :: J :: K).length := by
      rw [hAB, List.length_append]; have := List.length_pos_of_ne_nil hB0; omega
    have hlenB : B.length < (I :: J :: K).length := by
      rw [hAB, List.length_append]; have := List.length_pos_of_ne_nil hA0; omega
    -- Rescale both halves to `[0, 1]`.
    obtain ⟨S, hS⟩ := ih _ hlenA (isDyadicSubdivision_map_two_mul hA
      fun I' hI' ↦ hform I' (hAB ▸ List.mem_append_left B hI')) (List.length_map _)
    obtain ⟨T, hT⟩ := ih _ hlenB (isDyadicSubdivision_map_two_mul_sub_one hB
      fun I' hI' ↦ hform I' (hAB ▸ List.mem_append_right A hI')) (List.length_map _)
    refine ⟨S △ T, ?_⟩
    rw [dyadicIntervals_node, hS, hT, List.map_map, List.map_map, hAB]
    congr 1
    · exact List.map_id'' (fun I' ↦ by ext <;> simp) _
    · exact List.map_id'' (fun I' ↦ by ext <;> simp) _

/-- A list of intervals is a dyadic subdivision of `[0, 1]` if and only if it is the list of
intervals of a binary tree. -/
theorem _root_.List.isDyadicSubdivision_iff {L : List (ℝ × ℝ)} :
    L.IsDyadicSubdivision ↔ ∃ T : BinaryTree Unit, T.dyadicIntervals = L :=
  ⟨fun hL ↦ hL.exists_dyadicIntervals_eq, fun ⟨T, hT⟩ ↦ hT ▸ T.isDyadicSubdivision_dyadicIntervals⟩

/-- Every dyadic subdivision of `[0, 1]` comes from a unique binary tree. -/
theorem _root_.List.IsDyadicSubdivision.existsUnique_dyadicIntervals_eq {L : List (ℝ × ℝ)}
    (hL : L.IsDyadicSubdivision) : ∃! T : BinaryTree Unit, T.dyadicIntervals = L := by
  obtain ⟨T, hT⟩ := hL.exists_dyadicIntervals_eq
  exact ⟨T, hT, fun T' hT' ↦ dyadicIntervals_injective (hT'.trans hT.symm)⟩

/-! ### Perfect trees and the endpoints of their intervals -/

/-- The perfect binary tree of height `n`: all its `2 ^ n` leaves have depth `n`. -/
def perfect : ℕ → BinaryTree Unit
  | 0 => nil
  | n + 1 => perfect n △ perfect n

@[simp]
theorem perfect_zero : perfect 0 = nil := by
  rw [perfect]

theorem perfect_succ (n : ℕ) : perfect (n + 1) = perfect n △ perfect n := by
  rw [perfect]

/-- The perfect binary tree of height `n` has `2 ^ n` leaves. -/
@[simp]
theorem numLeaves_perfect (n : ℕ) : (perfect n).numLeaves = 2 ^ n := by
  induction n with
  | zero => simp [numLeaves]
  | succ n ih => rw [perfect_succ, numLeaves, ih, pow_succ, mul_two]

/-- The perfect binary tree of height `n` has height `n`. -/
@[simp]
theorem height_perfect (n : ℕ) : (perfect n).height = n := by
  induction n with
  | zero => simp [height]
  | succ n ih => rw [perfect_succ, height, ih, max_self]

/-- The intervals of the perfect tree of height `n` are the `[a / 2 ^ n, (a + 1) / 2 ^ n]`,
`a < 2 ^ n`. -/
theorem dyadicIntervals_perfect (n : ℕ) :
    (perfect n).dyadicIntervals =
      (List.range (2 ^ n)).map fun a : ℕ ↦ ((a : ℝ) / 2 ^ n, ((a : ℝ) + 1) / 2 ^ n) := by
  induction n with
  | zero => simp [List.range_one]
  | succ n ih =>
    rw [perfect_succ, dyadicIntervals_node, ih, show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring,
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

/-- Every finite set of dyadic numbers in `[0, 1]` consists of endpoints of the intervals of a
binary tree. -/
theorem exists_forall_exists_mem_dyadicIntervals {S : Finset ℝ}
    (hS : ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1 ∧ x.IsDyadic) :
    ∃ T : BinaryTree Unit, ∀ x ∈ S, ∃ I ∈ T.dyadicIntervals, I.1 = x ∨ I.2 = x :=
  let ⟨n, h⟩ := (eventually_forall_exists_mem_dyadicIntervals_perfect hS).exists
  ⟨perfect n, h⟩

end BinaryTree
