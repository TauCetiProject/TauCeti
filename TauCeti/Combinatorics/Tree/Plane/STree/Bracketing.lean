/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.STree.Basic
public import Mathlib.InformationTheory.Coding.PrefixFree

/-!
# Plane trees as bracketings

A plane tree with `m` leaves can be written as a bracketing of `m` letters `x`: a leaf is `x`, and
a tree whose root has the subtrees `t₁, …, tₖ`, `k ≥ 1`, is `( W₁ ⋯ Wₖ )`, where `Wᵢ` is the
bracketing of `tᵢ`. The letters `x` are the leaves and the pairs of parentheses are the internal
vertices. For a set `S` of natural numbers, the plane `S`-trees give the `S`-bracketings, in which
every pair of parentheses encloses `k ∈ S` factors.

No bracketing is a proper prefix of another one, because the parentheses of a bracketing are
balanced and those of a proper nonempty prefix are not. So a concatenation of bracketings determines
its factors, and a bracketing determines its tree.

## Main definitions

* `TauCeti.BracketLetter`: the alphabet with the three letters `x`, `(` and `)`.
* `TauCeti.IsSBracketing S`: the predicate on words of being an `S`-bracketing.
* `TauCeti.PlaneTree.bracketing`: the bracketing of a plane tree.

## Main results

* `TauCeti.isUniquelyDecodable_setOf_isSBracketing`: two lists of `S`-bracketings with the same
  concatenation are equal.
* `TauCeti.PlaneTree.bijOn_bracketing_sTrees`: bracketing is a bijection from the plane `S`-trees
  with `n` vertices and `m` leaves onto the `S`-bracketings with `m` letters `x` and `n - m`
  letters `(`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press (2023),
  Proposition 6.2.1 (iii), p. 184.
-/

public section

namespace TauCeti

/-- The three letters of bracketings. -/
inductive BracketLetter
  /-- The letter `x` that is bracketed. -/
  | x
  /-- The left parenthesis. -/
  | lp
  /-- The right parenthesis. -/
  | rp
  deriving DecidableEq

open BracketLetter

/-- The `S`-bracketings are the smallest set of words that contains `x` and contains
`( W₁ ⋯ Wₖ )` for every `k ∈ S` with `k ≥ 1` and all `S`-bracketings `W₁, …, Wₖ`. -/
inductive IsSBracketing (S : Set ℕ) : List BracketLetter → Prop
  /-- The word `x` is an `S`-bracketing. -/
  | letter : IsSBracketing S [x]
  /-- If `W₁, …, Wₖ` are `S`-bracketings and `k ∈ S` is positive, then `( W₁ ⋯ Wₖ )` is an
  `S`-bracketing. -/
  | wrap (ws : List (List BracketLetter)) (hS : ws.length ∈ S) (hpos : 0 < ws.length)
      (h : ∀ w ∈ ws, IsSBracketing S w) : IsSBracketing S (lp :: ws.flatten ++ [rp])

variable {α : Type*} {S T : Set ℕ} {n m : ℕ}

/-! ### Unique readability -/

theorem IsSBracketing.mono {w : List BracketLetter} (h : IsSBracketing S w) (hST : S ⊆ T) :
    IsSBracketing T w := by
  induction h with
  | letter => exact .letter
  | wrap ws hS hpos _ ih => exact .wrap ws (hST hS) hpos ih

theorem IsSBracketing.ne_nil {w : List BracketLetter} (h : IsSBracketing S w) : w ≠ [] := by
  cases h <;> simp

/-- If the parentheses of every word of a list are balanced, with at least as many letters `(` as
`)` in each prefix, then the same holds for the prefixes of the concatenation. -/
private theorem count_rp_le_count_lp_of_prefix_flatten {ws : List (List BracketLetter)}
    (h : ∀ w ∈ ws, w.count rp = w.count lp ∧ ∀ u, u <+: w → u.count rp ≤ u.count lp)
    {u : List BracketLetter} (hu : u <+: ws.flatten) : u.count rp ≤ u.count lp := by
  induction ws generalizing u with
  | nil => simp_all
  | cons w ws ih =>
    rw [List.flatten_cons] at hu
    obtain ⟨hw, hws⟩ := List.forall_mem_cons.1 h
    obtain hu' | ⟨v, rfl⟩ := List.prefix_or_prefix_of_prefix hu (List.prefix_append w _)
    · exact hw.2 u hu'
    · have := ih hws ((List.prefix_append_right_inj w).1 hu)
      simp only [List.count_append, hw.1]
      omega

/-- The parentheses of a bracketing are balanced. -/
theorem IsSBracketing.count_rp_eq_count_lp {w : List BracketLetter} (h : IsSBracketing S w) :
    w.count rp = w.count lp := by
  induction h with
  | letter => decide
  | wrap ws _ _ _ ih => simp [List.count_flatten, List.map_congr_left ih]

/-- A proper nonempty prefix of a bracketing has more letters `(` than letters `)`. -/
theorem IsSBracketing.count_rp_lt_count_lp {w u : List BracketLetter} (h : IsSBracketing S w)
    (hu : u <+: w) (hne : u ≠ []) (hlt : u ≠ w) : u.count rp < u.count lp := by
  induction h generalizing u with
  | letter => simp_all [List.prefix_cons_iff]
  | wrap ws _ _ hws ih =>
    obtain rfl | ⟨v, rfl, hv⟩ := List.prefix_cons_iff.1 hu
    · exact absurd rfl hne
    obtain rfl | hv := List.prefix_concat_iff.1 hv
    · exact absurd rfl hlt
    have := count_rp_le_count_lp_of_prefix_flatten (fun w hw ↦ ⟨(hws w hw).count_rp_eq_count_lp,
      fun u hu ↦ ?_⟩) hv
    · simpa [Nat.lt_succ_iff] using this
    · obtain rfl | hne := eq_or_ne u []
      · simp
      obtain rfl | hlt := eq_or_ne u w
      · exact (hws _ hw).count_rp_eq_count_lp.le
      exact (ih w hw hu hne hlt).le

/-- No `S`-bracketing is a proper prefix of another one. -/
theorem isPrefixFree_setOf_isSBracketing (S : Set ℕ) :
    InformationTheory.IsPrefixFree {w | IsSBracketing S w} := by
  intro u hu w hw huw
  by_contra hne
  exact (IsSBracketing.count_rp_lt_count_lp hw huw (IsSBracketing.ne_nil hu) hne).ne
    (IsSBracketing.count_rp_eq_count_lp hu)

/-- **Unique readability of bracketings.** Two lists of `S`-bracketings with the same concatenation
are equal. -/
theorem isUniquelyDecodable_setOf_isSBracketing (S : Set ℕ) :
    InformationTheory.IsUniquelyDecodable {w | IsSBracketing S w} :=
  (isPrefixFree_setOf_isSBracketing S).isUniquelyDecodable fun h ↦ IsSBracketing.ne_nil h rfl

/-! ### The bracketing of a plane tree -/

namespace PlaneTree

/-- The bracketing of a plane tree: `x` for a leaf, and `( W₁ ⋯ Wₖ )` for a tree whose root has
`k ≥ 1` children with subtrees of bracketings `W₁, …, Wₖ`. -/
def bracketing : PlaneTree α → List BracketLetter
  | node _ ts => if ts.isEmpty then [x] else lp :: (ts.map fun t ↦ bracketing t).flatten ++ [rp]

@[simp] theorem bracketing_leaf (a : α) : (leaf a).bracketing = [x] := by
  rw [leaf_def, bracketing, List.isEmpty_nil, ite_eq_left rfl]

@[simp] theorem bracketing_node_of_ne_nil (a : α) {ts : PlaneForest α} (h : ts ≠ []) :
    (node a ts).bracketing = lp :: (ts.map bracketing).flatten ++ [rp] := by
  rw [bracketing, ite_eq_right (by simpa using h)]

/-- The bracketing of a plane `S`-tree is an `S`-bracketing. -/
theorem IsSTree.isSBracketing_bracketing {t : PlaneTree α} (h : t.IsSTree S) :
    IsSBracketing S t.bracketing := by
  induction t with
  | step a ts ih =>
    obtain rfl | hts := eq_or_ne ts []
    · simpa [← leaf_def] using IsSBracketing.letter
    · obtain ⟨hS, h⟩ := isSTree_node_iff.1 h
      rw [bracketing_node_of_ne_nil a hts]
      refine .wrap _ (by simpa using hS.resolve_left hts) (by simpa [List.length_pos_iff]) ?_
      simpa using fun t ht ↦ ih t ht (h t ht)

/-- The bracketings of the trees of a forest are bracketings for the set of all natural numbers. -/
private theorem forall_mem_map_bracketing_isSBracketing_univ (f : PlaneForest α) :
    ∀ w ∈ f.map bracketing, w ∈ {w | IsSBracketing Set.univ w} := by
  simpa using fun t _ ↦ (isSTree_univ t).isSBracketing_bracketing

/-- A tree has an `S`-bracketing exactly when it is an `S`-tree. -/
@[simp] theorem isSBracketing_bracketing_iff {t : PlaneTree α} :
    IsSBracketing S t.bracketing ↔ t.IsSTree S := by
  refine ⟨fun h ↦ ?_, IsSTree.isSBracketing_bracketing⟩
  induction t with
  | step a ts ih =>
    obtain rfl | hts := eq_or_ne ts []
    · simp [← leaf_def]
    rw [bracketing_node_of_ne_nil a hts] at h
    generalize hw : lp :: (ts.map bracketing).flatten ++ [rp] = w at h
    cases h with
    | letter => simp at hw
    | wrap ws hS _ h =>
      obtain rfl : ts.map bracketing = ws :=
        isUniquelyDecodable_setOf_isSBracketing Set.univ _ _
          (forall_mem_map_bracketing_isSBracketing_univ ts) (fun w hw ↦ (h w hw).mono S.subset_univ)
          (by simpa using hw)
      exact isSTree_node_iff.2 ⟨.inr (by simpa using hS),
        fun t ht ↦ ih t ht (h _ (List.mem_map_of_mem ht))⟩

/-- The letters `x` of the bracketing of a tree are its leaves. -/
@[simp] theorem count_x_bracketing (t : PlaneTree α) : t.bracketing.count x = t.leafCount := by
  induction t with
  | step a ts ih =>
    obtain rfl | hts := eq_or_ne ts []
    · simp [← leaf_def]
    · simp [bracketing_node_of_ne_nil a hts, leafCount_node_of_ne_nil a hts, List.count_flatten,
        ← List.map_congr_left ih, Function.comp_def]

/-- The letters `(` of the bracketing of a tree are its internal vertices: together with the leaves
they are as many as the vertices. -/
theorem count_lp_bracketing_add_leafCount (t : PlaneTree α) :
    t.bracketing.count lp + t.leafCount = t.size := by
  induction t with
  | step a ts ih =>
    obtain rfl | hts := eq_or_ne ts []
    · simp [← leaf_def]
    · simp only [bracketing_node_of_ne_nil a hts, leafCount_node_of_ne_nil a hts, size_node,
        ← List.map_congr_left ih, List.sum_map_add]
      simp [List.count_flatten, Function.comp_def]
      omega

/-- An unlabelled plane tree is determined by its bracketing. -/
theorem bracketing_injective :
    Function.Injective (bracketing : PlaneTree Unit → List BracketLetter) := by
  intro s
  induction s with
  | step a ts ih =>
    rintro ⟨b, us⟩ h
    obtain rfl | hts := eq_or_ne ts [] <;> obtain rfl | hus := eq_or_ne us []
    · rfl
    · simp [← leaf_def, bracketing_node_of_ne_nil b hus] at h
    · simp [← leaf_def, bracketing_node_of_ne_nil a hts] at h
    · rw [bracketing_node_of_ne_nil a hts, bracketing_node_of_ne_nil b hus] at h
      have h := isUniquelyDecodable_setOf_isSBracketing _ _ _
        (forall_mem_map_bracketing_isSBracketing_univ ts)
        (forall_mem_map_bracketing_isSBracketing_univ us) (by simpa using h)
      have hlen : ts.length = us.length := by simpa using congrArg List.length h
      congr 1
      refine List.ext_getElem hlen fun i hi hi' ↦ ih _ (List.getElem_mem hi) ?_
      simpa [hi, hi'] using congrArg (·[i]?) h

/-- The `S`-bracketings are the bracketings of the unlabelled plane `S`-trees. -/
theorem _root_.TauCeti.isSBracketing_iff_exists {w : List BracketLetter} :
    IsSBracketing S w ↔ ∃ t : PlaneTree Unit, t.IsSTree S ∧ t.bracketing = w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | letter => exact ⟨leaf (), by simp⟩
    | wrap ws hS hpos _ ih =>
      have : Nonempty (PlaneTree Unit) := ⟨leaf ()⟩
      choose! f hf using ih
      have hmap : (ws.map f).map bracketing = ws := by
        rw [List.map_map]
        exact (List.map_congr_left fun w hw ↦ (hf w hw).2).trans ws.map_id
      have hne : ws.map f ≠ [] := by simpa [← List.length_pos_iff]
      refine ⟨node () (ws.map f), ?_, by rw [bracketing_node_of_ne_nil () hne, hmap]⟩
      simpa [hS] using fun w hw ↦ (hf w hw).1
  · rintro ⟨t, ht, rfl⟩
    exact ht.isSBracketing_bracketing

/-- **Bracketings of plane `S`-trees.** Bracketing is a bijection from the plane `S`-trees with `n`
vertices and `m` leaves onto the `S`-bracketings with `m` letters `x` in which the number of letters
`(`, plus `m`, is `n`. -/
theorem bijOn_bracketing_sTrees (S : Set ℕ) (n m : ℕ) :
    Set.BijOn bracketing (sTrees S n m)
      {w | IsSBracketing S w ∧ w.count x = m ∧ w.count lp + m = n} := by
  refine ⟨fun t ht ↦ ?_, bracketing_injective.injOn, ?_⟩
  · obtain ⟨hS, rfl, rfl⟩ := mem_sTrees_iff.1 ht
    exact ⟨hS.isSBracketing_bracketing, t.count_x_bracketing, t.count_lp_bracketing_add_leafCount⟩
  · rintro w ⟨hw, rfl, rfl⟩
    obtain ⟨t, ht, rfl⟩ := isSBracketing_iff_exists.1 hw
    refine ⟨t, mem_sTrees_iff.2 ⟨ht, ?_, t.count_x_bracketing.symm⟩, rfl⟩
    rw [count_x_bracketing, count_lp_bracketing_add_leafCount]

end PlaneTree

end TauCeti
