/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.Data.List.Shortlex
public import Mathlib.Order.GameAdd
public import Mathlib.SetTheory.Cardinal.Order
public import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Generators
import Mathlib.Algebra.Group.Pointwise.Set.SelfInv
import TauCeti.Algebra.Group.Bool
import TauCeti.Algebra.Group.Subgroup.Closure
import TauCeti.Data.List.Lex
import TauCeti.GroupTheory.FreeGroup.StartsWith

/-!
# Nielsen reduction of tuples in free groups

For a tuple `t : ι → FreeGroup α`, the **elementary Nielsen transformations**
(`TauCeti.FreeGroup.NielsenStep`) permute the entries, invert one entry, or replace an entry `t i`
by `t i * t j` for `j ≠ i`. By `TauCeti.FreeGroup.lift_comp_permAut`,
`TauCeti.FreeGroup.lift_comp_invertAut` and `TauCeti.FreeGroup.lift_comp_nielsenMul`, they compose
`FreeGroup.lift t` on the right with the elementary Nielsen automorphisms, so a finite sequence
of them composes `FreeGroup.lift t` with an element of
`TauCeti.FreeGroup.elementaryNielsenSubgroup ι`.

A tuple is **Nielsen reduced** (`TauCeti.FreeGroup.IsNielsenReduced`) if it satisfies the
conditions N0–N2 of Lyndon–Schupp, for `u`, `v`, `w` ranging over its entries and their inverses
and lengths measured by `FreeGroup.norm`, the length of the reduced word `FreeGroup.toWord`: no
entry is trivial; `u * v` is at least as long as `u` and as `v` unless `u * v = 1`; and
`norm (u * v * w) > norm u - norm v + norm w` unless `u * v = 1` or `v * w = 1`.

Lengths are controlled through the number of letters cancelling in a product `x * y`, the common
prefix length of the reduced words of `x⁻¹` and `y`
(`FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength`), and the ultrametric inequality for
common prefix lengths (`List.min_commonPrefixLength_le`). N1 says that at most half of each
factor cancels in `u * v`, and N2 that the two cancellations in `u * v * w` do not use up `v`. So
in a product `u₁ ⋯ u_m` without adjacent cancelling pairs, a nonempty middle part of every factor
survives, which is the length property.

Nielsen reduction changes one entry at a time and makes it smaller in a well-founded order: an
element is smaller if it is shorter or, at equal length, if one of the left halves of the reduced
words of the element and of its inverse becomes smaller in the shortlex order for a fixed
well-order on letters while the other stays the same. If N1 fails, a move `u ↦ u * v` shortens an
entry. If N1 holds but N2 fails, exactly half of `v` cancels on each side of `u * v * w`; then one
of the moves `u ↦ u * v` and `w ↦ v * w` keeps the length of the entry and its left half, and
replaces the left half of its inverse by a smaller word. This is Lyndon–Schupp's argument, with
their well-order on sets of left halves replaced by this entrywise order.

Tuples of nonzero powers of distinct basis elements are Nielsen reduced. The file ends with
examples in rank two: `(g₀ g₁, g₁)` is not Nielsen reduced and three transformations carry it to
the basis, while `(g₀ ^ 2, g₁)` is Nielsen reduced and generates a proper subgroup.

Nielsen's theorem, deduced from Nielsen reduction, is in
`TauCeti.GroupTheory.FreeGroup.Nielsen.Theorem`.

## Main definitions

* `TauCeti.FreeGroup.NielsenStep`: elementary Nielsen transformations of tuples.
* `TauCeti.FreeGroup.IsNielsenReduced`: Nielsen-reduced tuples (conditions N0–N2).

## Main results

* `TauCeti.FreeGroup.exists_mem_elementaryNielsenSubgroup_of_reflTransGen`: Nielsen
  transformations compose `FreeGroup.lift t` with elementary Nielsen automorphisms.
* `TauCeti.FreeGroup.NielsenStep.reflTransGen_update_inv_of_reflTransGen_update_inv`,
  `TauCeti.FreeGroup.NielsenStep.reflTransGen_update_mul_inv`: derived moves.
* `TauCeti.FreeGroup.IsNielsenReduced.mk'`, `TauCeti.FreeGroup.IsNielsenReduced.of_subtype`:
  ways to prove that a tuple is Nielsen reduced.
* `TauCeti.FreeGroup.IsNielsenReduced.two_mul_cancelLength_le`,
  `TauCeti.FreeGroup.IsNielsenReduced.cancelLength_add_cancelLength_lt`,
  `TauCeti.FreeGroup.IsNielsenReduced.norm_pos`: cancellation bounds in Nielsen-reduced tuples.
* `TauCeti.FreeGroup.exists_reflTransGen_nielsenStep_isNielsenReduced`: **Nielsen reduction**;
  finitely many elementary Nielsen transformations make the nontrivial entries of a finite tuple
  Nielsen reduced.
* `TauCeti.FreeGroup.IsNielsenReduced.length_le_norm_prod`: the **length property**; a product
  of `m` entries and inverses of a Nielsen-reduced tuple without adjacent cancelling pairs has
  length at least `m`.
* `TauCeti.FreeGroup.IsNielsenReduced.injective_lift_iff`: a Nielsen-reduced tuple whose entries
  are pairwise neither equal nor mutually inverse is a free basis of the subgroup it generates.
* `TauCeti.FreeGroup.IsNielsenReduced.exists_perm_of_closure_eq_top`: a Nielsen-reduced tuple of
  `|α|` elements generating `F(α)` is the basis up to permutation and inversion.
* `TauCeti.FreeGroup.isNielsenReduced_of_zpow`, `TauCeti.FreeGroup.isNielsenReduced_of`: nonzero
  powers of distinct basis elements, in particular the basis itself, form a Nielsen-reduced tuple.

## References

* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer (1977), Chapter I,
  Propositions 2.2 and 2.5.
-/

public section

open scoped Pointwise

/-! ### Cancellation in products of reduced words -/

namespace FreeGroup

variable {α : Type*}

section Cancellation

variable [DecidableEq α]

/-- A fixed well-order on letters, used to break ties in Nielsen reduction. -/
private abbrev LetterLt : α × Bool → α × Bool → Prop := WellOrderingRel

/-- The data compared in Nielsen reduction: the length of an element, and the left halves of the
reduced words of the element and of its inverse. -/
private def halfKey (x : FreeGroup α) : ℕ × List (α × Bool) × List (α × Bool) :=
  (norm x, x.toWord.take (norm x / 2), x⁻¹.toWord.take (norm x / 2))

/-- The well-founded order on entries along which Nielsen reduction proceeds: shorter elements
are smaller, and among elements of the same length, making one of the two left halves smaller
in the shortlex order while keeping the other makes the element smaller. -/
private def EntryLt : FreeGroup α → FreeGroup α → Prop :=
  InvImage (Prod.Lex (· < ·)
    (Prod.GameAdd (List.Shortlex (LetterLt (α := α))) (List.Shortlex LetterLt))) halfKey

private theorem wellFounded_entryLt : WellFounded (EntryLt (α := α)) :=
  InvImage.wf _ <| WellFounded.prod_lex wellFounded_lt <|
    WellFounded.prod_gameAdd (List.Shortlex.wf WellOrderingRel.isWellOrder.wf)
      (List.Shortlex.wf WellOrderingRel.isWellOrder.wf)

private theorem entryLt_of_norm_lt {x y : FreeGroup α} (h : norm x < norm y) : EntryLt x y :=
  Prod.Lex.left _ _ h

private theorem entryLt_inv_inv {x y : FreeGroup α} : EntryLt x⁻¹ y⁻¹ ↔ EntryLt x y := by
  simp only [EntryLt, InvImage, halfKey, Prod.lex_iff, norm_inv_eq, inv_inv]
  exact or_congr Iff.rfl (and_congr Iff.rfl (Prod.gameAdd_swap_swap_mk _ _ _ _ _ _))

private theorem entryLt_cond {x y : FreeGroup α} (b : Bool) :
    EntryLt (cond b x x⁻¹) (cond b y y⁻¹) ↔ EntryLt x y := by
  cases b
  · exact entryLt_inv_inv
  · rfl

/-- **The tie-breaking move.** If exactly half of `v` cancels in `u * v`, and the left half of
`v⁻¹` is smaller than that of `v`, then `u * v` is smaller than `u`: it has the same length and
the same left half, while the left half of its inverse is smaller. -/
private theorem entryLt_mul_of_two_mul_cancelLength_eq {u v : FreeGroup α}
    (h₁ : 2 * cancelLength u v = norm v) (h₂ : 2 * cancelLength u v ≤ norm u)
    (hlex : List.Lex LetterLt (v⁻¹.toWord.take (cancelLength u v))
      (v.toWord.take (cancelLength u v))) :
    EntryLt (u * v) u := by
  have hn := norm_mul_add_two_mul_cancelLength u v
  have hc : cancelLength u v ≤ v.toWord.length := cancelLength_le_norm_right u v
  -- Since `v` has length `2 * cancelLength u v`, its surviving half is the inverse of the first
  -- half of `v⁻¹`.
  have hv : v⁻¹.toWord.take (cancelLength u v) = invRev (v.toWord.drop (cancelLength u v)) := by
    rw [toWord_inv, ← List.take_append_drop (cancelLength u v) v.toWord, invRev_append,
      List.take_append_drop, List.take_left' (by simp [norm] at h₁ ⊢; omega)]
  simp only [EntryLt, InvImage, halfKey]
  rw [show norm (u * v) = norm u by omega, take_toWord_mul_of_add_le (by omega)]
  refine Prod.Lex.right _ (Prod.GameAdd.snd ?_)
  have key := hlex.shortlex_take_append (by simp [hc]) (u⁻¹.toWord.drop (cancelLength u v))
    (k := norm u / 2) (by simp [hc]; omega)
  rwa [← take_cancelLength u v, List.take_append_drop, hv,
    ← toWord_mul_inv_rev_eq_invRev_drop_append_drop] at key


end Cancellation

end FreeGroup

namespace TauCeti.FreeGroup

open _root_.FreeGroup

variable {α ι : Type*}

/-! ### Elementary Nielsen transformations of tuples -/

section Steps

variable [DecidableEq ι]

/-- The **elementary Nielsen transformations** of a tuple `t : ι → FreeGroup α`: permuting the
entries, inverting one entry, and replacing an entry `t i` by `t i * t j` for `j ≠ i`. -/
inductive NielsenStep : (ι → FreeGroup α) → (ι → FreeGroup α) → Prop
  /-- Permute the entries. -/
  | perm (t : ι → FreeGroup α) (σ : Equiv.Perm ι) : NielsenStep t (t ∘ σ)
  /-- Invert the entry `t i`. -/
  | inv (t : ι → FreeGroup α) (i : ι) : NielsenStep t (Function.update t i (t i)⁻¹)
  /-- Replace the entry `t i` by `t i * t j`. -/
  | mul (t : ι → FreeGroup α) {i j : ι} (hij : i ≠ j) :
      NielsenStep t (Function.update t i (t i * t j))

/-- An elementary Nielsen transformation composes `FreeGroup.lift` of the tuple with an
elementary Nielsen automorphism. -/
theorem NielsenStep.exists_mem_elementaryNielsenSubgroup {t t' : ι → FreeGroup α}
    (h : NielsenStep t t') :
    ∃ δ ∈ elementaryNielsenSubgroup ι, (lift t).comp δ.toMonoidHom = lift t' := by
  cases h with
  | perm σ => exact ⟨_, permAut_mem_elementaryNielsenSubgroup σ, lift_comp_permAut t σ⟩
  | inv i => exact ⟨_, invertAut_mem_elementaryNielsenSubgroup i, lift_comp_invertAut t i⟩
  | mul hij =>
    exact ⟨_, nielsenMul_mem_elementaryNielsenSubgroup hij 1, by
      simpa using lift_comp_nielsenMul t hij 1⟩

/-- A finite sequence of elementary Nielsen transformations composes `FreeGroup.lift` of the
tuple with an element of `elementaryNielsenSubgroup ι`. -/
theorem exists_mem_elementaryNielsenSubgroup_of_reflTransGen {t t' : ι → FreeGroup α}
    (h : Relation.ReflTransGen NielsenStep t t') :
    ∃ δ ∈ elementaryNielsenSubgroup ι, (lift t).comp δ.toMonoidHom = lift t' := by
  induction h with
  | refl => exact ⟨1, one_mem _, by ext; simp⟩
  | tail _ h ih =>
    obtain ⟨δ, hδ, hδt⟩ := ih
    obtain ⟨η, hη, hηt⟩ := h.exists_mem_elementaryNielsenSubgroup
    refine ⟨δ * η, mul_mem hδ hη, ?_⟩
    rw [← hηt, ← hδt]
    ext
    simp

section Moves

/-- Conjugating by an inversion: transformations of the tuple with the entry `t j` inverted,
followed by inverting the entry `j` back, are transformations of `t`. -/
theorem NielsenStep.reflTransGen_update_inv_of_reflTransGen_update_inv (t : ι → FreeGroup α)
    (j : ι) {s : ι → FreeGroup α}
    (h : Relation.ReflTransGen NielsenStep (Function.update t j (t j)⁻¹) s) :
    Relation.ReflTransGen NielsenStep t (Function.update s j (s j)⁻¹) :=
  (Relation.ReflTransGen.single (.inv t j)).trans (h.tail (.inv s j))

/-- Replacing `t i` by `t i * (t j)⁻¹`, for `j ≠ i`, is a composite of elementary Nielsen
transformations. -/
theorem NielsenStep.reflTransGen_update_mul_inv (t : ι → FreeGroup α) {i j : ι} (hij : i ≠ j) :
    Relation.ReflTransGen NielsenStep t (Function.update t i (t i * (t j)⁻¹)) := by
  convert NielsenStep.reflTransGen_update_inv_of_reflTransGen_update_inv t j
    (.single (.mul _ hij)) using 1
  funext k
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-- `t i ↦ t i * (t j)^{±1}` is a composite of elementary Nielsen transformations. -/
private theorem reflTransGen_update_mul_cond (t : ι → FreeGroup α) {i j : ι} (hij : i ≠ j)
    (c : Bool) :
    Relation.ReflTransGen NielsenStep t
      (Function.update t i (t i * cond c (t j) (t j)⁻¹)) := by
  cases c
  · exact NielsenStep.reflTransGen_update_mul_inv t hij
  · exact .single (.mul t hij)

/-- For `u = (t i)^{±1}` and `v = (t j)^{±1}`, `j ≠ i`, the entry `t i` can be replaced by
`(u * v)^{±1}`, with the sign that makes it `u * v` when `u = t i`. -/
private theorem reflTransGen_update_cond_mul (t : ι → FreeGroup α) {i j : ι} (hij : i ≠ j)
    (b c : Bool) :
    Relation.ReflTransGen NielsenStep t (Function.update t i
      (cond b (cond b (t i) (t i)⁻¹ * cond c (t j) (t j)⁻¹)
        (cond b (t i) (t i)⁻¹ * cond c (t j) (t j)⁻¹)⁻¹)) := by
  cases b
  · simpa [Function.update_of_ne hij.symm] using
      NielsenStep.reflTransGen_update_inv_of_reflTransGen_update_inv t i
        (reflTransGen_update_mul_cond _ hij c)
  · simpa using reflTransGen_update_mul_cond t hij c

end Moves


end Steps

/-! ### Nielsen-reduced tuples -/

section Reduced

variable [DecidableEq α]

/-- A tuple `t` of elements of a free group is **Nielsen reduced** if it satisfies the conditions
N0–N2 of Lyndon–Schupp, for `u`, `v`, `w` ranging over the entries of `t` and their inverses and
`norm` the length of reduced words:
* N0: no entry is trivial;
* N1: `norm u ≤ norm (u * v)` and `norm v ≤ norm (u * v)` whenever `u * v ≠ 1`;
* N2: `norm u - norm v + norm w < norm (u * v * w)` whenever `u * v ≠ 1` and `v * w ≠ 1`, stated
  without truncated subtraction. -/
structure IsNielsenReduced (t : ι → FreeGroup α) : Prop where
  /-- N0: no entry is trivial. -/
  ne_one (i : ι) : t i ≠ 1
  /-- N1, first half: `u * v` is at least as long as `u`. -/
  norm_le_norm_mul_left {u v : FreeGroup α} (hu : u ∈ Set.range t ∪ (Set.range t)⁻¹)
    (hv : v ∈ Set.range t ∪ (Set.range t)⁻¹) (huv : u * v ≠ 1) : norm u ≤ norm (u * v)
  /-- N1, second half: `u * v` is at least as long as `v`. -/
  norm_le_norm_mul_right {u v : FreeGroup α} (hu : u ∈ Set.range t ∪ (Set.range t)⁻¹)
    (hv : v ∈ Set.range t ∪ (Set.range t)⁻¹) (huv : u * v ≠ 1) : norm v ≤ norm (u * v)
  /-- N2: not all of `v` cancels in `u * v * w`. -/
  norm_add_norm_lt {u v w : FreeGroup α} (hu : u ∈ Set.range t ∪ (Set.range t)⁻¹)
    (hv : v ∈ Set.range t ∪ (Set.range t)⁻¹) (hw : w ∈ Set.range t ∪ (Set.range t)⁻¹)
    (huv : u * v ≠ 1) (hvw : v * w ≠ 1) : norm u + norm w < norm (u * v * w) + norm v

/-- The entries of a tuple and their inverses. -/
private abbrev signedEntries {G : Type*} [Group G] (t : ι → G) : Set G :=
  Set.range t ∪ (Set.range t)⁻¹

/-- The nontrivial entries of a tuple, as a tuple indexed by their indices. -/
private abbrev nontrivialPart (t : ι → FreeGroup α) : {i // t i ≠ 1} → FreeGroup α :=
  fun i => t i

/-- The first half of condition N1 for the elements of a set. -/
private abbrev NormLeNormMulLeft (S : Set (FreeGroup α)) : Prop :=
  ∀ ⦃u v : FreeGroup α⦄, u ∈ S → v ∈ S → u * v ≠ 1 → norm u ≤ norm (u * v)


/-- The first half of N1 for a symmetric set implies the second half. -/
private theorem norm_le_norm_mul_right_of {R : Set (FreeGroup α)}
    (hN1 : NormLeNormMulLeft (R ∪ R⁻¹))
    {x y : FreeGroup α} (hx : x ∈ R ∪ R⁻¹) (hy : y ∈ R ∪ R⁻¹) (hxy : x * y ≠ 1) :
    norm y ≤ norm (x * y) := by
  have := hN1 (Set.IsSelfInv.inv_mem Set.isSelfInv_union_inv hy)
    (Set.IsSelfInv.inv_mem Set.isSelfInv_union_inv hx)
    (by rwa [← mul_inv_rev, inv_ne_one])
  rwa [← mul_inv_rev, norm_inv_eq, norm_inv_eq] at this


/-- A tuple satisfying N0, the first half of N1 and N2 is Nielsen reduced: the second half of N1
follows from the first by inverting the product. -/
theorem IsNielsenReduced.mk' {t : ι → FreeGroup α} (h₀ : ∀ i, t i ≠ 1)
    (h₁ : ∀ ⦃u v : FreeGroup α⦄, u ∈ Set.range t ∪ (Set.range t)⁻¹ →
      v ∈ Set.range t ∪ (Set.range t)⁻¹ → u * v ≠ 1 → norm u ≤ norm (u * v))
    (h₂ : ∀ ⦃u v w : FreeGroup α⦄, u ∈ Set.range t ∪ (Set.range t)⁻¹ →
      v ∈ Set.range t ∪ (Set.range t)⁻¹ → w ∈ Set.range t ∪ (Set.range t)⁻¹ → u * v ≠ 1 →
        v * w ≠ 1 → norm u + norm w < norm (u * v * w) + norm v) :
    IsNielsenReduced t :=
  ⟨h₀, fun hu hv huv => h₁ hu hv huv, fun hu hv huv => norm_le_norm_mul_right_of h₁ hu hv huv,
    fun hu hv hw huv hvw => h₂ hu hv hw huv hvw⟩

/-- A tuple whose entries are all nontrivial is Nielsen reduced if its restriction to the indices
of nontrivial entries is: the two tuples have the same entries. -/
theorem IsNielsenReduced.of_subtype {t : ι → FreeGroup α}
    (hr : IsNielsenReduced (fun i : {i // t i ≠ 1} => t i)) (h : ∀ i, t i ≠ 1) :
    IsNielsenReduced t := by
  have hrange : Set.range (fun i : {i // t i ≠ 1} => t i) = Set.range t := by
    ext u
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i, h i⟩, hi⟩⟩
  exact ⟨h, fun hu hv => hr.norm_le_norm_mul_left (hrange ▸ hu) (hrange ▸ hv),
    fun hu hv => hr.norm_le_norm_mul_right (hrange ▸ hu) (hrange ▸ hv),
    fun hu hv hw => hr.norm_add_norm_lt (hrange ▸ hu) (hrange ▸ hv) (hrange ▸ hw)⟩

namespace IsNielsenReduced

variable {t : ι → FreeGroup α}

/-- The entries of a Nielsen-reduced tuple and their inverses are nontrivial. -/
theorem ne_one_of_mem (ht : IsNielsenReduced t) {u : FreeGroup α}
    (hu : u ∈ Set.range t ∪ (Set.range t)⁻¹) : u ≠ 1 := by
  rcases hu with ⟨i, rfl⟩ | ⟨i, hi⟩
  · exact ht.ne_one i
  · rw [Ne, ← inv_eq_one, ← hi]
    exact ht.ne_one i

/-- By N1, at most half of each factor cancels in a product `u * v` of signed entries of a
Nielsen-reduced tuple. -/
theorem two_mul_cancelLength_le (ht : IsNielsenReduced t) {u v : FreeGroup α}
    (hu : u ∈ Set.range t ∪ (Set.range t)⁻¹) (hv : v ∈ Set.range t ∪ (Set.range t)⁻¹)
    (huv : u * v ≠ 1) : 2 * cancelLength u v ≤ norm u ∧ 2 * cancelLength u v ≤ norm v := by
  have := norm_mul_add_two_mul_cancelLength u v
  have := ht.norm_le_norm_mul_left hu hv huv
  have := ht.norm_le_norm_mul_right hu hv huv
  omega

/-- By N2, the cancellations of a signed entry `v` of a Nielsen-reduced tuple with its
neighbours in a product `u * v * w` do not use up `v`. -/
theorem cancelLength_add_cancelLength_lt (ht : IsNielsenReduced t) {u v w : FreeGroup α}
    (hu : u ∈ Set.range t ∪ (Set.range t)⁻¹) (hv : v ∈ Set.range t ∪ (Set.range t)⁻¹)
    (hw : w ∈ Set.range t ∪ (Set.range t)⁻¹) (huv : u * v ≠ 1) (hvw : v * w ≠ 1) :
    cancelLength u v + cancelLength v w < norm v := by
  by_contra h
  have := norm_mul_mul_add_norm_le (x := u) (z := w) (not_lt.1 h)
  have := ht.norm_add_norm_lt hu hv hw huv hvw
  omega

/-- The entries of a Nielsen-reduced tuple and their inverses have positive length. -/
theorem norm_pos (ht : IsNielsenReduced t) {u : FreeGroup α}
    (hu : u ∈ Set.range t ∪ (Set.range t)⁻¹) : 0 < norm u :=
  Nat.pos_of_ne_zero (mt norm_eq_zero.1 (ht.ne_one_of_mem hu))

/-- The inductive step of the length property: `g` is a product of `n` factors ending with `x`,
of which the last `d ≥ 1` letters survive at the end of `g` (`_hd`, `_hd₁`). Each of the first
`n - 1` factors keeps at least one letter of its own in `g`, and the last one keeps `d`, so
`norm g ≥ (n - 1) + d`, written `n + d ≤ norm g + 1` without truncated subtraction (`_hn`). The
cancellation of `x` against the next factor is less than `d` (`_hnext`), so multiplying by the
remaining factors `l` one at a time preserves this invariant. -/
private theorem le_norm_mul_prod (ht : IsNielsenReduced t) (l : List (FreeGroup α)) :
    ∀ (g x : FreeGroup α) (d n : ℕ) (_hx : x ∈ signedEntries t)
      (_hl : ∀ u ∈ l, u ∈ signedEntries t) (_hc : (x :: l).IsChain (fun u v => u * v ≠ 1))
      (_hd : d ≤ List.commonPrefixLength g⁻¹.toWord x⁻¹.toWord) (_hn : n + d ≤ norm g + 1)
      (_hd₁ : 1 ≤ d) (_hnext : ∀ y ∈ l.head?, cancelLength x y < d),
      n + l.length ≤ norm (g * l.prod) := by
  induction l with
  | nil =>
    intro g x d n _ _ _ _ hn hd₁ _
    simp only [List.length_nil, List.prod_nil, mul_one]
    omega
  | cons y l ih =>
    intro g x d n hx hl hc hd hn _hd₁ hy
    have hxy : x * y ≠ 1 := (List.isChain_cons_cons.1 hc).1
    have hy' : y ∈ signedEntries t := hl y (List.mem_cons_self ..)
    have hc' := (List.isChain_cons_cons.1 hc).2
    have hlt : cancelLength x y < d := hy y rfl
    have hgy := norm_mul_add_two_mul_cancelLength g y
    rw [cancelLength_eq_of_lt (x := x) (by omega)] at hgy
    have hsurv := two_mul_commonPrefixLength_mul_inv_rev_inv_add_norm g y
    have hyy := (ht.two_mul_cancelLength_le hx hy' hxy).2
    have hpos := ht.norm_pos hy'
    have key := ih (g * y) y (norm y - cancelLength x y) (n + 1) hy'
      (fun u hu => hl u (List.mem_cons_of_mem _ hu)) hc' (by omega) (by omega) (by omega)
      (fun z hz => by
        have := ht.cancelLength_add_cancelLength_lt hx hy' (hl z (List.mem_cons_of_mem _
          (List.mem_of_mem_head? hz))) hxy ((List.isChain_cons.1 hc').1 z hz)
        omega)
    rw [List.length_cons, List.prod_cons, ← mul_assoc]
    omega

/-- **The length property of Nielsen-reduced tuples** (Lyndon–Schupp, Proposition I.2.5): a
product `u₁ ⋯ u_m` of entries of `t` and their inverses with no adjacent `u_k * u_{k+1} = 1` has
reduced length at least `m`. -/
theorem length_le_norm_prod (ht : IsNielsenReduced t) {l : List (FreeGroup α)}
    (hl : ∀ u ∈ l, u ∈ Set.range t ∪ (Set.range t)⁻¹) (hc : l.IsChain fun u v => u * v ≠ 1) :
    l.length ≤ norm l.prod := by
  cases l with
  | nil => simp
  | cons x l =>
    have hx := hl x (List.mem_cons_self ..)
    have := ht.le_norm_mul_prod l x x (norm x) 1 hx (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      hc (by simp [norm]) (by omega) (ht.norm_pos hx) (fun y hy => by
        have := ht.two_mul_cancelLength_le hx (hl y (List.mem_cons_of_mem _
          (List.mem_of_mem_head? hy))) ((List.isChain_cons.1 hc).1 y hy)
        have := ht.norm_pos hx
        omega)
    simpa [add_comm] using this

/-- **Nielsen-reduced tuples are free bases** (Lyndon–Schupp, Proposition I.2.5): the entries of
a Nielsen-reduced tuple `t` freely generate the subgroup they generate, that is
`FreeGroup.lift t` is injective, exactly when no two entries are equal or mutually inverse. -/
theorem injective_lift_iff (ht : IsNielsenReduced t) :
    Function.Injective (lift t) ↔ Function.Injective t ∧ Pairwise fun i j => t i * t j ≠ 1 := by
  classical
  refine ⟨fun h => ⟨fun i j hij => of_injective (h (by simpa using hij)), fun i j _ hmul => ?_⟩,
    fun ⟨hinj, hmul⟩ => (injective_iff_map_eq_one _).2 fun w hw => ?_⟩
  · -- `lift t` sends `of i * of j`, which is not `1` for `i ≠ j`, to `t i * t j`.
    exact of_ne_inv_of i j <| mul_eq_one_iff_eq_inv.1 <|
      (injective_iff_map_eq_one _).1 h _ (by simpa using hmul)
  -- Adjacent letters of a reduced word give signed entries whose product is not `1`.
  have hc : w.toWord.IsChain fun x y =>
      cond x.2 (t x.1) (t x.1)⁻¹ * cond y.2 (t y.1) (t y.1)⁻¹ ≠ 1 := by
    refine isReduced_toWord.imp fun {x y} hred hprod => ?_
    obtain ⟨i, b⟩ := x
    obtain ⟨j, c⟩ := y
    by_cases hij : i = j
    · -- Equal letters have equal signs, and free groups have no elements of order two.
      subst hij
      obtain rfl : b = c := hred rfl
      rw [← sq, pow_eq_one_iff_left two_ne_zero] at hprod
      cases b
      · exact ht.ne_one i (inv_eq_one.1 hprod)
      · exact ht.ne_one i hprod
    · cases b <;> cases c <;> simp only [Bool.cond_false, Bool.cond_true] at hprod
      · exact hmul (Ne.symm hij) (inv_eq_one.1 (by rwa [mul_inv_rev]))
      · exact hij (hinj (inv_mul_eq_one.1 hprod))
      · exact hij (hinj (mul_inv_eq_one.1 hprod))
      · exact hmul hij hprod
  -- So the length property bounds the length of the reduced word of `w` by `norm 1 = 0`.
  have hlen := ht.length_le_norm_prod (l := w.toWord.map fun x => cond x.2 (t x.1) (t x.1)⁻¹)
    (fun u hu => by
      obtain ⟨⟨i, b⟩, -, rfl⟩ := List.mem_map.1 hu
      cases b <;> simp)
    ((List.isChain_map _).2 hc)
  rw [← lift_mk, mk_toWord, hw] at hlen
  simpa using hlen

end IsNielsenReduced

/-- **Nielsen-reduced generating tuples** (Lyndon–Schupp, Proposition I.2.5): a Nielsen-reduced
tuple of `|α|` elements generating `F(α)` consists of the basis elements up to permutation and
inversion. -/
theorem IsNielsenReduced.exists_perm_of_closure_eq_top [Finite α] {t : α → FreeGroup α}
    (ht : IsNielsenReduced t) (hgen : Subgroup.closure (Set.range t) = ⊤) :
    ∃ σ : Equiv.Perm α, ∀ i, t (σ i) = of i ∨ t (σ i) = (of i)⁻¹ := by
  have hex (i : α) : ∃ j, t j = of i ∨ t j = (of i)⁻¹ := by
    obtain ⟨l, hl, hc, hprod⟩ :=
      Subgroup.exists_isChain_prod_eq_of_mem_closure (hgen ▸ Subgroup.mem_top (of i))
    have hlen := ht.length_le_norm_prod hl hc
    rw [hprod, norm_of] at hlen
    match l, hl, hprod with
    | [], _, h => exact absurd h.symm (of_ne_one i)
    | [u], hu, h =>
      rw [List.prod_singleton] at h
      subst h
      rcases hu (of i) (List.mem_singleton_self _) with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨j, .inl hj⟩
      · exact ⟨j, .inr hj⟩
    | _ :: _ :: _, _, _ => simp at hlen
  choose f hf using hex
  have hinj : Function.Injective f := fun i i' h => by
    have h₁ := hf i
    rw [h] at h₁
    rcases h₁ with h₁ | h₁ <;> rcases hf i' with h₂ | h₂ <;> rw [h₁] at h₂
    · exact of_injective h₂
    · exact absurd h₂ (of_ne_inv_of i i')
    · exact absurd h₂ (of_ne_inv_of i' i).symm
    · exact of_injective (inv_injective h₂)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

section Powers

variable {f : ι → α} {n : ι → ℤ}

omit [DecidableEq α] in
/-- The entries of the tuple `i ↦ of (f i) ^ n i` and their inverses are the powers
`of (f i) ^ e` with `|e| = |n i|`. -/
private theorem exists_of_mem_signedEntries_of_zpow {u : FreeGroup α}
    (hu : u ∈ Set.range (fun i => of (f i) ^ n i) ∪ (Set.range fun i => of (f i) ^ n i)⁻¹) :
    ∃ (i : ι) (e : ℤ), e.natAbs = (n i).natAbs ∧ u = of (f i) ^ e := by
  rcases hu with ⟨i, rfl⟩ | ⟨i, hi⟩
  · exact ⟨i, n i, rfl, rfl⟩
  · refine ⟨i, -n i, Int.natAbs_neg _, ?_⟩
    rw [zpow_neg, ← inv_inv u, ← hi]

omit [DecidableEq α] in
/-- Two signed entries of the tuple `i ↦ of (f i) ^ n i`, for `f` injective, that are powers of
the same generator and do not cancel are equal. -/
private theorem eq_of_of_zpow_mul_of_zpow_ne_one (hf : Function.Injective f) {i j : ι} {e e' : ℤ}
    (he : e.natAbs = (n i).natAbs) (he' : e'.natAbs = (n j).natAbs) (hij : f i = f j)
    (h : of (f i) ^ e * of (f j) ^ e' ≠ 1) : e' = e := by
  obtain rfl := hf hij
  rcases Int.natAbs_eq_natAbs_iff.1 (he'.trans he.symm) with h' | rfl
  · exact h'
  · exact absurd (by rw [zpow_neg, mul_inv_cancel]) h

/-- Nothing cancels in the product of two signed entries of the tuple `i ↦ of (f i) ^ n i`, for
`f` injective, unless the product is trivial. -/
private theorem cancelLength_eq_zero_of_mem_signedEntries_of_zpow (hf : Function.Injective f)
    {u v : FreeGroup α}
    (hu : u ∈ Set.range (fun i => of (f i) ^ n i) ∪ (Set.range fun i => of (f i) ^ n i)⁻¹)
    (hv : v ∈ Set.range (fun i => of (f i) ^ n i) ∪ (Set.range fun i => of (f i) ^ n i)⁻¹)
    (huv : u * v ≠ 1) : cancelLength u v = 0 := by
  have h := norm_mul_add_two_mul_cancelLength u v
  obtain ⟨i, e, he, rfl⟩ := exists_of_mem_signedEntries_of_zpow hu
  obtain ⟨j, e', he', rfl⟩ := exists_of_mem_signedEntries_of_zpow hv
  by_cases hij : f i = f j
  · obtain rfl := eq_of_of_zpow_mul_of_zpow_ne_one hf he he' hij huv
    rw [hij] at h ⊢
    rw [← zpow_add] at h
    simp only [norm_of_zpow] at h
    lia
  · rw [norm_of_zpow_mul_of_zpow hij] at h
    simp only [norm_of_zpow] at h
    lia

/-- **Powers of distinct generators are Nielsen reduced**: for an injective `f : ι → α` and
nonzero exponents `n i`, the tuple `i ↦ of (f i) ^ n i` is Nielsen reduced. For instance
`(g₀ ^ 2, g₁)` is Nielsen reduced, although it does not generate `FreeGroup (Fin 2)`. -/
theorem isNielsenReduced_of_zpow (hf : Function.Injective f) (hn : ∀ i, n i ≠ 0) :
    IsNielsenReduced fun i => of (f i) ^ n i := by
  -- Nothing cancels between signed entries whose product is nontrivial, so norms add up.
  refine IsNielsenReduced.mk' (fun i => ?_) (fun u v hu hv huv => ?_)
    (fun u v w hu hv hw huv hvw => ?_)
  · rw [Ne, ← norm_eq_zero, norm_of_zpow, Int.natAbs_eq_zero]
    exact hn i
  · have h := norm_mul_add_two_mul_cancelLength u v
    rw [cancelLength_eq_zero_of_mem_signedEntries_of_zpow hf hu hv huv] at h
    lia
  · have h₁ := cancelLength_eq_zero_of_mem_signedEntries_of_zpow hf hu hv huv
    have h₂ := cancelLength_eq_zero_of_mem_signedEntries_of_zpow hf hv hw hvw
    have hv₀ : 0 < norm v := by
      obtain ⟨j, e, he, rfl⟩ := exists_of_mem_signedEntries_of_zpow hv
      have := hn j
      rw [norm_of_zpow]
      lia
    have h := norm_mul_mul_of_cancelLength_add_lt (x := u) (y := v) (z := w) (by lia)
    lia

/-- The basis of a free group is Nielsen reduced. -/
@[simp]
theorem isNielsenReduced_of : IsNielsenReduced (of : α → FreeGroup α) := by
  simpa using isNielsenReduced_of_zpow (f := id) (n := fun _ => 1) Function.injective_id
    fun _ => one_ne_zero

end Powers

end Reduced

/-! ### Nielsen reduction -/

/-- Membership in the entries of the nontrivial part of a tuple and their inverses. -/
private theorem mem_signedEntries_nontrivialPart_iff {t : ι → FreeGroup α} {u : FreeGroup α} :
    u ∈ signedEntries (nontrivialPart t) ↔
      ∃ i b, t i ≠ 1 ∧ u = cond b (t i) (t i)⁻¹ := by
  constructor
  · rintro (⟨⟨i, hi⟩, rfl⟩ | ⟨⟨i, hi⟩, h⟩)
    · exact ⟨i, true, hi, rfl⟩
    · exact ⟨i, false, hi, by simp [h]⟩
  · rintro ⟨i, b, hi, rfl⟩
    cases b
    · exact .inr ⟨⟨i, hi⟩, by simp⟩
    · exact .inl ⟨⟨i, hi⟩, rfl⟩

section Reduction

variable [DecidableEq α] [DecidableEq ι]

/-- If `u * v` is smaller than `u`, for `u` and `v` signed entries with different indices, then
some entry can be made smaller by elementary Nielsen transformations. -/
private theorem exists_of_entryLt_mul {t : ι → FreeGroup α} {i j : ι} (hij : i ≠ j) (b c : Bool)
    (h : EntryLt (cond b (t i) (t i)⁻¹ * cond c (t j) (t j)⁻¹) (cond b (t i) (t i)⁻¹)) :
    ∃ k x, Relation.ReflTransGen NielsenStep t (Function.update t k x) ∧ EntryLt x (t k) := by
  refine ⟨i, _, reflTransGen_update_cond_mul t hij b c, ?_⟩
  have := (entryLt_cond b).2 h
  cases b <;> simpa using this

/-- In the tie case of Nielsen reduction, where exactly half of `v` cancels in `u * v` and the
other half in `v * w`, one of the moves `u ↦ u * v` and `w ↦ v * w` makes an entry smaller. -/
private theorem exists_of_tie {t : ι → FreeGroup α} {i j k : ι} {b c d : Bool}
    {u v w : FreeGroup α} (hu : cond b (t i) (t i)⁻¹ = u) (hv : cond c (t j) (t j)⁻¹ = v)
    (hw : cond d (t k) (t k)⁻¹ = w) (hv₁ : v ≠ 1) (huv : u * v ≠ 1) (hvw : v * w ≠ 1)
    (h₁ : 2 * cancelLength u v = norm v) (h₂ : 2 * cancelLength v w = norm v)
    (h₃ : 2 * cancelLength u v ≤ norm u) (h₄ : 2 * cancelLength v w ≤ norm w) :
    ∃ l x, Relation.ReflTransGen NielsenStep t (Function.update t l x) ∧ EntryLt x (t l) := by
  have hself := two_mul_cancelLength_self_lt_iff.2 hv₁
  have hij : i ≠ j := by
    rintro rfl
    subst hu hv
    rw [Bool.cond_inv_eq_of_mul_ne_one huv] at h₁ hself
    omega
  have hkj : k ≠ j := by
    rintro rfl
    subst hw hv
    rw [Bool.cond_inv_eq_of_mul_ne_one hvw] at h₂
    omega
  have hne : v⁻¹.toWord.take (cancelLength u v) ≠ v.toWord.take (cancelLength u v) := fun heq => by
    have : cancelLength u v ≤ cancelLength v v := by
      rw [cancelLength_eq_commonPrefixLength v v]
      exact List.le_commonPrefixLength_iff.2
        ⟨by rw [← norm, norm_inv_eq]; omega, by rw [← norm]; omega, heq⟩
    omega
  by_cases hlt : List.Lex LetterLt (v⁻¹.toWord.take (cancelLength u v))
    (v.toWord.take (cancelLength u v))
  · subst hu hv
    exact exists_of_entryLt_mul hij b c (entryLt_mul_of_two_mul_cancelLength_eq h₁ h₃ hlt)
  by_cases hgt : List.Lex LetterLt (v.toWord.take (cancelLength u v))
    (v⁻¹.toWord.take (cancelLength u v))
  · have hc : cancelLength w⁻¹ v⁻¹ = cancelLength u v := by
      rw [cancelLength_inv_inv]
      omega
    have := entryLt_mul_of_two_mul_cancelLength_eq (u := w⁻¹) (v := v⁻¹)
      (by rw [hc, norm_inv_eq]; omega) (by rw [hc, norm_inv_eq]; omega) (by rwa [hc, inv_inv])
    subst hw hv
    rw [Bool.inv_cond_inv, Bool.inv_cond_inv] at this
    exact exists_of_entryLt_mul hkj (!d) (!c) this
  exact absurd (Std.Trichotomous.trichotomous _ _ hlt hgt) hne

/-- If the nontrivial entries satisfy N1 but not N2, some entry can be made smaller. -/
private theorem exists_of_not_norm_add_norm_lt {t : ι → FreeGroup α} {u v w : FreeGroup α}
    (hN1 : NormLeNormMulLeft (signedEntries (nontrivialPart t)))
    (hu : u ∈ signedEntries (nontrivialPart t)) (hv : v ∈ signedEntries (nontrivialPart t))
    (hw : w ∈ signedEntries (nontrivialPart t))
    (huv : u * v ≠ 1) (hvw : v * w ≠ 1) (hle : norm (u * v * w) + norm v ≤ norm u + norm w) :
    ∃ l x, Relation.ReflTransGen NielsenStep t (Function.update t l x) ∧ EntryLt x (t l) := by
  have := hN1 hu hv huv
  have := norm_le_norm_mul_right_of hN1 hu hv huv
  have := hN1 hv hw hvw
  have := norm_le_norm_mul_right_of hN1 hv hw hvw
  have := norm_mul_add_two_mul_cancelLength u v
  have := norm_mul_add_two_mul_cancelLength v w
  have hsum : norm v ≤ cancelLength u v + cancelLength v w := by
    by_contra hlt
    have := norm_mul_mul_of_cancelLength_add_lt (x := u) (y := v) (z := w) (by omega)
    omega
  rw [mem_signedEntries_nontrivialPart_iff] at hu hv hw
  obtain ⟨i, b, -, rfl⟩ := hu
  obtain ⟨j, c, hj, rfl⟩ := hv
  obtain ⟨k, d, -, rfl⟩ := hw
  have hv₁ : cond c (t j) (t j)⁻¹ ≠ 1 := by cases c <;> simpa using hj
  exact exists_of_tie rfl rfl rfl hv₁ huv hvw (by omega) (by omega) (by omega) (by omega)

/-- If the nontrivial entries of `t` are not Nielsen reduced, then some entry of `t` can be made
smaller by elementary Nielsen transformations. -/
private theorem exists_entryLt_of_not_isNielsenReduced {t : ι → FreeGroup α}
    (h : ¬IsNielsenReduced (nontrivialPart t)) :
    ∃ l x, Relation.ReflTransGen NielsenStep t (Function.update t l x) ∧ EntryLt x (t l) := by
  by_cases hN1 : NormLeNormMulLeft (signedEntries (nontrivialPart t))
  · by_contra hcon
    refine h (.mk' (fun i => i.property) hN1 fun _ _ _ hu hv hw huv hvw => ?_)
    by_contra hle
    exact hcon (exists_of_not_norm_add_norm_lt hN1 hu hv hw huv hvw (not_lt.1 hle))
  simp only [NormLeNormMulLeft, not_forall, not_le] at hN1
  obtain ⟨u, v, hu, hv, huv, hlt⟩ := hN1
  rw [mem_signedEntries_nontrivialPart_iff] at hu hv
  obtain ⟨i, b, -, rfl⟩ := hu
  obtain ⟨j, c, -, rfl⟩ := hv
  by_cases hij : i = j
  · subst hij
    have := norm_le_norm_pow (cond b (t i) (t i)⁻¹) two_ne_zero
    rw [Bool.cond_inv_eq_of_mul_ne_one huv] at hlt
    rw [sq] at this
    omega
  exact exists_of_entryLt_mul hij b c (entryLt_of_norm_lt hlt)

/-- **Nielsen reduction** (Lyndon–Schupp, Proposition I.2.2): finitely many elementary Nielsen
transformations carry every finite tuple of elements of a free group to a tuple whose nontrivial
entries form a Nielsen-reduced tuple. -/
theorem exists_reflTransGen_nielsenStep_isNielsenReduced [Finite ι] (t : ι → FreeGroup α) :
    ∃ t', Relation.ReflTransGen NielsenStep t t' ∧
      IsNielsenReduced (fun i : {i // t' i ≠ 1} => t' i) := by
  have hwf : WellFounded (Pi.Lex (WellOrderingRel (α := ι)) (fun {_} => EntryLt (α := α))) :=
    Pi.Lex.wellFounded _ (hs := fun _ => wellFounded_entryLt)
  induction t using hwf.induction with
  | _ t ih =>
    by_cases h : IsNielsenReduced (nontrivialPart t)
    · exact ⟨t, .refl, h⟩
    obtain ⟨k, x, hstep, hlt⟩ := exists_entryLt_of_not_isNielsenReduced h
    obtain ⟨t', ht', hred⟩ := ih (Function.update t k x) ⟨k, fun j hj => by
      rw [Function.update_of_ne]
      rintro rfl
      exact irrefl _ hj, by simpa using hlt⟩
    exact ⟨t', hstep.trans ht', hred⟩

end Reduction

/-! ### Examples in rank two -/

/-- The pair `(g₀ g₁, g₁)` is not Nielsen reduced: N1 fails for `u = g₀ g₁` and `v = g₁⁻¹`, since
`u * v = g₀` is shorter than `u`. -/
example : ¬IsNielsenReduced ![(of 0 * of 1 : FreeGroup (Fin 2)), of 1] := fun h =>
  absurd (h.norm_le_norm_mul_left (u := of 0 * of 1) (v := (of 1)⁻¹) (.inl ⟨0, rfl⟩)
    (.inr ⟨1, rfl⟩) (by decide)) (by decide)

/-- Three elementary Nielsen transformations (invert the second entry, multiply the first entry by
it, invert it back) carry `(g₀ g₁, g₁)` to the basis `(g₀, g₁)`, which is Nielsen reduced by
`TauCeti.FreeGroup.isNielsenReduced_of`. -/
example : Relation.ReflTransGen NielsenStep ![(of 0 * of 1 : FreeGroup (Fin 2)), of 1]
    ![of 0, of 1] := by
  convert NielsenStep.reflTransGen_update_mul_inv ![(of 0 * of 1 : FreeGroup (Fin 2)), of 1]
    (i := 0) (j := 1) (by decide) using 1
  ext k
  fin_cases k <;> simp

/-- The pair `(g₀ ^ 2, g₁)` is Nielsen reduced but is not the basis up to permutation and
inversion, so by `TauCeti.FreeGroup.IsNielsenReduced.exists_perm_of_closure_eq_top` it generates
a proper subgroup: that theorem needs its hypothesis that the tuple generates. -/
example : IsNielsenReduced ![(of 0 : FreeGroup (Fin 2)) ^ 2, of 1] ∧
    Subgroup.closure (Set.range ![(of 0 : FreeGroup (Fin 2)) ^ 2, of 1]) ≠ ⊤ := by
  have ht : IsNielsenReduced ![(of 0 : FreeGroup (Fin 2)) ^ 2, of 1] := by
    convert isNielsenReduced_of_zpow (f := id) (n := ![2, 1]) Function.injective_id (by decide)
      using 1
    ext k
    fin_cases k <;> simp
  refine ⟨ht, fun h => ?_⟩
  have hperm : ¬∃ σ : Equiv.Perm (Fin 2), ∀ i,
      ![(of 0 : FreeGroup (Fin 2)) ^ 2, of 1] (σ i) = of i ∨
        ![(of 0 : FreeGroup (Fin 2)) ^ 2, of 1] (σ i) = (of i)⁻¹ := by
    decide
  exact hperm (ht.exists_perm_of_closure_eq_top h)

end TauCeti.FreeGroup
