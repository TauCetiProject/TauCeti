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

This implements TauCetiRoadmap AutomorphismsOfFreeGroups §1.3. Nielsen's theorem, deduced from
it, is in `TauCeti.GroupTheory.FreeGroup.Nielsen.Theorem`.

## Main definitions

* `TauCeti.FreeGroup.NielsenStep`: elementary Nielsen transformations of tuples.
* `TauCeti.FreeGroup.IsNielsenReduced`: Nielsen-reduced tuples (conditions N0–N2).

## Main results

* `TauCeti.FreeGroup.exists_mem_elementaryNielsenSubgroup_of_reflTransGen`: Nielsen
  transformations compose `FreeGroup.lift t` with elementary Nielsen automorphisms.
* `TauCeti.FreeGroup.exists_reflTransGen_nielsenStep_isNielsenReduced`: **Nielsen reduction**;
  finitely many elementary Nielsen transformations make the nontrivial entries of a finite tuple
  Nielsen reduced.
* `TauCeti.FreeGroup.IsNielsenReduced.length_le_norm_prod`: the **length property**; a product
  of `m` entries and inverses of a Nielsen-reduced tuple without adjacent cancelling pairs has
  length at least `m`.
* `TauCeti.FreeGroup.IsNielsenReduced.exists_perm_of_closure_eq_top`: a Nielsen-reduced tuple of
  `|α|` elements generating `F(α)` is the basis up to permutation and inversion.

## References

* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer (1977), Chapter I,
  Propositions 2.2 and 2.5.
-/

public section

open scoped Pointwise

/-! ### Cancellation in products of reduced words -/

namespace FreeGroup

variable {α : Type*}

private theorem of_ne_inv_of (i j : α) : of i ≠ (of j)⁻¹ := by
  classical
  intro h
  simpa [toWord_inv, invRev] using congrArg toWord h


private theorem cond_inv (x : FreeGroup α) (b : Bool) :
    (cond b x x⁻¹)⁻¹ = cond (!b) x x⁻¹ := by
  cases b <;> simp

/-- Two signed copies of the same element with nontrivial product are equal. -/
private theorem cond_eq_of_mul_ne_one {x : FreeGroup α} {b c : Bool}
    (h : cond b x x⁻¹ * cond c x x⁻¹ ≠ 1) : cond c x x⁻¹ = cond b x x⁻¹ := by
  cases b <;> cases c <;> simp_all

private theorem inv_mem_union_inv {G : Type*} [Group G] {R : Set G} {u : G}
    (hu : u ∈ R ∪ R⁻¹) : u⁻¹ ∈ R ∪ R⁻¹ := by
  simpa [or_comm] using hu

/-- Every element of the subgroup generated by `s` is the product of a list of elements of `s` and
their inverses in which no two adjacent factors are mutually inverse. -/
private theorem exists_isChain_prod_eq {G : Type*} [Group G] {s : Set G} {x : G}
    (hx : x ∈ Subgroup.closure s) :
    ∃ l : List G, (∀ u ∈ l, u ∈ s ∪ s⁻¹) ∧ l.IsChain (fun u v => u * v ≠ 1) ∧ l.prod = x := by
  have key (a : G) (ha : a ∈ s ∪ s⁻¹) (l : List G) (hl : ∀ u ∈ l, u ∈ s ∪ s⁻¹)
      (hc : l.IsChain (fun u v => u * v ≠ 1)) :
      ∃ l' : List G, (∀ u ∈ l', u ∈ s ∪ s⁻¹) ∧ l'.IsChain (fun u v => u * v ≠ 1) ∧
        l'.prod = a * l.prod := by
    cases l with
    | nil => exact ⟨[a], by simpa using ha, .singleton a, by simp⟩
    | cons b l =>
      by_cases hab : a * b = 1
      · refine ⟨l, fun u hu => hl u (List.mem_cons_of_mem _ hu), hc.tail, ?_⟩
        rw [List.prod_cons, ← mul_assoc, hab, one_mul]
      · refine ⟨a :: b :: l, ?_, List.isChain_cons_cons.2 ⟨hab, hc⟩, rfl⟩
        exact List.forall_mem_cons.2 ⟨ha, hl⟩
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨[], by simp, .nil, rfl⟩
  | mul_left a ha y _ ih =>
    obtain ⟨l, h₁, h₂, rfl⟩ := ih
    exact key a (.inl ha) l h₁ h₂
  | inv_mul_cancel a ha y _ ih =>
    obtain ⟨l, h₁, h₂, rfl⟩ := ih
    exact key a⁻¹ (.inr (by simpa using ha)) l h₁ h₂

section Cancellation

variable [DecidableEq α]

/-- The number of letters that cancel in the product `x * y`. -/
private def cancelLen (x y : FreeGroup α) : ℕ :=
  List.commonPrefixLength x⁻¹.toWord y.toWord

private theorem norm_mul_add_two_mul_cancelLen (x y : FreeGroup α) :
    norm (x * y) + 2 * cancelLen x y = norm x + norm y := by
  have h := norm_inv_mul_add_two_mul_commonPrefixLength x⁻¹ y
  rwa [inv_inv, norm_inv_eq] at h

/-- The part of `y` that survives in `x * y` is a suffix of the reduced word of `x * y`. -/
private theorem two_mul_commonPrefixLength_inv_mul_inv (x y : FreeGroup α) :
    2 * List.commonPrefixLength (x * y)⁻¹.toWord y⁻¹.toWord + norm x = norm (x * y) + norm y := by
  have h := norm_inv_mul_add_two_mul_commonPrefixLength (x * y)⁻¹ y⁻¹
  rw [inv_inv, mul_inv_cancel_right, norm_inv_eq, norm_inv_eq] at h
  omega

/-- If the reduced word of `g` ends with more of the reduced word of `x` than cancels in `x * y`,
then the cancellation in `g * y` is the same as in `x * y`. -/
private theorem cancelLen_eq_of_lt {g x y : FreeGroup α}
    (h : cancelLen x y < List.commonPrefixLength g⁻¹.toWord x⁻¹.toWord) :
    cancelLen g y = cancelLen x y := by
  unfold cancelLen at *
  have h₁ := List.min_commonPrefixLength_le g⁻¹.toWord x⁻¹.toWord y.toWord
  have h₂ := List.min_commonPrefixLength_le x⁻¹.toWord g⁻¹.toWord y.toWord
  rw [List.commonPrefixLength_comm x⁻¹.toWord g⁻¹.toWord] at h₂
  omega

/-- If `y` is not used up by the cancellations in `x * y` and in `y * z`, these are the only
cancellations in `x * y * z`. -/
private theorem norm_mul_mul_of_lt {x y z : FreeGroup α}
    (h : cancelLen x y + cancelLen y z < norm y) :
    norm (x * y * z) + 2 * cancelLen x y + 2 * cancelLen y z = norm x + norm y + norm z := by
  have h₁ := norm_mul_add_two_mul_cancelLen x y
  have h₂ := two_mul_commonPrefixLength_inv_mul_inv x y
  have h₃ := norm_mul_add_two_mul_cancelLen (x * y) z
  rw [cancelLen_eq_of_lt (g := x * y) (x := y) (by omega)] at h₃
  omega

/-- If the cancellations in `x * y` and in `y * z` use up `y`, then
`norm (x * y * z) ≤ norm x - norm y + norm z`. -/
private theorem norm_mul_mul_add_le {x y z : FreeGroup α}
    (h : norm y ≤ cancelLen x y + cancelLen y z) :
    norm (x * y * z) + norm y ≤ norm x + norm z := by
  have h₁ := norm_mul_add_two_mul_cancelLen x y
  have h₂ := two_mul_commonPrefixLength_inv_mul_inv x y
  have h₃ := norm_mul_add_two_mul_cancelLen (x * y) z
  have h₄ := List.min_commonPrefixLength_le (x * y)⁻¹.toWord y⁻¹.toWord z.toWord
  unfold cancelLen at *
  omega

/-- Less than half of a nontrivial element cancels against itself in its square. -/
private theorem two_mul_cancelLen_self_lt {x : FreeGroup α} (hx : x ≠ 1) :
    2 * cancelLen x x < norm x := by
  have h₁ := norm_pow_eq x one_pos
  have h₂ := norm_pow_eq x two_pos
  have h₃ := length_reduceCyclically_toWord_pos_iff.2 hx
  have h₄ := norm_mul_add_two_mul_cancelLen x x
  rw [pow_one] at h₁
  rw [← sq] at h₄
  omega

/-- The first half of N1 for a symmetric set implies the second half. -/
private theorem norm_le_norm_mul_right_of {R : Set (FreeGroup α)}
    (hN1 : ∀ x y, x ∈ R ∪ R⁻¹ → y ∈ R ∪ R⁻¹ → x * y ≠ 1 → norm x ≤ norm (x * y))
    {x y : FreeGroup α} (hx : x ∈ R ∪ R⁻¹) (hy : y ∈ R ∪ R⁻¹) (hxy : x * y ≠ 1) :
    norm y ≤ norm (x * y) := by
  have := hN1 y⁻¹ x⁻¹ (inv_mem_union_inv hy) (inv_mem_union_inv hx)
    (by rwa [← mul_inv_rev, inv_ne_one])
  rwa [← mul_inv_rev, norm_inv_eq, norm_inv_eq] at this

/-- For words of the same length, the lexicographic order is preserved by appending arbitrary
words. -/
private theorem lex_append_of_length_eq {β : Type*} {r : β → β → Prop} {A B : List β}
    (Z Z' : List β) (h : List.Lex r B A) (hl : B.length = A.length) :
    List.Lex r (B ++ Z) (A ++ Z') := by
  induction h with
  | nil => simp at hl
  | cons _ ih => exact .cons (ih (by simpa using hl))
  | rel h => exact .rel h

/-- Replacing a prefix `A` of a word by a lexicographically smaller word `B` of the same length
makes every long enough prefix smaller in the shortlex order. -/
private theorem shortlex_take_append {β : Type*} {r : β → β → Prop} {A B : List β} (Z : List β)
    {k : ℕ} (h : List.Lex r B A) (hl : B.length = A.length) (hk : A.length ≤ k) :
    List.Shortlex r ((B ++ Z).take k) ((A ++ Z).take k) := by
  refine List.Shortlex.of_lex (by simp [hl]) ?_
  rw [List.take_append, List.take_append, List.take_of_length_le (hl ▸ hk),
    List.take_of_length_le hk, hl]
  exact lex_append_of_length_eq _ _ h hl

/-- Up to the cancellation length, `x⁻¹` and `y` have the same reduced word. -/
private theorem take_cancelLen (x y : FreeGroup α) :
    x⁻¹.toWord.take (cancelLen x y) = y.toWord.take (cancelLen x y) :=
  List.take_commonPrefixLength_eq _ _

/-- The reduced word of `x * y` arises by cancelling `cancelLen x y` letters at the junction. -/
private theorem toWord_mul_eq (x y : FreeGroup α) :
    (x * y).toWord = invRev (x⁻¹.toWord.drop (cancelLen x y)) ++ y.toWord.drop (cancelLen x y) := by
  have hX : IsReduced (x⁻¹.toWord.drop (cancelLen x y)) :=
    isReduced_toWord.infix (List.drop_suffix _ _).isInfix
  have hY : IsReduced (y.toWord.drop (cancelLen x y)) :=
    isReduced_toWord.infix (List.drop_suffix _ _).isInfix
  have hhead : ∀ a ∈ (x⁻¹.toWord.drop (cancelLen x y)).head?,
      a ∉ (y.toWord.drop (cancelLen x y)).head? := by
    intro a ha hb
    rw [List.head?_drop, Option.mem_def] at ha hb
    have hle : cancelLen x y + 1 ≤ cancelLen x y := List.le_commonPrefixLength_iff.2
      ⟨List.getElem?_eq_some_iff.1 ha |>.1, List.getElem?_eq_some_iff.1 hb |>.1, by
        rw [List.take_add_one, List.take_add_one, ha, hb, take_cancelLen]⟩
    omega
  have key (P X Y : List (α × Bool)) : (mk (P ++ X))⁻¹ * mk (P ++ Y) = mk (invRev X ++ Y) := by
    rw [← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have hxy : x * y = (mk (x⁻¹.toWord.take (cancelLen x y) ++ x⁻¹.toWord.drop (cancelLen x y)))⁻¹ *
      mk (x⁻¹.toWord.take (cancelLen x y) ++ y.toWord.drop (cancelLen x y)) := by
    rw [List.take_append_drop, take_cancelLen, List.take_append_drop, mk_toWord, mk_toWord,
      inv_inv]
  rw [hxy, key, toWord_mk, (isReduced_invRev_append hX hY hhead).reduce_eq]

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
  simp only [EntryLt, InvImage, halfKey, Prod.lex_def, norm_inv_eq, inv_inv]
  exact or_congr Iff.rfl (and_congr Iff.rfl (Prod.gameAdd_swap_swap_mk _ _ _ _ _ _))

private theorem entryLt_cond {x y : FreeGroup α} (b : Bool) :
    EntryLt (cond b x x⁻¹) (cond b y y⁻¹) ↔ EntryLt x y := by
  cases b
  · exact entryLt_inv_inv
  · rfl

/-- **The tie-breaking move.** If exactly half of `v` cancels in `u * v`, and the left half of
`v⁻¹` is smaller than that of `v`, then `u * v` is smaller than `u`: it has the same length and
the same left half, while the left half of its inverse is smaller. -/
private theorem entryLt_mul_of_two_mul_cancelLen_eq {u v : FreeGroup α}
    (h₁ : 2 * cancelLen u v = norm v) (h₂ : 2 * cancelLen u v ≤ norm u)
    (hlex : List.Lex LetterLt (v⁻¹.toWord.take (cancelLen u v)) (v.toWord.take (cancelLen u v))) :
    EntryLt (u * v) u := by
  have hn := norm_mul_add_two_mul_cancelLen u v
  have hw := toWord_mul_eq u v
  have hu : u.toWord = invRev (u⁻¹.toWord.drop (cancelLen u v)) ++
      invRev (u⁻¹.toWord.take (cancelLen u v)) := by
    rw [← invRev_append, List.take_append_drop, ← toWord_inv, inv_inv]
  have hv : v⁻¹.toWord.take (cancelLen u v) = invRev (v.toWord.drop (cancelLen u v)) := by
    rw [toWord_inv, ← List.take_append_drop (cancelLen u v) v.toWord, invRev_append,
      List.take_append_drop, List.take_left' (by simp [norm] at h₁ ⊢; omega)]
  have hX : (invRev (u⁻¹.toWord.drop (cancelLen u v))).length = norm u - cancelLen u v := by
    simp [norm]
  have hfst : (u * v).toWord.take (norm u / 2) = u.toWord.take (norm u / 2) := by
    rw [hw, hu, List.take_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]
  simp only [EntryLt, InvImage, halfKey]
  rw [show norm (u * v) = norm u by omega, hfst]
  refine Prod.Lex.right _ (Prod.GameAdd.snd ?_)
  rw [toWord_inv (u * v), hw, invRev_append, invRev_invRev, ← hv]
  conv_rhs => rw [← List.take_append_drop (cancelLen u v) u⁻¹.toWord, take_cancelLen]
  have hc : cancelLen u v ≤ v.toWord.length := by simp only [norm] at h₁; omega
  exact shortlex_take_append _ hlex (by simp [hc]) (by simp [hc]; omega)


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

/-- `t i ↦ t i * (t j)⁻¹` is a composite of elementary Nielsen transformations. -/
private theorem reflTransGen_update_mul_inv (t : ι → FreeGroup α) {i j : ι} (hij : i ≠ j) :
    Relation.ReflTransGen NielsenStep t (Function.update t i (t i * (t j)⁻¹)) := by
  have h₁ := NielsenStep.inv t j
  have h₂ := NielsenStep.mul (Function.update t j (t j)⁻¹) hij
  have h₃ := NielsenStep.inv (Function.update (Function.update t j (t j)⁻¹) i
    (Function.update t j (t j)⁻¹ i * Function.update t j (t j)⁻¹ j)) j
  convert ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃ using 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [Function.update_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Function.update_of_ne hki]
    · simp [Function.update_of_ne hki, Function.update_of_ne hkj]

/-- `t i ↦ t i * (t j)^{±1}` is a composite of elementary Nielsen transformations. -/
private theorem reflTransGen_update_mul_cond (t : ι → FreeGroup α) {i j : ι} (hij : i ≠ j)
    (c : Bool) :
    Relation.ReflTransGen NielsenStep t
      (Function.update t i (t i * cond c (t j) (t j)⁻¹)) := by
  cases c
  · exact reflTransGen_update_mul_inv t hij
  · exact .single (.mul t hij)

/-- For `u = (t i)^{±1}` and `v = (t j)^{±1}`, `j ≠ i`, the entry `t i` can be replaced by
`(u * v)^{±1}`, with the sign that makes it `u * v` when `u = t i`. -/
private theorem reflTransGen_update_cond_mul (t : ι → FreeGroup α) {i j : ι} (hij : i ≠ j)
    (b c : Bool) :
    Relation.ReflTransGen NielsenStep t (Function.update t i
      (cond b (cond b (t i) (t i)⁻¹ * cond c (t j) (t j)⁻¹)
        (cond b (t i) (t i)⁻¹ * cond c (t j) (t j)⁻¹)⁻¹)) := by
  cases b
  · have h₁ := NielsenStep.inv t i
    have h₂ := reflTransGen_update_mul_cond (Function.update t i (t i)⁻¹) hij c
    have h₃ := NielsenStep.inv (Function.update (Function.update t i (t i)⁻¹) i
      (Function.update t i (t i)⁻¹ i * cond c (Function.update t i (t i)⁻¹ j)
        (Function.update t i (t i)⁻¹ j)⁻¹)) i
    convert ((Relation.ReflTransGen.single h₁).trans h₂).tail h₃ using 1
    funext k
    by_cases hki : k = i
    · subst hki; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne hki]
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

namespace IsNielsenReduced

variable {t : ι → FreeGroup α}

/-- The entries of a Nielsen-reduced tuple and their inverses are nontrivial. -/
theorem ne_one_of_mem (ht : IsNielsenReduced t) {u : FreeGroup α}
    (hu : u ∈ Set.range t ∪ (Set.range t)⁻¹) : u ≠ 1 := by
  rcases hu with ⟨i, rfl⟩ | ⟨i, hi⟩
  · exact ht.ne_one i
  · rw [Ne, ← inv_eq_one, ← hi]
    exact ht.ne_one i

private theorem two_mul_cancelLen_le (ht : IsNielsenReduced t) {u v : FreeGroup α}
    (hu : u ∈ Set.range t ∪ (Set.range t)⁻¹) (hv : v ∈ Set.range t ∪ (Set.range t)⁻¹)
    (huv : u * v ≠ 1) : 2 * cancelLen u v ≤ norm u ∧ 2 * cancelLen u v ≤ norm v := by
  have := norm_mul_add_two_mul_cancelLen u v
  have := ht.norm_le_norm_mul_left hu hv huv
  have := ht.norm_le_norm_mul_right hu hv huv
  omega

private theorem cancelLen_add_cancelLen_lt (ht : IsNielsenReduced t) {u v w : FreeGroup α}
    (hu : u ∈ Set.range t ∪ (Set.range t)⁻¹) (hv : v ∈ Set.range t ∪ (Set.range t)⁻¹)
    (hw : w ∈ Set.range t ∪ (Set.range t)⁻¹) (huv : u * v ≠ 1) (hvw : v * w ≠ 1) :
    cancelLen u v + cancelLen v w < norm v := by
  by_contra h
  have := norm_mul_mul_add_le (x := u) (z := w) (not_lt.1 h)
  have := ht.norm_add_norm_lt hu hv hw huv hvw
  omega

private theorem norm_pos (ht : IsNielsenReduced t) {u : FreeGroup α}
    (hu : u ∈ Set.range t ∪ (Set.range t)⁻¹) : 0 < norm u :=
  Nat.pos_of_ne_zero (mt norm_eq_zero.1 (ht.ne_one_of_mem hu))

/-- The inductive step of the length property: `g` is a product of `n` factors ending with `x`,
of which the last `d` letters survive in `g`. -/
private theorem le_norm_mul_prod (ht : IsNielsenReduced t) (l : List (FreeGroup α)) :
    ∀ (g x : FreeGroup α) (d n : ℕ), x ∈ Set.range t ∪ (Set.range t)⁻¹ →
      (∀ u ∈ l, u ∈ Set.range t ∪ (Set.range t)⁻¹) → (x :: l).IsChain (fun u v => u * v ≠ 1) →
      d ≤ List.commonPrefixLength g⁻¹.toWord x⁻¹.toWord → n + d ≤ norm g + 1 → 1 ≤ d →
      (∀ y ∈ l.head?, cancelLen x y < d) → n + l.length ≤ norm (g * l.prod) := by
  induction l with
  | nil => intro g x d n _ _ _ _ h _ _; simp only [List.length_nil, List.prod_nil, mul_one]; omega
  | cons y l ih =>
    intro g x d n hx hl hc hd hn _ hy
    have hxy : x * y ≠ 1 := (List.isChain_cons_cons.1 hc).1
    have hy' : y ∈ Set.range t ∪ (Set.range t)⁻¹ := hl y (List.mem_cons_self ..)
    have hc' := (List.isChain_cons_cons.1 hc).2
    have hlt : cancelLen x y < d := hy y rfl
    have hgy := norm_mul_add_two_mul_cancelLen g y
    rw [cancelLen_eq_of_lt (x := x) (by omega)] at hgy
    have hsurv := two_mul_commonPrefixLength_inv_mul_inv g y
    have hyy := (ht.two_mul_cancelLen_le hx hy' hxy).2
    have hpos := ht.norm_pos hy'
    have key := ih (g * y) y (norm y - cancelLen x y) (n + 1) hy'
      (fun u hu => hl u (List.mem_cons_of_mem _ hu)) hc' (by omega) (by omega) (by omega)
      (fun z hz => by
        have := ht.cancelLen_add_cancelLen_lt hx hy' (hl z (List.mem_cons_of_mem _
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
        have := ht.two_mul_cancelLen_le hx (hl y (List.mem_cons_of_mem _
          (List.mem_of_mem_head? hy))) ((List.isChain_cons.1 hc).1 y hy)
        have := ht.norm_pos hx
        omega)
    simpa [add_comm] using this


end IsNielsenReduced

/-- **Nielsen-reduced generating tuples** (Lyndon–Schupp, Proposition I.2.5): a Nielsen-reduced
tuple of `|ι|` elements generating `F_ι` consists of the basis elements up to permutation and
inversion. -/
theorem IsNielsenReduced.exists_perm_of_closure_eq_top [Finite α] {t : α → FreeGroup α}
    (ht : IsNielsenReduced t) (hgen : Subgroup.closure (Set.range t) = ⊤) :
    ∃ σ : Equiv.Perm α, ∀ i, t (σ i) = of i ∨ t (σ i) = (of i)⁻¹ := by
  have hex (i : α) : ∃ j, t j = of i ∨ t j = (of i)⁻¹ := by
    obtain ⟨l, hl, hc, hprod⟩ := exists_isChain_prod_eq (hgen ▸ Subgroup.mem_top (of i))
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

end Reduced

/-! ### Nielsen reduction -/

/-- Membership in the entries of the nontrivial part of a tuple and their inverses. -/
private theorem mem_range_subtype_iff {t : ι → FreeGroup α} {u : FreeGroup α} :
    u ∈ Set.range (fun i : {i // t i ≠ 1} => t i) ∪
        (Set.range fun i : {i // t i ≠ 1} => t i)⁻¹ ↔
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
    (h₁ : 2 * cancelLen u v = norm v) (h₂ : 2 * cancelLen v w = norm v)
    (h₃ : 2 * cancelLen u v ≤ norm u) (h₄ : 2 * cancelLen v w ≤ norm w) :
    ∃ l x, Relation.ReflTransGen NielsenStep t (Function.update t l x) ∧ EntryLt x (t l) := by
  have hself := two_mul_cancelLen_self_lt hv₁
  have hij : i ≠ j := by
    rintro rfl
    subst hu hv
    rw [cond_eq_of_mul_ne_one huv] at h₁ hself
    omega
  have hkj : k ≠ j := by
    rintro rfl
    subst hw hv
    rw [cond_eq_of_mul_ne_one hvw] at h₂
    omega
  have hne : v⁻¹.toWord.take (cancelLen u v) ≠ v.toWord.take (cancelLen u v) := fun heq => by
    have : cancelLen u v ≤ cancelLen v v := List.le_commonPrefixLength_iff.2
      ⟨by rw [← norm, norm_inv_eq]; omega, by rw [← norm]; omega, heq⟩
    omega
  by_cases hlt : List.Lex LetterLt (v⁻¹.toWord.take (cancelLen u v))
    (v.toWord.take (cancelLen u v))
  · subst hu hv
    exact exists_of_entryLt_mul hij b c (entryLt_mul_of_two_mul_cancelLen_eq h₁ h₃ hlt)
  by_cases hgt : List.Lex LetterLt (v.toWord.take (cancelLen u v))
    (v⁻¹.toWord.take (cancelLen u v))
  · have hc : cancelLen w⁻¹ v⁻¹ = cancelLen u v := by
      rw [cancelLen, inv_inv, List.commonPrefixLength_comm, ← cancelLen]
      omega
    have := entryLt_mul_of_two_mul_cancelLen_eq (u := w⁻¹) (v := v⁻¹)
      (by rw [hc, norm_inv_eq]; omega) (by rw [hc, norm_inv_eq]; omega) (by rwa [hc, inv_inv])
    subst hw hv
    rw [cond_inv, cond_inv] at this
    exact exists_of_entryLt_mul hkj (!d) (!c) this
  exact absurd (Std.Trichotomous.trichotomous _ _ hlt hgt) hne

/-- If the nontrivial entries satisfy N1 but not N2, some entry can be made smaller. -/
private theorem exists_of_not_norm_add_norm_lt {t : ι → FreeGroup α} {u v w : FreeGroup α}
    (hN1 : ∀ x y, x ∈ Set.range (fun i : {i // t i ≠ 1} => t i) ∪
        (Set.range fun i : {i // t i ≠ 1} => t i)⁻¹ →
      y ∈ Set.range (fun i : {i // t i ≠ 1} => t i) ∪
        (Set.range fun i : {i // t i ≠ 1} => t i)⁻¹ → x * y ≠ 1 → norm x ≤ norm (x * y))
    (hu : u ∈ Set.range (fun i : {i // t i ≠ 1} => t i) ∪
        (Set.range fun i : {i // t i ≠ 1} => t i)⁻¹)
    (hv : v ∈ Set.range (fun i : {i // t i ≠ 1} => t i) ∪
        (Set.range fun i : {i // t i ≠ 1} => t i)⁻¹)
    (hw : w ∈ Set.range (fun i : {i // t i ≠ 1} => t i) ∪
        (Set.range fun i : {i // t i ≠ 1} => t i)⁻¹)
    (huv : u * v ≠ 1) (hvw : v * w ≠ 1) (hle : norm (u * v * w) + norm v ≤ norm u + norm w) :
    ∃ l x, Relation.ReflTransGen NielsenStep t (Function.update t l x) ∧ EntryLt x (t l) := by
  have := hN1 u v hu hv huv
  have := norm_le_norm_mul_right_of hN1 hu hv huv
  have := hN1 v w hv hw hvw
  have := norm_le_norm_mul_right_of hN1 hv hw hvw
  have := norm_mul_add_two_mul_cancelLen u v
  have := norm_mul_add_two_mul_cancelLen v w
  have hsum : norm v ≤ cancelLen u v + cancelLen v w := by
    by_contra hlt
    have := norm_mul_mul_of_lt (x := u) (y := v) (z := w) (by omega)
    omega
  rw [mem_range_subtype_iff] at hu hv hw
  obtain ⟨i, b, -, rfl⟩ := hu
  obtain ⟨j, c, hj, rfl⟩ := hv
  obtain ⟨k, d, -, rfl⟩ := hw
  have hv₁ : cond c (t j) (t j)⁻¹ ≠ 1 := by cases c <;> simpa using hj
  exact exists_of_tie rfl rfl rfl hv₁ huv hvw (by omega) (by omega) (by omega) (by omega)

/-- If the nontrivial entries of `t` are not Nielsen reduced, then some entry of `t` can be made
smaller by elementary Nielsen transformations. -/
private theorem exists_entryLt_of_not_isNielsenReduced {t : ι → FreeGroup α}
    (h : ¬IsNielsenReduced (fun i : {i // t i ≠ 1} => t i)) :
    ∃ l x, Relation.ReflTransGen NielsenStep t (Function.update t l x) ∧ EntryLt x (t l) := by
  by_cases hN1 : ∀ x y, x ∈ Set.range (fun i : {i // t i ≠ 1} => t i) ∪
        (Set.range fun i : {i // t i ≠ 1} => t i)⁻¹ →
      y ∈ Set.range (fun i : {i // t i ≠ 1} => t i) ∪
        (Set.range fun i : {i // t i ≠ 1} => t i)⁻¹ → x * y ≠ 1 → norm x ≤ norm (x * y)
  · by_contra hcon
    refine h ⟨fun i => i.property, fun hu hv huv => hN1 _ _ hu hv huv, fun hu hv huv => ?_,
      fun hu hv hw huv hvw => ?_⟩
    · exact norm_le_norm_mul_right_of hN1 hu hv huv
    · by_contra hle
      exact hcon (exists_of_not_norm_add_norm_lt hN1 hu hv hw huv hvw (not_lt.1 hle))
  push Not at hN1
  obtain ⟨u, v, hu, hv, huv, hlt⟩ := hN1
  rw [mem_range_subtype_iff] at hu hv
  obtain ⟨i, b, -, rfl⟩ := hu
  obtain ⟨j, c, -, rfl⟩ := hv
  by_cases hij : i = j
  · subst hij
    have := norm_le_norm_pow (cond b (t i) (t i)⁻¹) two_ne_zero
    rw [cond_eq_of_mul_ne_one huv] at hlt
    rw [sq] at this
    omega
  exact exists_of_entryLt_mul hij b c (entryLt_of_norm_lt hlt)

/-- **Nielsen reduction** (Lyndon–Schupp, Proposition I.2.2): finitely many elementary Nielsen
transformations carry every finite tuple of elements of a free group to a tuple whose nontrivial
entries form a Nielsen-reduced tuple. Each transformation decreases the length of one entry or,
keeping its length, decreases the left half of the entry or of its inverse in a fixed shortlex
order. -/
theorem exists_reflTransGen_nielsenStep_isNielsenReduced [Finite ι] (t : ι → FreeGroup α) :
    ∃ t', Relation.ReflTransGen NielsenStep t t' ∧
      IsNielsenReduced (fun i : {i // t' i ≠ 1} => t' i) := by
  have hwf : WellFounded (Pi.Lex (WellOrderingRel (α := ι)) (fun {_} => EntryLt (α := α))) :=
    Pi.Lex.wellFounded _ (hs := fun _ => wellFounded_entryLt)
  induction t using hwf.induction with
  | _ t ih =>
    by_cases h : IsNielsenReduced (fun i : {i // t i ≠ 1} => t i)
    · exact ⟨t, .refl, h⟩
    obtain ⟨k, x, hstep, hlt⟩ := exists_entryLt_of_not_isNielsenReduced h
    obtain ⟨t', ht', hred⟩ := ih (Function.update t k x) ⟨k, fun j hj => by
      rw [Function.update_of_ne]
      rintro rfl
      exact irrefl _ hj, by simpa using hlt⟩
    exact ⟨t', hstep.trans ht', hred⟩

end Reduction

end TauCeti.FreeGroup
