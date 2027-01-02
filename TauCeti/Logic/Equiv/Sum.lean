/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Equiv.Sum

/-!
# Equivalences of sum types

For `a : α`, the elements of `α ⊕ β` other than `Sum.inl a` are the disjoint union of the
elements of `α` other than `a` and of `β`. This file records this equivalence,
`Equiv.sumSubtypeNe`, which identifies the columns left after deleting the column `Sum.inl a` of a
matrix whose columns are indexed by `α ⊕ β`.

If `κ` has exactly one element, then for `a : α` there is a bijection `κ ⊕ {x // x ≠ a} ≃ α` sending
`κ` to `a` (`Equiv.exists_sum_subtype_ne`). This splits off one index of a family.

Similarly, if `e : α ≃ β ⊕ γ`, the elements of `α` outside the image of `β` are identified with
`γ` (`Equiv.complRangeSymmInl`). This counts the new elements when `α` is presented as an old part
`β` together with new elements indexed by `γ`, as for the cells of a CW complex built from a
subcomplex by attaching cells.

Dually, for `e : α ⊕ β ≃ γ` the right block `e ∘ Sum.inr` occupies the complement of the left
block (`Equiv.range_comp_inr`).

As a consequence, an equivalence `e : X ⊕ α ≃ X ⊕ β` that fixes `Sum.inl` restricts on the right
summand to `Equiv.sumRestrictRight e he : α ≃ β`, with `⇑e = Sum.map id (e.sumRestrictRight he)`
(`Equiv.coe_eq_sumMap_sumRestrictRight`).

The constructor equations for `Equiv.subtypeSum` compute the equivalence between a subtype of
a sum and the sum of the two restricted subtypes, in both directions.

`Equiv.quotSumLiftRel` splits a quotient of a sum into two quotients when the relation
has no steps between the summands.

The lemmas `Equiv.sumSigmaDistrib_apply_sigmaMap_inl` and `Equiv.sumSigmaDistrib_apply_sigmaMap_inr`
compute Mathlib's `Equiv.sumSigmaDistrib` on the two parts of a disjoint union indexed by a sum,
included by `Sigma.map`. They are not simp lemmas: Mathlib's simp lemma
`Equiv.sumSigmaDistrib_apply` rewrites their left-hand sides first.

`Equiv.sumLeftComm α β γ : α ⊕ (β ⊕ γ) ≃ β ⊕ (α ⊕ γ)` exchanges the first two summands of a
threefold sum, the analogue for `⊕` of `mul_left_comm`. It splits an index type `β ⊕ (α ⊕ γ)`
into the part `α` and the rest `β ⊕ γ`.

`Equiv.sumRightComm` swaps the last two summands of `(α ⊕ β) ⊕ γ`, the right-handed analogue of
Mathlib's `Equiv.sumAssoc` and `Equiv.sumComm`; it is its own inverse up to swapping `β` and `γ`.

`Equiv.sumProdNat α : α ⊕ α × ℕ ≃ α × ℕ` inserts a copy of `α` as the layer `α × {0}`, moving the
layer `n` to the layer `n + 1`.

`Equiv.sumInterleave` regroups four pairs of summands into the sum of their left and right
components, using Mathlib’s four-way commutations. Its application lemmas compute the image of
each summand.

The lemmas `Equiv.sumSumSumComm_apply_inl`, `Equiv.sumSumSumComm_apply_inr`,
`Equiv.sumSumSumComm_apply_sumMap_inl`, and `Equiv.sumSumSumComm_apply_sumMap_inr` compute
Mathlib's `Equiv.sumSumSumComm` on the two summands `α ⊕ β` and `γ ⊕ δ` and on their `Sum.map`
images. They are not simp lemmas: Mathlib's simp lemma `Equiv.sumSumSumComm_apply` rewrites their
left-hand sides first.
-/

public section

namespace Equiv

/-- For a type `κ` with exactly one element and `a : α`, there is a bijection
`κ ⊕ {x // x ≠ a} ≃ α` that sends `κ` to `a` and is the inclusion on `{x // x ≠ a}`. -/
theorem exists_sum_subtype_ne {κ α : Type*} (hκ : Nonempty (Unique κ)) (a : α) :
    ∃ e : κ ⊕ {x : α // x ≠ a} ≃ α, (∀ i, e (Sum.inl i) = a) ∧ ∀ x, e (Sum.inr x) = x.val := by
  classical
  obtain ⟨_⟩ := hκ
  exact ⟨((ofUnique κ {x : α // x = a}).sumCongr (Equiv.refl _)).trans (sumCompl (· = a)),
    fun i ↦ by simp, fun x ↦ by simp⟩

@[simp] theorem subtypeSum_apply_inl {α β : Type*} {p : α ⊕ β → Prop}
    (a : α) (ha : p (Sum.inl a)) :
    subtypeSum (p := p) ⟨Sum.inl a, ha⟩ = Sum.inl ⟨a, ha⟩ :=
  (rfl)

@[simp] theorem subtypeSum_apply_inr {α β : Type*} {p : α ⊕ β → Prop}
    (b : β) (hb : p (Sum.inr b)) :
    subtypeSum (p := p) ⟨Sum.inr b, hb⟩ = Sum.inr ⟨b, hb⟩ :=
  (rfl)

@[simp] theorem subtypeSum_symm_apply_inl {α β : Type*} {p : α ⊕ β → Prop}
    (a : {a // p (Sum.inl a)}) :
    (subtypeSum (p := p)).symm (Sum.inl a) = ⟨Sum.inl a.val, a.property⟩ :=
  (rfl)

@[simp] theorem subtypeSum_symm_apply_inr {α β : Type*} {p : α ⊕ β → Prop}
    (b : {b // p (Sum.inr b)}) :
    (subtypeSum (p := p)).symm (Sum.inr b) = ⟨Sum.inr b.val, b.property⟩ :=
  (rfl)

/-- Forgetting the subtype conditions after splitting a subtype of a sum recovers its value. -/
theorem map_subtypeSum_apply {α β : Type*} {p : α ⊕ β → Prop} (x : {c // p c}) :
    Sum.map Subtype.val Subtype.val (subtypeSum x) = x.val := by
  rcases x with ⟨a | b, h⟩
  · rw [subtypeSum_apply_inl, Sum.map_inl]
  · rw [subtypeSum_apply_inr, Sum.map_inr]

/-- The disjoint union of the elements other than `a` and of `β`, as the subtype of `α ⊕ β` of the
elements other than `Sum.inl a`. -/
def sumSubtypeNe {α β : Type*} (a : α) : ({x // x ≠ a} ⊕ β) ≃ {j : α ⊕ β // j ≠ Sum.inl a} :=
  ((Equiv.subtypeSum (p := (· ≠ Sum.inl a))).trans (Equiv.sumCongr
    (Equiv.subtypeEquivRight fun _ ↦ Sum.inl.inj_iff.not)
    (Equiv.subtypeUnivEquiv fun _ ↦ Sum.inr_ne_inl))).symm

/-- `Equiv.sumSubtypeNe a` sends `Sum.inl x` to `Sum.inl x` and `Sum.inr y` to `Sum.inr y`. -/
@[simp]
theorem coe_sumSubtypeNe_apply {α β : Type*} (a : α) (x : {x // x ≠ a} ⊕ β) :
    (sumSubtypeNe a x : α ⊕ β) = Sum.map Subtype.val id x := by
  rcases x with x | y <;> simp [sumSubtypeNe]

/-- For `e : α ≃ β ⊕ γ`, the elements of `α` outside the image of `β` correspond to `γ`, through
`e`. -/
def complRangeSymmInl {α β γ : Type*} (e : α ≃ β ⊕ γ) : ↥(Set.range (e.symm ∘ Sum.inl))ᶜ ≃ γ :=
  (e.subtypeEquiv fun x ↦ not_congr
    ⟨fun ⟨b, hb⟩ ↦ ⟨b, by rw [← hb, Function.comp_apply, Equiv.apply_symm_apply]⟩,
      fun ⟨b, hb⟩ ↦ ⟨b, by rw [Function.comp_apply, hb, Equiv.symm_apply_apply]⟩⟩).trans <|
    (Set.equivOfEq Set.compl_range_inl).trans (Equiv.Set.rangeInr _ _)

/-- `Equiv.complRangeSymmInl e x` is the `γ`-component of `e x`. -/
@[simp]
theorem inr_complRangeSymmInl_apply {α β γ : Type*} (e : α ≃ β ⊕ γ)
    (x : ↥(Set.range (e.symm ∘ Sum.inl))ᶜ) : Sum.inr (e.complRangeSymmInl x) = e x := by
  rcases hex : e x with b | c
  · exact absurd ⟨b, by rw [Function.comp_apply, ← hex, Equiv.symm_apply_apply]⟩ x.property
  · simp [complRangeSymmInl, Equiv.Set.rangeInr, hex]

/-- The inverse of `Equiv.complRangeSymmInl e` sends `c` to `e.symm (Sum.inr c)`. -/
@[simp]
theorem coe_complRangeSymmInl_symm_apply {α β γ : Type*} (e : α ≃ β ⊕ γ) (c : γ) :
    (e.complRangeSymmInl.symm c : α) = e.symm (Sum.inr c) :=
  (e.symm_apply_eq.2 (by rw [← inr_complRangeSymmInl_apply, apply_symm_apply])).symm

/-- The right block of a bijection from a sum occupies the complement of the left block. -/
theorem range_comp_inr {α β γ : Type*} (e : α ⊕ β ≃ γ) :
    Set.range (e ∘ Sum.inr) = (Set.range (e ∘ Sum.inl))ᶜ := by
  rw [Set.range_comp, Set.range_comp, ← Set.compl_range_inl, e.image_compl]

/-- An equivalence `e : X ⊕ α ≃ X ⊕ β` that fixes `Sum.inl` restricts to an equivalence `α ≃ β`
on the right summand. -/
def sumRestrictRight {X α β : Type*} (e : X ⊕ α ≃ X ⊕ β) (he : ∀ x, e (.inl x) = .inl x) :
    α ≃ β :=
  have hrange : (Set.range (e.symm ∘ Sum.inl : X → X ⊕ α))ᶜ = Set.range Sum.inr := by
    rw [← Set.compl_range_inl]
    congr 1; ext y
    simp only [Set.mem_range, Function.comp_apply]
    exact exists_congr fun x ↦ by rw [e.symm_apply_eq, ← he x, e.injective.eq_iff]
  ((Equiv.Set.rangeInr X α).symm.trans (Set.equivOfEq hrange.symm)).trans e.complRangeSymmInl

/-- `Equiv.sumRestrictRight e he` computes the right summand of `e`. -/
@[simp]
theorem inr_sumRestrictRight_apply {X α β : Type*} (e : X ⊕ α ≃ X ⊕ β)
    (he : ∀ x, e (.inl x) = .inl x) (a : α) :
    Sum.inr (e.sumRestrictRight he a) = e (.inr a) :=
  e.inr_complRangeSymmInl_apply _

/-- An equivalence `e : X ⊕ α ≃ X ⊕ β` fixing `Sum.inl` equals
`Sum.map id (e.sumRestrictRight he)`. -/
theorem coe_eq_sumMap_sumRestrictRight {X α β : Type*} (e : X ⊕ α ≃ X ⊕ β)
    (he : ∀ x, e (.inl x) = .inl x) :
    (e : X ⊕ α → X ⊕ β) = Sum.map id (e.sumRestrictRight he) :=
  funext fun i ↦ i.casesOn he fun a ↦ (e.inr_sumRestrictRight_apply he a).symm

/-- `Equiv.sumSigmaDistrib` sends the part of a disjoint union indexed by `α` to the first
summand. -/
theorem sumSigmaDistrib_apply_sigmaMap_inl {α β : Type*} (t : α ⊕ β → Type*)
    (x : Σ i, t (.inl i)) : sumSigmaDistrib t (Sigma.map Sum.inl (fun _ ↦ id) x) = .inl x :=
  (rfl)

/-- `Equiv.sumSigmaDistrib` sends the part of a disjoint union indexed by `β` to the second
summand. -/
theorem sumSigmaDistrib_apply_sigmaMap_inr {α β : Type*} (t : α ⊕ β → Type*)
    (x : Σ i, t (.inr i)) : sumSigmaDistrib t (Sigma.map Sum.inr (fun _ ↦ id) x) = .inr x :=
  (rfl)

/-- Quotienting a disjoint sum by relations confined to each summand gives the sum of
the corresponding quotients. -/
def quotSumLiftRel {α β : Type*} (r : α → α → Prop) (s : β → β → Prop) :
    Quot (Sum.LiftRel r s) ≃ Quot r ⊕ Quot s where
  toFun := Quot.lift (Sum.map (Quot.mk r) (Quot.mk s)) (by
    intro x y h
    cases h with
    | inl h => exact congrArg Sum.inl (Quot.sound h)
    | inr h => exact congrArg Sum.inr (Quot.sound h))
  invFun := Sum.elim (Quot.map Sum.inl (fun _ _ h ↦ .inl h))
    (Quot.map Sum.inr (fun _ _ h ↦ .inr h))
  left_inv := by rintro ⟨x | x⟩ <;> rfl
  right_inv := by
    rintro (x | x) <;> induction x using Quot.inductionOn <;> rfl

@[simp] theorem quotSumLiftRel_mk_inl {α β : Type*} (r : α → α → Prop) (s : β → β → Prop) (a : α) :
    quotSumLiftRel r s (Quot.mk _ (Sum.inl a)) = Sum.inl (Quot.mk r a) := (rfl)

@[simp] theorem quotSumLiftRel_mk_inr {α β : Type*} (r : α → α → Prop) (s : β → β → Prop) (b : β) :
    quotSumLiftRel r s (Quot.mk _ (Sum.inr b)) = Sum.inr (Quot.mk s b) := (rfl)

@[simp] theorem quotSumLiftRel_symm_inl_mk {α β : Type*}
    (r : α → α → Prop) (s : β → β → Prop) (a : α) :
    (quotSumLiftRel r s).symm (Sum.inl (Quot.mk r a)) = Quot.mk _ (Sum.inl a) := (rfl)

@[simp] theorem quotSumLiftRel_symm_inr_mk {α β : Type*}
    (r : α → α → Prop) (s : β → β → Prop) (b : β) :
    (quotSumLiftRel r s).symm (Sum.inr (Quot.mk s b)) = Quot.mk _ (Sum.inr b) := (rfl)

/-- The equivalence `α ⊕ (β ⊕ γ) ≃ β ⊕ (α ⊕ γ)` exchanging the first two summands. -/
def sumLeftComm (α β γ : Type*) : α ⊕ (β ⊕ γ) ≃ β ⊕ (α ⊕ γ) :=
  (sumAssoc α β γ).symm.trans (((sumComm α β).sumCongr (Equiv.refl γ)).trans (sumAssoc β α γ))

section sumLeftComm

variable {α β γ : Type*}

/-- `Equiv.sumLeftComm` sends the first summand to the middle summand. -/
@[simp]
theorem sumLeftComm_apply_inl (x : α) : sumLeftComm α β γ (.inl x) = .inr (.inl x) :=
  (rfl)

/-- `Equiv.sumLeftComm` sends the middle summand to the first summand. -/
@[simp]
theorem sumLeftComm_apply_inr_inl (y : β) : sumLeftComm α β γ (.inr (.inl y)) = .inl y :=
  (rfl)

/-- `Equiv.sumLeftComm` fixes the last summand. -/
@[simp]
theorem sumLeftComm_apply_inr_inr (z : γ) : sumLeftComm α β γ (.inr (.inr z)) = .inr (.inr z) :=
  (rfl)

/-- `Equiv.sumLeftComm` is its own inverse, up to the order of the first two summands. -/
@[simp]
theorem sumLeftComm_symm : (sumLeftComm α β γ).symm = sumLeftComm β α γ := by
  ext x
  rcases x with x | x | x <;> rfl

end sumLeftComm

section SumRightComm

/-- Swap the last two summands: `(α ⊕ β) ⊕ γ ≃ (α ⊕ γ) ⊕ β`. -/
@[expose] def sumRightComm (α β γ : Type*) : (α ⊕ β) ⊕ γ ≃ (α ⊕ γ) ⊕ β where
  toFun := Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr)
  invFun := Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr)
  left_inv := by rintro ((a | b) | c) <;> rfl
  right_inv := by rintro ((a | c) | b) <;> rfl

variable (α β γ : Type*)

/-- `Equiv.sumRightComm` fixes the first summand. -/
@[simp] theorem sumRightComm_apply_inl_inl (a : α) :
    sumRightComm α β γ (.inl (.inl a)) = .inl (.inl a) := (rfl)

/-- `Equiv.sumRightComm` sends the second summand to the last one. -/
@[simp] theorem sumRightComm_apply_inl_inr (b : β) :
    sumRightComm α β γ (.inl (.inr b)) = .inr b := (rfl)

/-- `Equiv.sumRightComm` sends the last summand to the second one. -/
@[simp] theorem sumRightComm_apply_inr (c : γ) :
    sumRightComm α β γ (.inr c) = .inl (.inr c) := (rfl)

/-- `Equiv.sumRightComm` is inverted by swapping the last two summands back. -/
@[simp] theorem sumRightComm_symm : (sumRightComm α β γ).symm = sumRightComm α γ β := (rfl)

end SumRightComm

section SumProdNat

/-- The bijection `α ⊕ α × ℕ ≃ α × ℕ` that inserts the first summand as the layer `α × {0}` and
moves each layer of the second summand up by one. -/
def sumProdNat (α : Type*) : α ⊕ α × ℕ ≃ α × ℕ where
  toFun := Sum.elim (·, 0) fun x ↦ (x.1, x.2 + 1)
  invFun
    | (a, 0) => .inl a
    | (a, n + 1) => .inr (a, n)
  left_inv := by rintro (a | ⟨a, n⟩) <;> rfl
  right_inv := by rintro ⟨a, _ | n⟩ <;> rfl

variable {α : Type*}

/-- `Equiv.sumProdNat` sends the first summand to the layer `0`. -/
@[simp] theorem sumProdNat_apply_inl (a : α) : sumProdNat α (.inl a) = (a, 0) := (rfl)

/-- `Equiv.sumProdNat` moves the layer `n` of the second summand to the layer `n + 1`. -/
@[simp] theorem sumProdNat_apply_inr (x : α × ℕ) :
    sumProdNat α (.inr x) = (x.1, x.2 + 1) := (rfl)

/-- The inverse of `Equiv.sumProdNat` sends the layer `0` to the first summand. -/
@[simp] theorem sumProdNat_symm_apply_zero (a : α) :
    (sumProdNat α).symm (a, 0) = .inl a := (rfl)

/-- The inverse of `Equiv.sumProdNat` moves the layer `n + 1` to the layer `n` of the second
summand. -/
@[simp] theorem sumProdNat_symm_apply_succ (a : α) (n : ℕ) :
    (sumProdNat α).symm (a, n + 1) = .inr (a, n) := (rfl)

end SumProdNat

section SumInterleave

/-- Regroup four pairs of summands into the sum of their left and right components. -/
def sumInterleave (α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ : Type*) :
    (α₁ ⊕ α₂) ⊕ (β₁ ⊕ β₂) ⊕ (γ₁ ⊕ γ₂) ⊕ (δ₁ ⊕ δ₂) ≃
      (α₁ ⊕ β₁ ⊕ γ₁ ⊕ δ₁) ⊕ (α₂ ⊕ β₂ ⊕ γ₂ ⊕ δ₂) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumSumSumComm _ _ _ _)).trans (Equiv.sumSumSumComm _ _ _ _))).trans
    (Equiv.sumSumSumComm _ _ _ _)

variable (α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ : Type*)

@[simp] theorem sumInterleave_inl_inl (a : α₁) :
    sumInterleave α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ (.inl (.inl a)) =
      .inl (.inl a) := (rfl)

@[simp] theorem sumInterleave_inl_inr (a : α₂) :
    sumInterleave α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ (.inl (.inr a)) =
      .inr (.inl a) := (rfl)

@[simp] theorem sumInterleave_inr_inl_inl (b : β₁) :
    sumInterleave α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ (.inr (.inl (.inl b))) =
      .inl (.inr (.inl b)) := (rfl)

@[simp] theorem sumInterleave_inr_inl_inr (b : β₂) :
    sumInterleave α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ (.inr (.inl (.inr b))) =
      .inr (.inr (.inl b)) := (rfl)

@[simp] theorem sumInterleave_inr_inr_inl_inl (c : γ₁) :
    sumInterleave α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ (.inr (.inr (.inl (.inl c)))) =
      .inl (.inr (.inr (.inl c))) := (rfl)

@[simp] theorem sumInterleave_inr_inr_inl_inr (c : γ₂) :
    sumInterleave α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ (.inr (.inr (.inl (.inr c)))) =
      .inr (.inr (.inr (.inl c))) := (rfl)

@[simp] theorem sumInterleave_inr_inr_inr_inl (d : δ₁) :
    sumInterleave α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ (.inr (.inr (.inr (.inl d)))) =
      .inl (.inr (.inr (.inr d))) := (rfl)

@[simp] theorem sumInterleave_inr_inr_inr_inr (d : δ₂) :
    sumInterleave α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ (.inr (.inr (.inr (.inr d)))) =
      .inr (.inr (.inr (.inr d))) := (rfl)

end SumInterleave

section SumSumSumComm

variable (α β γ δ : Type*)

/-- `Equiv.sumSumSumComm` sends the first summand `α ⊕ β` into `(α ⊕ γ) ⊕ (β ⊕ δ)` via
`Sum.map Sum.inl Sum.inl`. -/
theorem sumSumSumComm_apply_inl (x : α ⊕ β) :
    sumSumSumComm α β γ δ (Sum.inl x) = Sum.map Sum.inl Sum.inl x := by
  cases x <;> rfl

/-- `Equiv.sumSumSumComm` sends the second summand `γ ⊕ δ` into `(α ⊕ γ) ⊕ (β ⊕ δ)` via
`Sum.map Sum.inr Sum.inr`. -/
theorem sumSumSumComm_apply_inr (y : γ ⊕ δ) :
    sumSumSumComm α β γ δ (Sum.inr y) = Sum.map Sum.inr Sum.inr y := by
  cases y <;> rfl

/-- `Equiv.sumSumSumComm` sends `Sum.map Sum.inl Sum.inl x` to the first summand `Sum.inl x`. -/
theorem sumSumSumComm_apply_sumMap_inl (x : α ⊕ γ) :
    sumSumSumComm α β γ δ (Sum.map Sum.inl Sum.inl x) = Sum.inl x := by
  cases x <;> rfl

/-- `Equiv.sumSumSumComm` sends `Sum.map Sum.inr Sum.inr y` to the second summand `Sum.inr y`. -/
theorem sumSumSumComm_apply_sumMap_inr (y : β ⊕ δ) :
    sumSumSumComm α β γ δ (Sum.map Sum.inr Sum.inr y) = Sum.inr y := by
  cases y <;> rfl

end SumSumSumComm

end Equiv
