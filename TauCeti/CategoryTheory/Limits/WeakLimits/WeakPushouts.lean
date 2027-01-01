/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakPullbacks

/-!
# Weak pushouts

A commutative square is a weak pushout if every pair of morphisms out of its two middle objects
that agree on the source factors, not necessarily uniquely, through its corner. Equivalently, it is
a weak pullback in the opposite category, which is the definition; this follows the treatment of
weak cokernels in `TauCeti.CategoryTheory.Limits.WeakLimits.WeakCokernels`. The homotopy pushouts of
spaces are weak pushouts, and in general not pushouts, in the homotopy category.

## Main declarations

* `TauCeti.IsWeakPushout f g i j`: the square with `f ≫ i = g ≫ j` is a weak pushout.
* `TauCeti.isWeakPushout_iff`: the characterization by commutativity and factorization.
* `CategoryTheory.IsPushout.isWeakPushout`: pushout squares are weak pushouts.
* `TauCeti.exists_isWeakPushout`: a span is completed to a weak pushout if its opposite has a weak
  pullback, for instance if the opposite category has weak pullbacks.
* `TauCeti.hasWeakPullbacks_op_of_forall_exists_isWeakPushout`: weak pushouts of all spans give the
  weak pullbacks of the opposite category.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

variable {C : Type*} [Category* C] {A B B' P : C}

/-- The square `f ≫ i = g ≫ j` is a **weak pushout** if its opposite is a weak pullback. -/
def IsWeakPushout (f : A ⟶ B) (g : A ⟶ B') (i : B ⟶ P) (j : B' ⟶ P) : Prop :=
  ∃ w : i.op ≫ f.op = j.op ≫ g.op, Nonempty (IsWeakLimit (PullbackCone.mk i.op j.op w))

variable {f : A ⟶ B} {g : A ⟶ B'} {i : B ⟶ P} {j : B' ⟶ P}

/-- A square is a weak pushout exactly when the opposite pullback cone is weakly limiting. -/
theorem isWeakPushout_def :
    IsWeakPushout f g i j ↔ ∃ w : i.op ≫ f.op = j.op ≫ g.op,
      Nonempty (IsWeakLimit (PullbackCone.mk i.op j.op w)) :=
  Iff.rfl

/-- A square is a weak pushout exactly when it commutes and every pair of morphisms out of `B` and
`B'` which agree on `A` factors through `P`. -/
theorem isWeakPushout_iff :
    IsWeakPushout f g i j ↔ f ≫ i = g ≫ j ∧
      ∀ ⦃Z : C⦄ (b : B ⟶ Z) (b' : B' ⟶ Z), f ≫ b = g ≫ b' →
        ∃ d : P ⟶ Z, i ≫ d = b ∧ j ≫ d = b' := by
  refine ⟨fun ⟨w, ⟨h⟩⟩ ↦ ⟨Quiver.Hom.op_inj (by simpa using w), fun Z b b' hb ↦ ?_⟩,
    fun ⟨w, h⟩ ↦ ⟨by simp only [← op_comp, w], ⟨PullbackCone.isWeakLimitAux' _ fun s ↦ ?_⟩⟩⟩
  · obtain ⟨l, hl, hl'⟩ := PullbackCone.IsWeakLimit.lift' h b.op b'.op
      (by simp only [← op_comp, hb])
    exact ⟨l.unop, Quiver.Hom.op_inj (by simpa using hl), Quiver.Hom.op_inj (by simpa using hl')⟩
  · have hd := h s.fst.unop s.snd.unop
      (Quiver.Hom.op_inj (by simpa using PullbackCone.condition s))
    exact ⟨hd.choose.op, Quiver.Hom.unop_inj (by simpa using hd.choose_spec.1),
      Quiver.Hom.unop_inj (by simpa using hd.choose_spec.2)⟩

/-- A pushout square is a weak pushout. -/
theorem _root_.CategoryTheory.IsPushout.isWeakPushout (h : IsPushout f g i j) :
    IsWeakPushout f g i j :=
  isWeakPushout_iff.2 ⟨h.w, fun _ b b' hb ↦
    ⟨h.desc b b' hb, h.inl_desc b b' hb, h.inr_desc b b' hb⟩⟩

namespace IsWeakPushout

/-- A weak pushout square commutes. -/
@[reassoc]
theorem w (h : IsWeakPushout f g i j) : f ≫ i = g ≫ j :=
  (isWeakPushout_iff.1 h).1

/-- Two morphisms that agree on the source factor through the corner of a weak pushout. -/
theorem exists_desc (h : IsWeakPushout f g i j) {Z : C} (b : B ⟶ Z) (b' : B' ⟶ Z)
    (hb : f ≫ b = g ≫ b') : ∃ d : P ⟶ Z, i ≫ d = b ∧ j ≫ d = b' :=
  (isWeakPushout_iff.1 h).2 b b' hb

/-- A weak pushout square reflected in its diagonal is a weak pushout. -/
protected theorem flip (h : IsWeakPushout f g i j) : IsWeakPushout g f j i :=
  isWeakPushout_iff.2 ⟨h.w.symm, fun _ b b' hb ↦
    (h.exists_desc b' b hb.symm).imp fun _ hd ↦ hd.symm⟩

/-- A square isomorphic to a weak pushout square is a weak pushout. -/
theorem of_iso (h : IsWeakPushout f g i j) {A₁ B₁ B₁' P₁ : C} (e : A₁ ≅ A) (e₁ : B₁ ≅ B)
    (e₂ : B₁' ≅ B') (e₃ : P₁ ≅ P) {f₁ : A₁ ⟶ B₁} {g₁ : A₁ ⟶ B₁'} {i₁ : B₁ ⟶ P₁} {j₁ : B₁' ⟶ P₁}
    (hf : f₁ ≫ e₁.hom = e.hom ≫ f) (hg : g₁ ≫ e₂.hom = e.hom ≫ g)
    (hi : i₁ ≫ e₃.hom = e₁.hom ≫ i) (hj : j₁ ≫ e₃.hom = e₂.hom ≫ j) :
    IsWeakPushout f₁ g₁ i₁ j₁ := by
  obtain rfl : i₁ = e₁.hom ≫ i ≫ e₃.inv := by rw [← Category.assoc, ← hi]; simp
  obtain rfl : j₁ = e₂.hom ≫ j ≫ e₃.inv := by rw [← Category.assoc, ← hj]; simp
  refine isWeakPushout_iff.2 ⟨by rw [reassoc_of% hf, reassoc_of% hg, reassoc_of% h.w],
    fun Z b b' hb ↦ ?_⟩
  have hf' : f ≫ e₁.inv = e.inv ≫ f₁ := by rw [Iso.comp_inv_eq, Category.assoc, hf,
    Iso.inv_hom_id_assoc]
  have hg' : g ≫ e₂.inv = e.inv ≫ g₁ := by rw [Iso.comp_inv_eq, Category.assoc, hg,
    Iso.inv_hom_id_assoc]
  obtain ⟨d, hd, hd'⟩ := h.exists_desc (e₁.inv ≫ b) (e₂.inv ≫ b')
    (by rw [reassoc_of% hf', reassoc_of% hg', hb])
  exact ⟨e₃.hom ≫ d, by simp [hd], by simp [hd']⟩

end IsWeakPushout

/-- A category in which every span is completed to a weak pushout square has weak pullbacks in its
opposite. -/
theorem hasWeakPullbacks_op_of_forall_exists_isWeakPushout
    (h : ∀ ⦃A B B' : C⦄ (f : A ⟶ B) (g : A ⟶ B'),
      ∃ (P : C) (i : B ⟶ P) (j : B' ⟶ P), IsWeakPushout f g i j) : HasWeakPullbacks Cᵒᵖ := by
  refine ⟨fun D ↦ ?_⟩
  obtain ⟨P, i, j, w, ⟨hP⟩⟩ :=
    h (D.map WalkingCospan.Hom.inl).unop (D.map WalkingCospan.Hom.inr).unop
  have : HasWeakLimit (cospan (D.map WalkingCospan.Hom.inl) (D.map WalkingCospan.Hom.inr)) :=
    HasWeakLimit.mk ⟨_, hP⟩
  exact hasWeakLimit_of_iso (diagramIsoCospan D).symm

/-- A span whose opposite cospan has a weak pullback is completed to a weak pushout square. -/
theorem exists_isWeakPushout (f : A ⟶ B) (g : A ⟶ B') [HasWeakPullback f.op g.op] :
    ∃ (P : C) (i : B ⟶ P) (j : B' ⟶ P), IsWeakPushout f g i j :=
  ⟨(weakPullback f.op g.op).unop, (weakPullback.fst f.op g.op).unop,
    (weakPullback.snd f.op g.op).unop, weakPullback.condition,
    ⟨weakPullbackIsWeakPullback f.op g.op⟩⟩

end TauCeti
