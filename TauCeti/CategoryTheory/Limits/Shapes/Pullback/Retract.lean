/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Retract

/-!
# Retracts of pushout and pullback squares

Let the span `Q ← P → P'` be a retract of a span `B ← A → X`, compatibly with both maps. Then:

* `CategoryTheory.IsPushout.retractArrowOfRetract`: the second leg of any pushout of the small
  span is a retract, in the arrow category, of the second leg of any pushout of the big span;
* `CategoryTheory.IsPushout.of_retract`: a retract of a pushout square is a pushout square;
* `CategoryTheory.IsPushout.hasPushout_of_retract`: in an idempotent complete category, if the
  big span has a pushout then so does the small one; it is the image of the idempotent induced on
  the big pushout.

`CategoryTheory.IsPullback.retractArrowOfRetract`, `CategoryTheory.IsPullback.of_retract`, and
`CategoryTheory.IsPullback.hasPullback_of_retract` are the dual statements for cospans.
-/

public section

namespace CategoryTheory

open Limits

variable {D : Type*} [Category* D] {P Q P' A B X W : D} {iP : P ⟶ A} {rP : A ⟶ P} {iQ : Q ⟶ B}
  {rQ : B ⟶ Q} {iP' : P' ⟶ X} {rP' : X ⟶ P'}

namespace IsPushout

variable {i : P ⟶ Q} {h : P ⟶ P'} {a : A ⟶ B} {k : A ⟶ X} {k' : B ⟶ W} {a' : X ⟶ W}

/-- Let the span `Q ← P → P'` be a retract of the span `B ← A → X`. Then the second leg of any
pushout of the small span is a retract of the second leg of any pushout of the big span. -/
noncomputable def retractArrowOfRetract {Z : D} {h'' : Q ⟶ Z} {i'' : P' ⟶ Z}
    (sq : IsPushout i h h'' i'') (big : IsPushout a k k' a') (hQ : iQ ≫ rQ = 𝟙 Q)
    (hP' : iP' ≫ rP' = 𝟙 P') (wi : i ≫ iQ = iP ≫ a) (wr : a ≫ rQ = rP ≫ i)
    (wk : h ≫ iP' = iP ≫ k) (wk' : k ≫ rP' = rP ≫ h) :
    RetractArrow i'' a' where
  i := Arrow.homMk iP'
    (sq.desc (iQ ≫ k') (iP' ≫ a') (by rw [reassoc_of% wi, big.w, reassoc_of% wk])) (by simp)
  r := Arrow.homMk rP'
    (big.desc (rQ ≫ h'') (rP' ≫ i'') (by rw [reassoc_of% wr, sq.w, reassoc_of% wk'])) (by simp)
  retract := by
    ext
    · simpa using hP'
    · exact sq.hom_ext (by simp [reassoc_of% hQ]) (by simp [reassoc_of% hP'])

@[simp]
theorem retractArrowOfRetract_i_left {Z : D} {h'' : Q ⟶ Z} {i'' : P' ⟶ Z}
    (sq : IsPushout i h h'' i'') (big : IsPushout a k k' a') (hQ : iQ ≫ rQ = 𝟙 Q)
    (hP' : iP' ≫ rP' = 𝟙 P') (wi : i ≫ iQ = iP ≫ a) (wr : a ≫ rQ = rP ≫ i)
    (wk : h ≫ iP' = iP ≫ k) (wk' : k ≫ rP' = rP ≫ h) :
    (sq.retractArrowOfRetract big hQ hP' wi wr wk wk').i.left = iP' :=
  (rfl)

@[simp]
theorem retractArrowOfRetract_r_left {Z : D} {h'' : Q ⟶ Z} {i'' : P' ⟶ Z}
    (sq : IsPushout i h h'' i'') (big : IsPushout a k k' a') (hQ : iQ ≫ rQ = 𝟙 Q)
    (hP' : iP' ≫ rP' = 𝟙 P') (wi : i ≫ iQ = iP ≫ a) (wr : a ≫ rQ = rP ≫ i)
    (wk : h ≫ iP' = iP ≫ k) (wk' : k ≫ rP' = rP ≫ h) :
    (sq.retractArrowOfRetract big hQ hP' wi wr wk wk').r.left = rP' :=
  (rfl)

@[reassoc (attr := simp)]
theorem inl_retractArrowOfRetract_i_right {Z : D} {h'' : Q ⟶ Z} {i'' : P' ⟶ Z}
    (sq : IsPushout i h h'' i'') (big : IsPushout a k k' a') (hQ : iQ ≫ rQ = 𝟙 Q)
    (hP' : iP' ≫ rP' = 𝟙 P') (wi : i ≫ iQ = iP ≫ a) (wr : a ≫ rQ = rP ≫ i)
    (wk : h ≫ iP' = iP ≫ k) (wk' : k ≫ rP' = rP ≫ h) :
    h'' ≫ (sq.retractArrowOfRetract big hQ hP' wi wr wk wk').i.right = iQ ≫ k' :=
  sq.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_retractArrowOfRetract_i_right {Z : D} {h'' : Q ⟶ Z} {i'' : P' ⟶ Z}
    (sq : IsPushout i h h'' i'') (big : IsPushout a k k' a') (hQ : iQ ≫ rQ = 𝟙 Q)
    (hP' : iP' ≫ rP' = 𝟙 P') (wi : i ≫ iQ = iP ≫ a) (wr : a ≫ rQ = rP ≫ i)
    (wk : h ≫ iP' = iP ≫ k) (wk' : k ≫ rP' = rP ≫ h) :
    i'' ≫ (sq.retractArrowOfRetract big hQ hP' wi wr wk wk').i.right = iP' ≫ a' :=
  sq.inr_desc _ _ _

@[reassoc (attr := simp)]
theorem inl_retractArrowOfRetract_r_right {Z : D} {h'' : Q ⟶ Z} {i'' : P' ⟶ Z}
    (sq : IsPushout i h h'' i'') (big : IsPushout a k k' a') (hQ : iQ ≫ rQ = 𝟙 Q)
    (hP' : iP' ≫ rP' = 𝟙 P') (wi : i ≫ iQ = iP ≫ a) (wr : a ≫ rQ = rP ≫ i)
    (wk : h ≫ iP' = iP ≫ k) (wk' : k ≫ rP' = rP ≫ h) :
    k' ≫ (sq.retractArrowOfRetract big hQ hP' wi wr wk wk').r.right = rQ ≫ h'' :=
  big.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_retractArrowOfRetract_r_right {Z : D} {h'' : Q ⟶ Z} {i'' : P' ⟶ Z}
    (sq : IsPushout i h h'' i'') (big : IsPushout a k k' a') (hQ : iQ ≫ rQ = 𝟙 Q)
    (hP' : iP' ≫ rP' = 𝟙 P') (wi : i ≫ iQ = iP ≫ a) (wr : a ≫ rQ = rP ≫ i)
    (wk : h ≫ iP' = iP ≫ k) (wk' : k ≫ rP' = rP ≫ h) :
    a' ≫ (sq.retractArrowOfRetract big hQ hP' wi wr wk wk').r.right = rP' ≫ i'' :=
  big.inr_desc _ _ _

/-- A retract of a pushout square is a pushout square. -/
theorem of_retract {Z : D} {h'' : Q ⟶ Z} {i'' : P' ⟶ Z} {iZ : Z ⟶ W} {rZ : W ⟶ Z}
    (big : IsPushout a k k' a') (hQ : iQ ≫ rQ = 𝟙 Q) (hP' : iP' ≫ rP' = 𝟙 P')
    (hZ : iZ ≫ rZ = 𝟙 Z) (wi : i ≫ iQ = iP ≫ a) (wr : a ≫ rQ = rP ≫ i)
    (wk : h ≫ iP' = iP ≫ k) (wk' : k ≫ rP' = rP ≫ h)
    (wh'' : h'' ≫ iZ = iQ ≫ k') (wh''r : k' ≫ rZ = rQ ≫ h'')
    (wi'' : i'' ≫ iZ = iP' ≫ a') (wi''r : a' ≫ rZ = rP' ≫ i'') :
    IsPushout i h h'' i'' := by
  have w : i ≫ h'' = h ≫ i'' := by
    calc i ≫ h''
        = i ≫ h'' ≫ iZ ≫ rZ := by rw [hZ, Category.comp_id]
      _ = iP ≫ a ≫ k' ≫ rZ := by rw [reassoc_of% wh'', reassoc_of% wi]
      _ = h ≫ i'' ≫ iZ ≫ rZ := by rw [reassoc_of% big.w, ← reassoc_of% wk, ← reassoc_of% wi'']
      _ = h ≫ i'' := by rw [hZ, Category.comp_id]
  have hs (s : PushoutCocone i h) : a ≫ rQ ≫ s.inl = k ≫ rP' ≫ s.inr := by
    rw [reassoc_of% wr, s.condition, reassoc_of% wk']
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w
    (fun s ↦ iZ ≫ big.desc (rQ ≫ s.inl) (rP' ≫ s.inr) (hs s))
    (fun s ↦ by rw [reassoc_of% wh'', big.inl_desc, reassoc_of% hQ])
    (fun s ↦ by rw [reassoc_of% wi'', big.inr_desc, reassoc_of% hP'])
    (fun s m h₁ h₂ ↦ ?_))
  rw [← Category.id_comp m, ← hZ, Category.assoc]
  congr 1
  exact big.hom_ext
    (by rw [big.inl_desc, reassoc_of% wh''r, h₁])
    (by rw [big.inr_desc, reassoc_of% wi''r, h₂])

/-- Let the span `Q ← P → P'` be a retract of the span `B ← A → X`, in an idempotent complete
category. If the big span has a pushout, so does the small one: it is the image of the idempotent
induced on the big pushout. -/
theorem hasPushout_of_retract [IsIdempotentComplete D] (big : IsPushout a k k' a')
    (hQ : iQ ≫ rQ = 𝟙 Q) (hP' : iP' ≫ rP' = 𝟙 P') (wi : i ≫ iQ = iP ≫ a)
    (wr : a ≫ rQ = rP ≫ i) (wk : h ≫ iP' = iP ≫ k) (wk' : k ≫ rP' = rP ≫ h) :
    HasPushout i h := by
  let e : W ⟶ W := big.desc (rQ ≫ iQ ≫ k') (rP' ≫ iP' ≫ a')
    (by rw [reassoc_of% wr, reassoc_of% wi, big.w, reassoc_of% wk', reassoc_of% wk])
  have he₁ : k' ≫ e = rQ ≫ iQ ≫ k' := big.inl_desc _ _ _
  have he₂ : a' ≫ e = rP' ≫ iP' ≫ a' := big.inr_desc _ _ _
  have he : e ≫ e = e :=
    big.hom_ext (by rw [reassoc_of% he₁, he₁, reassoc_of% hQ])
      (by rw [reassoc_of% he₂, he₂, reassoc_of% hP'])
  obtain ⟨Z, iZ, rZ, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split W e he
  exact (big.of_retract (h'' := iQ ≫ k' ≫ rZ) (i'' := iP' ≫ a' ≫ rZ) hQ hP' h₁ wi wr wk wk'
    (by rw [Category.assoc, Category.assoc, h₂, he₁, reassoc_of% hQ])
    (by rw [← reassoc_of% he₁, ← h₂, Category.assoc, h₁, Category.comp_id])
    (by rw [Category.assoc, Category.assoc, h₂, he₂, reassoc_of% hP'])
    (by rw [← reassoc_of% he₂, ← h₂, Category.assoc, h₁, Category.comp_id])).hasPushout

end IsPushout

namespace IsPullback

variable {i : Q ⟶ P} {h : P' ⟶ P} {a : B ⟶ A} {k : X ⟶ A} {k' : W ⟶ B} {a' : W ⟶ X}

/-- Let the cospan `Q → P ← P'` be a retract of the cospan `B → A ← X`. Then the second leg of any
pullback of the small cospan is a retract of the second leg of any pullback of the big cospan. -/
noncomputable def retractArrowOfRetract {Z : D} {h'' : Z ⟶ Q} {i'' : Z ⟶ P'}
    (sq : IsPullback h'' i'' i h) (big : IsPullback k' a' a k) (hQ : iQ ≫ rQ = 𝟙 Q)
    (hP' : iP' ≫ rP' = 𝟙 P') (wi : iQ ≫ a = i ≫ iP) (wr : rQ ≫ i = a ≫ rP)
    (wk : iP' ≫ k = h ≫ iP) (wk' : rP' ≫ h = k ≫ rP) :
    RetractArrow i'' a' :=
  (sq.op.flip.retractArrowOfRetract (iP := rP.op) (rP := iP.op) (iQ := rQ.op) (rQ := iQ.op)
    (iP' := rP'.op) (rP' := iP'.op) big.op.flip
    (by rw [← op_comp, hQ, op_id]) (by rw [← op_comp, hP', op_id])
    (by rw [← op_comp, ← op_comp, wr]) (by rw [← op_comp, ← op_comp, wi])
    (by rw [← op_comp, ← op_comp, wk']) (by rw [← op_comp, ← op_comp, wk])).unop

@[simp]
theorem retractArrowOfRetract_i_right {Z : D} {h'' : Z ⟶ Q} {i'' : Z ⟶ P'}
    (sq : IsPullback h'' i'' i h) (big : IsPullback k' a' a k) (hQ : iQ ≫ rQ = 𝟙 Q)
    (hP' : iP' ≫ rP' = 𝟙 P') (wi : iQ ≫ a = i ≫ iP) (wr : rQ ≫ i = a ≫ rP)
    (wk : iP' ≫ k = h ≫ iP) (wk' : rP' ≫ h = k ≫ rP) :
    (sq.retractArrowOfRetract big hQ hP' wi wr wk wk').i.right = iP' :=
  (rfl)

@[simp]
theorem retractArrowOfRetract_r_right {Z : D} {h'' : Z ⟶ Q} {i'' : Z ⟶ P'}
    (sq : IsPullback h'' i'' i h) (big : IsPullback k' a' a k) (hQ : iQ ≫ rQ = 𝟙 Q)
    (hP' : iP' ≫ rP' = 𝟙 P') (wi : iQ ≫ a = i ≫ iP) (wr : rQ ≫ i = a ≫ rP)
    (wk : iP' ≫ k = h ≫ iP) (wk' : rP' ≫ h = k ≫ rP) :
    (sq.retractArrowOfRetract big hQ hP' wi wr wk wk').r.right = rP' :=
  (rfl)

@[reassoc (attr := simp)]
theorem retractArrowOfRetract_i_left_fst {Z : D} {h'' : Z ⟶ Q} {i'' : Z ⟶ P'}
    (sq : IsPullback h'' i'' i h) (big : IsPullback k' a' a k) (hQ : iQ ≫ rQ = 𝟙 Q)
    (hP' : iP' ≫ rP' = 𝟙 P') (wi : iQ ≫ a = i ≫ iP) (wr : rQ ≫ i = a ≫ rP)
    (wk : iP' ≫ k = h ≫ iP) (wk' : rP' ≫ h = k ≫ rP) :
    (sq.retractArrowOfRetract big hQ hP' wi wr wk wk').i.left ≫ k' = h'' ≫ iQ := by
  apply Quiver.Hom.op_inj
  simp [retractArrowOfRetract]

@[reassoc (attr := simp)]
theorem retractArrowOfRetract_r_left_fst {Z : D} {h'' : Z ⟶ Q} {i'' : Z ⟶ P'}
    (sq : IsPullback h'' i'' i h) (big : IsPullback k' a' a k) (hQ : iQ ≫ rQ = 𝟙 Q)
    (hP' : iP' ≫ rP' = 𝟙 P') (wi : iQ ≫ a = i ≫ iP) (wr : rQ ≫ i = a ≫ rP)
    (wk : iP' ≫ k = h ≫ iP) (wk' : rP' ≫ h = k ≫ rP) :
    (sq.retractArrowOfRetract big hQ hP' wi wr wk wk').r.left ≫ h'' = k' ≫ rQ := by
  apply Quiver.Hom.op_inj
  simp [retractArrowOfRetract]

/-- A retract of a pullback square is a pullback square. -/
theorem of_retract {Z : D} {h'' : Z ⟶ Q} {i'' : Z ⟶ P'} {iZ : Z ⟶ W} {rZ : W ⟶ Z}
    (big : IsPullback k' a' a k) (hQ : iQ ≫ rQ = 𝟙 Q) (hP' : iP' ≫ rP' = 𝟙 P')
    (hZ : iZ ≫ rZ = 𝟙 Z) (wi : iQ ≫ a = i ≫ iP) (wr : rQ ≫ i = a ≫ rP)
    (wk : iP' ≫ k = h ≫ iP) (wk' : rP' ≫ h = k ≫ rP)
    (wh'' : iZ ≫ k' = h'' ≫ iQ) (wh''r : rZ ≫ h'' = k' ≫ rQ)
    (wi'' : iZ ≫ a' = i'' ≫ iP') (wi''r : rZ ≫ i'' = a' ≫ rP') :
    IsPullback h'' i'' i h :=
  IsPushout.op_iff.mp (big.op.flip.of_retract
    (iP := rP.op) (rP := iP.op) (iQ := rQ.op) (rQ := iQ.op)
    (iP' := rP'.op) (rP' := iP'.op) (iZ := rZ.op) (rZ := iZ.op)
    (by rw [← op_comp, hQ, op_id]) (by rw [← op_comp, hP', op_id]) (by rw [← op_comp, hZ, op_id])
    (by rw [← op_comp, ← op_comp, wr]) (by rw [← op_comp, ← op_comp, wi])
    (by rw [← op_comp, ← op_comp, wk']) (by rw [← op_comp, ← op_comp, wk])
    (by rw [← op_comp, ← op_comp, wh''r]) (by rw [← op_comp, ← op_comp, wh''])
    (by rw [← op_comp, ← op_comp, wi''r]) (by rw [← op_comp, ← op_comp, wi''])).flip

/-- Let the cospan `Q → P ← P'` be a retract of the cospan `B → A ← X`, in an idempotent complete
category. If the big cospan has a pullback, so does the small one. -/
theorem hasPullback_of_retract [IsIdempotentComplete D] (big : IsPullback k' a' a k)
    (hQ : iQ ≫ rQ = 𝟙 Q) (hP' : iP' ≫ rP' = 𝟙 P') (wi : iQ ≫ a = i ≫ iP)
    (wr : rQ ≫ i = a ≫ rP) (wk : iP' ≫ k = h ≫ iP) (wk' : rP' ≫ h = k ≫ rP) :
    HasPullback i h :=
  (hasPushout_op_iff_hasPullback i h).mp <|
    big.op.flip.hasPushout_of_retract
      (iP := rP.op) (rP := iP.op) (iQ := rQ.op) (rQ := iQ.op) (iP' := rP'.op) (rP' := iP'.op)
      (by rw [← op_comp, hQ, op_id]) (by rw [← op_comp, hP', op_id])
      (by rw [← op_comp, ← op_comp, wr]) (by rw [← op_comp, ← op_comp, wi])
      (by rw [← op_comp, ← op_comp, wk']) (by rw [← op_comp, ← op_comp, wk])

end IsPullback

end CategoryTheory
