/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Basic
public import TauCeti.CategoryTheory.Shift.CommShift.Retract
public import TauCeti.CategoryTheory.Triangulated.Karoubi.Basic
import TauCeti.CategoryTheory.Monoidal.Shift
import TauCeti.CategoryTheory.Triangulated.Retract

/-!
# The idempotent completion of a tensor triangulated category

Let `C` be a monoidal category with a shift by `ℤ` whose tensor product commutes with the shifts in
both variables, with the sign `(-1) ^ (m * n)` in the interchange law. Then the tensor product of
the idempotent completion `Karoubi C` commutes with the shifts in the same way, and the tensorator
of the embedding `toKaroubi C` is compatible with the shifts of both variables. If `C` is
pretriangulated and its tensor product is exact in one of the variables, then so is the tensor
product of `Karoubi C`.

Together with the pretriangulation and the symmetric monoidal structure of `Karoubi C`, this makes
the idempotent completion of a tensor triangulated category a tensor triangulated category, and
`toKaroubi C` a fully faithful tensor triangulated functor.

For an object `P = (X, p)` of `Karoubi C`, the functor `P ⊗ -` is a retract of the extension of
`X ⊗ -` to `Karoubi C`. The structures and properties of `P ⊗ -` come from this retract.

## Main declarations

* `CategoryTheory.Idempotents.Karoubi.retractTensorLeft` and
  `CategoryTheory.Idempotents.Karoubi.retractTensorRight`: the functors `P ⊗ -` and `- ⊗ P` as
  retracts;
* `CategoryTheory.Idempotents.Karoubi.instCommShift₂IntCurriedTensor`: the tensor product of
  `Karoubi C` commutes with the shifts in both variables;
* `CategoryTheory.Idempotents.Karoubi.isTriangulated_tensorLeft` and
  `CategoryTheory.Idempotents.Karoubi.isTriangulated_tensorRight`: exactness of the tensor product;
* `CategoryTheory.Idempotents.commShiftIso_tensorLeft_hom_app_μ_toKaroubi` and
  `CategoryTheory.Idempotents.commShiftIso_tensorRight_hom_app_μ_toKaroubi`: compatibility of the
  tensorator of `toKaroubi C` with the shifts.

## References

* P. Balmer, *The spectrum of prime ideals in tensor triangulated categories*,
  J. Reine Angew. Math. 588 (2005), Remark 3.12.
* P. Balmer and M. Schlichting, *Idempotent completion of triangulated categories*, J. Algebra
  236 (2001), for the triangulation.
-/

public section

noncomputable section

namespace CategoryTheory.Idempotents

open Limits MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace Karoubi

/-! ### Tensoring with a formal direct factor -/

/-- For an object `P = (X, p)` of `Karoubi C`, the functor `P ⊗ -` is a retract of the extension of
`X ⊗ -` to `Karoubi C`. The section and the retraction are given by `p`. -/
def retractTensorLeft (P : Karoubi C) :
    Retract (tensorLeft P) ((functorExtension₂ C C).obj (tensorLeft P.X)) where
  i :=
    { app Q := ⟨P.p ⊗ₘ Q.p, by simp [tensorHom_comp_whiskerLeft]⟩
      naturality _ _ _ := by ext; simp [tensorHom_comp_whiskerLeft] }
  r :=
    { app Q := ⟨P.p ⊗ₘ Q.p, by simp [whiskerLeft_comp_tensorHom]⟩
      naturality _ _ _ := by ext; simp [whiskerLeft_comp_tensorHom] }
  retract := by ext; simp

@[simp]
lemma retractTensorLeft_i_app_f (P Q : Karoubi C) :
    ((retractTensorLeft P).i.app Q).f = P.p ⊗ₘ Q.p :=
  (rfl)

@[simp]
lemma retractTensorLeft_r_app_f (P Q : Karoubi C) :
    ((retractTensorLeft P).r.app Q).f = P.p ⊗ₘ Q.p :=
  (rfl)

/-- For an object `P = (X, p)` of `Karoubi C`, the functor `- ⊗ P` is a retract of the extension of
`- ⊗ X` to `Karoubi C`. The section and the retraction are given by `p`. -/
def retractTensorRight (P : Karoubi C) :
    Retract (tensorRight P) ((functorExtension₂ C C).obj (tensorRight P.X)) where
  i :=
    { app Q := ⟨Q.p ⊗ₘ P.p, by simp [tensorHom_comp_whiskerRight]⟩
      naturality _ _ _ := by ext; simp [tensorHom_comp_whiskerRight] }
  r :=
    { app Q := ⟨Q.p ⊗ₘ P.p, by simp [whiskerRight_comp_tensorHom]⟩
      naturality _ _ _ := by ext; simp [whiskerRight_comp_tensorHom] }
  retract := by ext; simp

@[simp]
lemma retractTensorRight_i_app_f (P Q : Karoubi C) :
    ((retractTensorRight P).i.app Q).f = Q.p ⊗ₘ P.p :=
  (rfl)

@[simp]
lemma retractTensorRight_r_app_f (P Q : Karoubi C) :
    ((retractTensorRight P).r.app Q).f = Q.p ⊗ₘ P.p :=
  (rfl)

/-- Whiskering with a morphism `f` of `Karoubi C` in the first variable is induced by whiskering
with the underlying morphism of `f`. -/
lemma retractTensorLeft_r_comp_map_comp_i {P Q : Karoubi C} (f : P ⟶ Q) :
    (retractTensorLeft P).r ≫ (curriedTensor (Karoubi C)).map f ≫ (retractTensorLeft Q).i =
      (functorExtension₂ C C).map ((curriedTensor C).map f.f) := by
  ext
  simp [← tensorHom_def]

/-- Whiskering with a morphism `f` of `Karoubi C` in the second variable is induced by whiskering
with the underlying morphism of `f`. -/
lemma retractTensorRight_r_comp_map_comp_i {P Q : Karoubi C} (f : P ⟶ Q) :
    (retractTensorRight P).r ≫ (curriedTensor (Karoubi C)).flip.map f ≫
        (retractTensorRight Q).i =
      (functorExtension₂ C C).map ((curriedTensor C).flip.map f.f) := by
  ext
  simp [← tensorHom_def']

/-- For an object `P = (X, p)` of `Karoubi C`, if `X ⊗ -` is additive, then so is `P ⊗ -`. -/
instance additive_tensorLeft [Preadditive C] (P : Karoubi C)
    [(tensorLeft P.X).Additive] : (tensorLeft P).Additive where
  map_add {Q R f g} := by
    have h := (tensorLeft P.X).map_add (f := f.f) (g := g.f)
    dsimp at h
    ext
    simp [tensorHom_def, h]

/-- For an object `P = (X, p)` of `Karoubi C`, if `- ⊗ X` is additive, then so is `- ⊗ P`. -/
instance additive_tensorRight [Preadditive C] (P : Karoubi C)
    [(tensorRight P.X).Additive] : (tensorRight P).Additive where
  map_add {Q R f g} := by
    have h := (tensorRight P.X).map_add (f := f.f) (g := g.f)
    dsimp at h
    ext
    simp [tensorHom_def, h]

/-! ### The tensor product and the shifts -/

variable [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [(curriedTensor C).CommShift₂Int]

instance (P : Karoubi C) :
    NatTrans.CommShift ((retractTensorLeft P).r ≫ (retractTensorLeft P).i) ℤ := by
  have h := retractTensorLeft_r_comp_map_comp_i (𝟙 P)
  rw [Functor.map_id, Category.id_comp] at h
  rw [h]
  infer_instance

instance (P : Karoubi C) :
    NatTrans.CommShift ((retractTensorRight P).r ≫ (retractTensorRight P).i) ℤ := by
  have h := retractTensorRight_r_comp_map_comp_i (𝟙 P)
  rw [Functor.map_id, Category.id_comp] at h
  rw [h]
  infer_instance

/-- The functor `P ⊗ -` on `Karoubi C` commutes with the shifts, as a retract. -/
instance instCommShiftTensorLeft (P : Karoubi C) : (tensorLeft P).CommShift ℤ :=
  .ofRetract (retractTensorLeft P)

/-- The functor `- ⊗ P` on `Karoubi C` commutes with the shifts, as a retract. -/
instance instCommShiftTensorRight (P : Karoubi C) : (tensorRight P).CommShift ℤ :=
  .ofRetract (retractTensorRight P)

@[simp]
lemma tensorLeft_commShiftIso_hom_app_f (P Q : Karoubi C) (n : ℤ) :
    (((tensorLeft P).commShiftIso n).hom.app Q).f =
      (P.p ⊗ₘ Q.p⟦n⟧') ≫ ((tensorLeft P.X).commShiftIso n).hom.app Q.X := by
  rw [Functor.CommShift.ofRetract_commShiftIso_hom_app (retractTensorLeft P) n Q]
  simp [commShiftIso_tensorLeft_hom_app_comp_shift_tensorHom, tensorHom_comp_whiskerLeft_assoc]

@[simp]
lemma tensorRight_commShiftIso_hom_app_f (P Q : Karoubi C) (n : ℤ) :
    (((tensorRight P).commShiftIso n).hom.app Q).f =
      (Q.p⟦n⟧' ⊗ₘ P.p) ≫ ((tensorRight P.X).commShiftIso n).hom.app Q.X := by
  rw [Functor.CommShift.ofRetract_commShiftIso_hom_app (retractTensorRight P) n Q]
  simp [commShiftIso_tensorRight_hom_app_comp_shift_tensorHom, tensorHom_comp_whiskerRight_assoc]

@[simp]
lemma tensorLeft_commShiftIso_inv_app_f (P Q : Karoubi C) (n : ℤ) :
    (((tensorLeft P).commShiftIso n).inv.app Q).f =
      (P.p ⊗ₘ Q.p)⟦n⟧' ≫ ((tensorLeft P.X).commShiftIso n).inv.app Q.X := by
  rw [Functor.CommShift.ofRetract_commShiftIso_inv_app (retractTensorLeft P) n Q]
  simp [commShiftIso_tensorLeft_inv_app_comp_tensorHom_shift, ← Functor.map_comp_assoc,
    whiskerLeft_comp_tensorHom]

@[simp]
lemma tensorRight_commShiftIso_inv_app_f (P Q : Karoubi C) (n : ℤ) :
    (((tensorRight P).commShiftIso n).inv.app Q).f =
      (Q.p ⊗ₘ P.p)⟦n⟧' ≫ ((tensorRight P.X).commShiftIso n).inv.app Q.X := by
  rw [Functor.CommShift.ofRetract_commShiftIso_inv_app (retractTensorRight P) n Q]
  simp [commShiftIso_tensorRight_inv_app_comp_tensorHom_shift, ← Functor.map_comp_assoc,
    whiskerRight_comp_tensorHom]

/-- Commuting first with the shift of the second variable and then with that of the first, on
underlying morphisms: the composite for `C`, preceded by the idempotent of `P⟦m⟧ ⊗ Q⟦n⟧`. -/
private lemma tensorLeft_commShiftIso_hom_app_comp_shift_map_f (P Q : Karoubi C) (m n : ℤ) :
    ((((tensorLeft (P⟦m⟧)).commShiftIso n).hom.app Q) ≫
        (((tensorRight Q).commShiftIso m).hom.app P)⟦n⟧').f =
      (P.p⟦m⟧' ⊗ₘ Q.p⟦n⟧') ≫ ((tensorLeft (P.X⟦m⟧)).commShiftIso n).hom.app Q.X ≫
        (((tensorRight Q.X).commShiftIso m).hom.app P.X)⟦n⟧' := by
  simp [commShiftIso_tensorLeft_hom_app_comp_shift_tensorHom_assoc]

/-- Commuting first with the shift of the first variable and then with that of the second, on
underlying morphisms: the composite for `C`, preceded by the idempotent of `P⟦m⟧ ⊗ Q⟦n⟧`. -/
private lemma tensorRight_commShiftIso_hom_app_comp_shift_map_f (P Q : Karoubi C) (m n : ℤ) :
    ((((tensorRight (Q⟦n⟧)).commShiftIso m).hom.app P) ≫
        (((tensorLeft P).commShiftIso n).hom.app Q)⟦m⟧' ≫
          (shiftFunctorComm (Karoubi C) m n).inv.app (P ⊗ Q)).f =
      (P.p⟦m⟧' ⊗ₘ Q.p⟦n⟧') ≫ ((tensorRight (Q.X⟦n⟧)).commShiftIso m).hom.app P.X ≫
        (((tensorLeft P.X).commShiftIso n).hom.app Q.X)⟦m⟧' ≫
          (shiftFunctorComm C m n).inv.app (P.X ⊗ Q.X) := by
  have h := congr_arg (shiftFunctor C m).map
    (commShiftIso_tensorLeft_hom_app_comp_shift_tensorHom P.p Q.p n)
  simp only [Functor.map_comp] at h
  simp [reassoc_of% h, commShiftIso_tensorRight_hom_app_comp_shift_tensorHom_assoc]

/-- The tensor product of `Karoubi C` commutes with the shifts in both variables, with the sign
`(-1) ^ (m * n)` in the interchange law. -/
instance instCommShift₂IntCurriedTensor : (curriedTensor (Karoubi C)).CommShift₂Int where
  commShiftObj P := instCommShiftTensorLeft P
  commShift_map {P Q} f := by
    have := Functor.CommShift.ofRetract_i (A := ℤ) (retractTensorLeft P)
    have := Functor.CommShift.ofRetract_r (A := ℤ) (retractTensorLeft Q)
    have : NatTrans.CommShift ((retractTensorLeft P).r ≫ (curriedTensor (Karoubi C)).map f ≫
        (retractTensorLeft Q).i) ℤ := by
      rw [retractTensorLeft_r_comp_map_comp_i]
      infer_instance
    exact .of_retract (retractTensorLeft P) (retractTensorLeft Q) _
  commShiftFlipObj P := instCommShiftTensorRight P
  commShift_flip_map {P Q} f := by
    have := Functor.CommShift.ofRetract_i (A := ℤ) (retractTensorRight P)
    have := Functor.CommShift.ofRetract_r (A := ℤ) (retractTensorRight Q)
    have : NatTrans.CommShift ((retractTensorRight P).r ≫ (curriedTensor (Karoubi C)).flip.map f ≫
        (retractTensorRight Q).i) ℤ := by
      rw [retractTensorRight_r_comp_map_comp_i]
      infer_instance
    exact .of_retract (retractTensorRight P) (retractTensorRight Q) _
  comm P Q m n := by
    have h := (curriedTensor C).commShift₂_comm .int P.X Q.X m n
    have hl := tensorLeft_commShiftIso_hom_app_comp_shift_map_f P Q m n
    have hr := tensorRight_commShiftIso_hom_app_comp_shift_map_f P Q m n
    simp only [CommShift₂Setup.int_ε, CatCenter.app_neg_one_zpow, Iso.app_inv] at h ⊢
    dsimp only [curriedTensor_obj_obj] at h ⊢
    rcases Int.even_or_odd (m * n) with hmn | hmn
    · simp only [Int.negOnePow_even _ hmn, one_smul, Category.comp_id] at h ⊢
      ext
      rw [hl, h, hr]
    · simp only [Int.negOnePow_odd _ hmn, Units.neg_smul, one_smul, Preadditive.comp_neg,
        Category.comp_id] at h ⊢
      ext
      rw [hl, h, Preadditive.comp_neg, ← hr, neg_def]

/-! ### Exactness -/

section Triangulated

variable [HasZeroObject C] [Pretriangulated C]

/-- For an object `P = (X, p)` of `Karoubi C`, if `X ⊗ -` is a triangle functor, then so is
`P ⊗ -`. -/
instance isTriangulated_tensorLeft (P : Karoubi C) [(tensorLeft P.X).IsTriangulated] :
    (tensorLeft P).IsTriangulated :=
  have := Functor.CommShift.ofRetract_i (A := ℤ) (retractTensorLeft P)
  have := Functor.CommShift.ofRetract_r (A := ℤ) (retractTensorLeft P)
  Functor.isTriangulated_of_retract (retractTensorLeft P)

/-- For an object `P = (X, p)` of `Karoubi C`, if `- ⊗ X` is a triangle functor, then so is
`- ⊗ P`. -/
instance isTriangulated_tensorRight (P : Karoubi C) [(tensorRight P.X).IsTriangulated] :
    (tensorRight P).IsTriangulated :=
  have := Functor.CommShift.ofRetract_i (A := ℤ) (retractTensorRight P)
  have := Functor.CommShift.ofRetract_r (A := ℤ) (retractTensorRight P)
  Functor.isTriangulated_of_retract (retractTensorRight P)

end Triangulated

end Karoubi

/-! ### The embedding -/

variable [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [(curriedTensor C).CommShift₂Int]

/-- The tensorator of `toKaroubi C` commutes with shifts in the second variable. -/
@[reassoc]
lemma commShiftIso_tensorLeft_hom_app_μ_toKaroubi (X Y : C) (n : ℤ) :
    (toKaroubi C).obj X ◁ ((toKaroubi C).commShiftIso n).hom.app Y ≫
        ((tensorLeft ((toKaroubi C).obj X)).commShiftIso n).hom.app _ ≫
          (Functor.LaxMonoidal.μ (toKaroubi C) X Y)⟦n⟧' =
      Functor.LaxMonoidal.μ (toKaroubi C) X (Y⟦n⟧) ≫
        (toKaroubi C).map (((tensorLeft X).commShiftIso n).hom.app Y) ≫
          ((toKaroubi C).commShiftIso n).hom.app (X ⊗ Y) := by
  ext
  simp only [Functor.comp_obj, Karoubi.tensorObj_X, toKaroubi_obj_X, curriedTensor_obj_obj,
    Karoubi.comp_f, Karoubi.whiskerLeft_f, toKaroubi_obj_p,
    Karoubi.toKaroubi_commShiftIso_hom_app_f, tensorHom_id, id_whiskerRight,
    Karoubi.tensorLeft_commShiftIso_hom_app_f, Functor.map_id, Category.id_comp,
    Karoubi.shiftFunctor_map_f, toKaroubi_μ_f, toKaroubi_map_f, Category.comp_id]
  -- `exact` closes the goal because the remaining identity is on the underlying object of
  -- `((toKaroubi C).obj (X ⊗ Y))⟦n⟧`, which unfolds to `(X ⊗ Y)⟦n⟧`.
  exact Category.comp_id _

/-- The tensorator of `toKaroubi C` commutes with shifts in the first variable. -/
@[reassoc]
lemma commShiftIso_tensorRight_hom_app_μ_toKaroubi (X Y : C) (n : ℤ) :
    ((toKaroubi C).commShiftIso n).hom.app X ▷ (toKaroubi C).obj Y ≫
        ((tensorRight ((toKaroubi C).obj Y)).commShiftIso n).hom.app _ ≫
          (Functor.LaxMonoidal.μ (toKaroubi C) X Y)⟦n⟧' =
      Functor.LaxMonoidal.μ (toKaroubi C) (X⟦n⟧) Y ≫
        (toKaroubi C).map (((tensorRight Y).commShiftIso n).hom.app X) ≫
          ((toKaroubi C).commShiftIso n).hom.app (X ⊗ Y) := by
  ext
  simp only [Functor.comp_obj, Karoubi.tensorObj_X, toKaroubi_obj_X, Functor.flip_obj_obj,
    curriedTensor_obj_obj, Karoubi.comp_f, Karoubi.whiskerRight_f,
    Karoubi.toKaroubi_commShiftIso_hom_app_f, toKaroubi_obj_p, tensorHom_id, id_whiskerRight,
    Karoubi.tensorRight_commShiftIso_hom_app_f, Functor.map_id, Category.id_comp,
    Karoubi.shiftFunctor_map_f, toKaroubi_μ_f, toKaroubi_map_f, Category.comp_id]
  -- `exact` closes the goal because the remaining identity is on the underlying object of
  -- `((toKaroubi C).obj (X ⊗ Y))⟦n⟧`, which unfolds to `(X ⊗ Y)⟦n⟧`.
  exact Category.comp_id _

end CategoryTheory.Idempotents
