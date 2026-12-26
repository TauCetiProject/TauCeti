/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bifunctor
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Shift.Localization
import TauCeti.CategoryTheory.Localization.Bifunctor
import TauCeti.CategoryTheory.Shift.CommShift.Two

/-!
# Localized functors, natural transformations and shifts

Let `L : C ⥤ D` be a localization functor which commutes with shifts. A natural transformation
between functors out of `D` is determined by its values on the objects `L.obj K`. This file uses
this to lift a compatibility with shifts from `C` to `D`.

Mathlib's `CategoryTheory.Functor.commShiftOfLocalization` shows that a functor out of `D` commutes
with shifts if its restriction to `C` does. This file proves the analogous result for a bifunctor
`G' : D₁ ⥤ D₂ ⥤ E` that lifts a bifunctor `G : C₁ ⥤ C₂ ⥤ E` along two localization functors: if `G`
commutes with shifts in both variables, with a given interchange law, then so does `G'`. For
example, `G'` can be the tensor product of a localized monoidal category.

## Main declarations

* `CategoryTheory.Functor.app_comp_shift_map_app_of_isLocalization`: a transformation
  `G (X⟦a⟧) ⟶ (G X)⟦a⟧` is compatible with a transformation `G ⟶ 𝟭` if it is so on `C`.
* `CategoryTheory.Functor.commShift₂OfLocalization`: a localized bifunctor commutes with shifts in
  both variables.
* `CategoryTheory.Functor.commShift₂OfLocalization_obj_hom_app` and
  `CategoryTheory.Functor.commShift₂OfLocalization_flip_obj_hom_app`: its shift comparisons on the
  objects that come from `C₁` and `C₂`.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift D A]

/-- Let `L : C ⥤ D` be a localization functor which commutes with shifts, and `G : D ⥤ D`. A
transformation `σ : G (X⟦a⟧) ⟶ (G X)⟦a⟧` is compatible with a transformation `u : G ⟶ 𝟭` as soon as
the corresponding statement holds on `C`, where `u` is given by a comparison `c` of `G` with an
operation `g` on the objects of `C` followed by maps `ρ K : g K ⟶ K`, and `σ` by maps
`s K : g (K⟦a⟧) ⟶ (g K)⟦a⟧`. For example, `L` can be the localization functor from cochain complexes
to the derived category, `G` the derived tensor product with the unit and `u` its unitor. -/
lemma app_comp_shift_map_app_of_isLocalization (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] [L.CommShift A] {a : A} {G : D ⥤ D}
    (u : G ⟶ 𝟭 D) (σ : shiftFunctor D a ⋙ G ⟶ G ⋙ shiftFunctor D a)
    (g : C → C) (c : ∀ K, G.obj (L.obj K) ⟶ L.obj (g K))
    (ρ : ∀ K, g K ⟶ K) (s : ∀ K, g (K⟦a⟧) ⟶ (g K)⟦a⟧)
    (hu : ∀ K, u.app (L.obj K) = c K ≫ L.map (ρ K))
    (hσ : ∀ K, σ.app (L.obj K) ≫ (c K)⟦a⟧' = G.map ((L.commShiftIso a).inv.app K) ≫
      c (K⟦a⟧) ≫ L.map (s K) ≫ (L.commShiftIso a).hom.app (g K))
    (hs : ∀ K, s K ≫ (ρ K)⟦a⟧' = ρ (K⟦a⟧)) (X : D) :
    σ.app X ≫ (u.app X)⟦a⟧' = u.app (X⟦a⟧) := by
  suffices h : σ ≫ whiskerRight u (shiftFunctor D a) ≫ (leftUnitor _).hom =
      whiskerLeft _ u ≫ (rightUnitor _).hom by
    simpa using congr_app h X
  refine Localization.natTrans_ext L W fun K ↦ ?_
  have h₁ := u.naturality ((L.commShiftIso a).inv.app K)
  have h₂ := (L.commShiftIso a).hom.naturality (ρ K)
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, leftUnitor_hom_app,
    rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj, Category.comp_id]
  dsimp at h₁ h₂
  rw [← cancel_mono ((L.commShiftIso a).inv.app K), ← h₁, hu, hu, ← hs, Functor.map_comp,
    Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hσ, ← reassoc_of% h₂, Iso.hom_inv_id_app]
  simp

/-! ### Localized bifunctors -/

section Bifunctor

open Localization

variable {C₁ C₂ D₁ D₂ E : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [Category* E] (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (W₁ : MorphismProperty C₁)
  (W₂ : MorphismProperty C₂) (G : C₁ ⥤ C₂ ⥤ E) (G' : D₁ ⥤ D₂ ⥤ E) [Lifting₂ L₁ L₂ W₁ W₂ G G']

section OneVariable

variable [L₂.IsLocalization W₂] (M : Type*) [AddMonoid M] [HasShift C₂ M] [HasShift D₂ M]
  [HasShift E M] [L₂.CommShift M] [∀ X₁, (G.obj X₁).CommShift M]

/-- The functor `G'.obj (L₁.obj X₁)` commutes with shifts because it lifts `G.obj X₁`. -/
@[instance_reducible]
private noncomputable def commShiftObjMap (X₁ : C₁) : (G'.obj (L₁.obj X₁)).CommShift M :=
  letI := Lifting₂.fst L₁ L₂ W₁ W₂ G G' X₁
  commShiftOfLocalization L₂ W₂ M (G.obj X₁) (G'.obj (L₁.obj X₁))

variable [∀ {X Y : C₁} (f : X ⟶ Y), NatTrans.CommShift (G.map f) M]

private lemma commShift_map_map {X Y : C₁} (f : X ⟶ Y) :
    letI := commShiftObjMap L₁ L₂ W₁ W₂ G G' M
    NatTrans.CommShift (G'.map (L₁.map f)) M := by
  let := commShiftObjMap L₁ L₂ W₁ W₂ G G' M
  let lift := Lifting₂.fst L₁ L₂ W₁ W₂ G G'
  have h : G'.map (L₁.map f) =
      liftNatTrans L₂ W₂ (G.obj X) (G.obj Y) (G'.obj (L₁.obj X)) (G'.obj (L₁.obj Y)) (G.map f) :=
    natTrans_ext L₂ W₂ fun X₂ ↦ by
      rw [liftNatTrans_app]
      simp [lift]
  rw [h]
  have (X₁ : C₁) :=
    NatTrans.commShift_iso_hom_of_localization L₂ W₂ M (G.obj X₁) (G'.obj (L₁.obj X₁))
  infer_instance

variable [L₁.IsLocalization W₁]

/-- The comparison of `G'.obj Y` with the shift by `m`, as an isomorphism of functors of `Y`. -/
private noncomputable def shiftIsoOfLocalization (m : M) :
    G' ⋙ (whiskeringLeft D₂ D₂ E).obj (shiftFunctor D₂ m) ≅
      G' ⋙ (whiskeringRight D₂ E E).obj (shiftFunctor E m) :=
  letI := commShiftObjMap L₁ L₂ W₁ W₂ G G' M
  liftNatIso L₁ W₁ (L₁ ⋙ G' ⋙ (whiskeringLeft D₂ D₂ E).obj (shiftFunctor D₂ m))
    (L₁ ⋙ G' ⋙ (whiskeringRight D₂ E E).obj (shiftFunctor E m)) _ _
    (NatIso.ofComponents (fun X₁ ↦ (G'.obj (L₁.obj X₁)).commShiftIso m) fun f ↦
      have := commShift_map_map L₁ L₂ W₁ W₂ G G' M f
      (NatTrans.shift_comm (G'.map (L₁.map f)) m).symm)

private lemma shiftIsoOfLocalization_app_obj (m : M) (X₁ : C₁) :
    letI := commShiftObjMap L₁ L₂ W₁ W₂ G G' M
    (shiftIsoOfLocalization L₁ L₂ W₁ W₂ G G' M m).app (L₁.obj X₁) =
      (G'.obj (L₁.obj X₁)).commShiftIso m := by
  ext
  simp [shiftIsoOfLocalization]

/-- Every functor `G'.obj Y` commutes with shifts, by transport from an object `L₁.obj X₁`. -/
@[instance_reducible]
private noncomputable def commShiftObjOfLocalization (Y : D₁) : (G'.obj Y).CommShift M :=
  letI := commShiftObjMap L₁ L₂ W₁ W₂ G G' M
  haveI := essSurj L₁ W₁
  CommShift.ofIso (G'.mapIso (L₁.objObjPreimageIso Y)) M

private lemma commShiftObjOfLocalization_commShiftIso (Y : D₁) (m : M) :
    letI := commShiftObjOfLocalization L₁ L₂ W₁ W₂ G G' M
    (G'.obj Y).commShiftIso m = (shiftIsoOfLocalization L₁ L₂ W₁ W₂ G G' M m).app Y := by
  let := commShiftObjMap L₁ L₂ W₁ W₂ G G' M
  have := essSurj L₁ W₁
  ext Z
  have h := congr_app ((shiftIsoOfLocalization L₁ L₂ W₁ W₂ G G' M m).hom.naturality
    (L₁.objObjPreimageIso Y).hom) Z
  have h₁ := congr_app (congr_arg Iso.hom
    (shiftIsoOfLocalization_app_obj L₁ L₂ W₁ W₂ G G' M m (L₁.objPreimage Y))) Z
  refine (CommShift.ofIso_commShiftIso_hom_app (G'.mapIso (L₁.objObjPreimageIso Y)) M m Z).trans ?_
  dsimp at h h₁ ⊢
  rw [← h₁, ← h, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
  simp

private lemma commShift_map_of_localization {X Y : D₁} (f : X ⟶ Y) :
    letI := commShiftObjOfLocalization L₁ L₂ W₁ W₂ G G' M
    NatTrans.CommShift (G'.map f) M := by
  let := commShiftObjOfLocalization L₁ L₂ W₁ W₂ G G' M
  refine ⟨fun m ↦ ?_⟩
  rw [commShiftObjOfLocalization_commShiftIso, commShiftObjOfLocalization_commShiftIso]
  exact ((shiftIsoOfLocalization L₁ L₂ W₁ W₂ G G' M m).hom.naturality f).symm

private lemma commShiftObjOfLocalization_hom_app (X₁ : C₁) (X₂ : C₂) (m : M) :
    letI := commShiftObjOfLocalization L₁ L₂ W₁ W₂ G G' M
    (G'.obj (L₁.obj X₁)).map ((L₂.commShiftIso m).hom.app X₂) ≫
        ((G'.obj (L₁.obj X₁)).commShiftIso m).hom.app (L₂.obj X₂) =
      ((Lifting₂.iso L₁ L₂ W₁ W₂ G G').hom.app X₁).app (X₂⟦m⟧) ≫
        ((G.obj X₁).commShiftIso m).hom.app X₂ ≫
          (((Lifting₂.iso L₁ L₂ W₁ W₂ G G').inv.app X₁).app X₂)⟦m⟧' := by
  let lift := Lifting₂.fst L₁ L₂ W₁ W₂ G G' X₁
  rw [commShiftObjOfLocalization_commShiftIso, shiftIsoOfLocalization_app_obj]
  refine (_ ≫= commShiftOfLocalization_iso_hom_app L₂ W₂ (G.obj X₁) (G'.obj (L₁.obj X₁))
    m X₂).trans ?_
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id, Category.id_comp]
  simp [lift]

/-- The value of the shift comparison after a morphism `f : L₁.obj X₁ ⟶ Y`, when `f` followed by a
morphism `r` out of `(G'.obj Y).obj (L₂.obj X₂)` is known in terms of `G`. -/
private lemma map_app_comp_commShiftObjOfLocalization_hom_app {X₁ : C₁} {Y : D₁}
    (f : L₁.obj X₁ ⟶ Y) (X₂ : C₂) (m : M) {T : E} (r : (G'.obj Y).obj (L₂.obj X₂) ⟶ T)
    (s : (G.obj X₁).obj X₂ ⟶ T)
    (H : (G'.map f).app (L₂.obj X₂) ≫ r =
      ((Lifting₂.iso L₁ L₂ W₁ W₂ G G').hom.app X₁).app X₂ ≫ s) :
    letI := commShiftObjOfLocalization L₁ L₂ W₁ W₂ G G' M
    (G'.obj (L₁.obj X₁)).map ((L₂.commShiftIso m).hom.app X₂) ≫
        (G'.map f).app ((L₂.obj X₂)⟦m⟧) ≫ ((G'.obj Y).commShiftIso m).hom.app (L₂.obj X₂) ≫ r⟦m⟧' =
      ((Lifting₂.iso L₁ L₂ W₁ W₂ G G').hom.app X₁).app (X₂⟦m⟧) ≫
        ((G.obj X₁).commShiftIso m).hom.app X₂ ≫ s⟦m⟧' := by
  let := commShiftObjOfLocalization L₁ L₂ W₁ W₂ G G' M
  have := commShift_map_of_localization L₁ L₂ W₁ W₂ G G' M f
  have q := commShiftObjOfLocalization_hom_app L₁ L₂ W₁ W₂ G G' M X₁ X₂ m
  rw [← NatTrans.shift_app_comm_assoc, reassoc_of% q, ← Functor.map_comp, H, ← Functor.map_comp,
    ← NatTrans.comp_app_assoc, Iso.inv_hom_id_app, NatTrans.id_app, Category.id_comp]

end OneVariable

variable {M : Type*} [AddCommMonoid M] [HasShift C₁ M] [HasShift D₁ M] [HasShift C₂ M]
  [HasShift D₂ M] [HasShift E M]

variable [L₁.IsLocalization W₁] [L₂.IsLocalization W₂] [L₁.CommShift M] [L₂.CommShift M]
  (h : CommShift₂Setup E M) [G.CommShift₂ h]

/-- The interchange law of a localized bifunctor. -/
private lemma commShift₂OfLocalization_comm (Y₁ : D₁) (Y₂ : D₂) (m n : M) :
    letI := commShiftObjOfLocalization L₁ L₂ W₁ W₂ G G' M
    letI := commShiftObjOfLocalization L₂ L₁ W₂ W₁ G.flip G'.flip M
    ((G'.obj (Y₁⟦m⟧)).commShiftIso n).hom.app Y₂ ≫
        (((G'.flip.obj Y₂).commShiftIso m).hom.app Y₁)⟦n⟧' =
      ((G'.flip.obj (Y₂⟦n⟧)).commShiftIso m).hom.app Y₁ ≫
        (((G'.obj Y₁).commShiftIso n).hom.app Y₂)⟦m⟧' ≫
          (shiftComm ((G'.obj Y₁).obj Y₂) m n).inv ≫ (h.ε m n).val.app _ := by
  let := commShiftObjOfLocalization L₁ L₂ W₁ W₂ G G' M
  let := commShiftObjOfLocalization L₂ L₁ W₂ W₁ G.flip G'.flip M
  have {X Y : D₁} (f : X ⟶ Y) := commShift_map_of_localization L₁ L₂ W₁ W₂ G G' M f
  have {X Y : D₂} (f : X ⟶ Y) := commShift_map_of_localization L₂ L₁ W₂ W₁ G.flip G'.flip M f
  have := essSurj L₁ W₁
  have := essSurj L₂ W₂
  refine commShift₂_comm_of_iso G' h (L₁.objObjPreimageIso Y₁) (L₂.objObjPreimageIso Y₂) m n ?_
  generalize L₁.objPreimage Y₁ = X₁
  generalize L₂.objPreimage Y₂ = X₂
  -- `ℓ` identifies `G'` with `G`, and `p` compares the shifts of `C₁` and `C₂` with those of `D₁`
  -- and `D₂`. After composition with `p`, each side is the same side for `G`, conjugated by `ℓ`.
  let ℓ (X₁ : C₁) (X₂ : C₂) : (G'.obj (L₁.obj X₁)).obj (L₂.obj X₂) ≅ (G.obj X₁).obj X₂ :=
    ((Lifting₂.iso L₁ L₂ W₁ W₂ G G').app X₁).app X₂
  let p := (G'.obj (L₁.obj (X₁⟦m⟧))).map ((L₂.commShiftIso n).hom.app X₂) ≫
    (G'.map ((L₁.commShiftIso m).hom.app X₁)).app ((L₂.obj X₂)⟦n⟧)
  have hl : p ≫ ((G'.obj ((L₁.obj X₁)⟦m⟧)).commShiftIso n).hom.app (L₂.obj X₂) ≫
        (((G'.flip.obj (L₂.obj X₂)).commShiftIso m).hom.app (L₁.obj X₁))⟦n⟧' =
      (ℓ (X₁⟦m⟧) (X₂⟦n⟧)).hom ≫ ((G.obj (X₁⟦m⟧)).commShiftIso n).hom.app X₂ ≫
        (((G.flip.obj X₂).commShiftIso m).hom.app X₁ ≫ (ℓ X₁ X₂).inv⟦m⟧')⟦n⟧' := by
    have q := commShiftObjOfLocalization_hom_app L₂ L₁ W₂ W₁ G.flip G'.flip M X₂ X₁ m
    simp only [Lifting₂.flip_iso_hom_app_app, Lifting₂.flip_iso_inv_app_app] at q
    rw [Category.assoc]
    exact map_app_comp_commShiftObjOfLocalization_hom_app L₁ L₂ W₁ W₂ G G' M _ X₂ n _ _ q
  have hr : p ≫ ((G'.flip.obj ((L₂.obj X₂)⟦n⟧)).commShiftIso m).hom.app (L₁.obj X₁) ≫
        (((G'.obj (L₁.obj X₁)).commShiftIso n).hom.app (L₂.obj X₂))⟦m⟧' =
      (ℓ (X₁⟦m⟧) (X₂⟦n⟧)).hom ≫ ((G.flip.obj (X₂⟦n⟧)).commShiftIso m).hom.app X₁ ≫
        (((G.obj X₁).commShiftIso n).hom.app X₂ ≫ (ℓ X₁ X₂).inv⟦n⟧')⟦m⟧' := by
    have q := map_app_comp_commShiftObjOfLocalization_hom_app L₂ L₁ W₂ W₁ G.flip G'.flip M
      ((L₂.commShiftIso n).hom.app X₂) X₁ m (((G'.obj (L₁.obj X₁)).commShiftIso n).hom.app _)
      (((G.obj X₁).commShiftIso n).hom.app X₂ ≫ (ℓ X₁ X₂).inv⟦n⟧')
      (by simpa [ℓ] using commShiftObjOfLocalization_hom_app L₁ L₂ W₁ W₂ G G' M X₁ X₂ n)
    simp only [Lifting₂.flip_iso_hom_app_app] at q
    dsimp [p, ℓ] at q ⊢
    rw [Category.assoc, NatTrans.naturality_assoc, q]
  have c := (shiftFunctorComm E m n).inv.naturality (ℓ X₁ X₂).inv
  have d := (h.ε m n).val.naturality ((ℓ X₁ X₂).inv⟦m⟧'⟦n⟧')
  have h₀ := G.commShift₂_comm h X₁ X₂ m n
  dsimp at c d h₀ ⊢
  rw [← cancel_epi p, hl, reassoc_of% hr]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% h₀, reassoc_of% c, d]

/-- **Localized bifunctors commute with shifts.** Let the bifunctor `G' : D₁ ⥤ D₂ ⥤ E` lift
`G : C₁ ⥤ C₂ ⥤ E` along localization functors `L₁ : C₁ ⥤ D₁` and `L₂ : C₂ ⥤ D₂` which commute with
shifts. If `G` commutes with shifts in both variables, then so does `G'`, with the same interchange
law. -/
@[instance_reducible]
noncomputable def commShift₂OfLocalization : G'.CommShift₂ h where
  commShiftObj := commShiftObjOfLocalization L₁ L₂ W₁ W₂ G G' M
  commShift_map := commShift_map_of_localization L₁ L₂ W₁ W₂ G G' M
  commShiftFlipObj := commShiftObjOfLocalization L₂ L₁ W₂ W₁ G.flip G'.flip M
  commShift_flip_map := commShift_map_of_localization L₂ L₁ W₂ W₁ G.flip G'.flip M
  comm := commShift₂OfLocalization_comm L₁ L₂ W₁ W₂ G G' h

/-- The shift comparison of a localized bifunctor in the second variable, on objects that come from
`C₁` and `C₂`. -/
@[reassoc]
lemma commShift₂OfLocalization_obj_hom_app (X₁ : C₁) (X₂ : C₂) (m : M) :
    letI := commShift₂OfLocalization L₁ L₂ W₁ W₂ G G' h
    (G'.obj (L₁.obj X₁)).map ((L₂.commShiftIso m).hom.app X₂) ≫
        ((G'.obj (L₁.obj X₁)).commShiftIso m).hom.app (L₂.obj X₂) =
      ((Lifting₂.iso L₁ L₂ W₁ W₂ G G').hom.app X₁).app (X₂⟦m⟧) ≫
        ((G.obj X₁).commShiftIso m).hom.app X₂ ≫
          (((Lifting₂.iso L₁ L₂ W₁ W₂ G G').inv.app X₁).app X₂)⟦m⟧' :=
  commShiftObjOfLocalization_hom_app L₁ L₂ W₁ W₂ G G' M X₁ X₂ m

/-- The shift comparison of a localized bifunctor in the first variable, on objects that come from
`C₁` and `C₂`. -/
@[reassoc]
lemma commShift₂OfLocalization_flip_obj_hom_app (X₁ : C₁) (X₂ : C₂) (m : M) :
    letI := commShift₂OfLocalization L₁ L₂ W₁ W₂ G G' h
    (G'.map ((L₁.commShiftIso m).hom.app X₁)).app (L₂.obj X₂) ≫
        ((G'.flip.obj (L₂.obj X₂)).commShiftIso m).hom.app (L₁.obj X₁) =
      ((Lifting₂.iso L₁ L₂ W₁ W₂ G G').hom.app (X₁⟦m⟧)).app X₂ ≫
        ((G.flip.obj X₂).commShiftIso m).hom.app X₁ ≫
          (((Lifting₂.iso L₁ L₂ W₁ W₂ G G').inv.app X₁).app X₂)⟦m⟧' :=
  commShiftObjOfLocalization_hom_app L₂ L₁ W₂ W₁ G.flip G'.flip M X₂ X₁ m

/-- The isomorphism that exhibits `G'` as a lift of `G` commutes with shifts in the second
variable. -/
lemma commShift_lifting₂Iso_hom_app (X₁ : C₁) :
    letI := commShift₂OfLocalization L₁ L₂ W₁ W₂ G G' h
    NatTrans.CommShift (F₁ := L₂ ⋙ G'.obj (L₁.obj X₁))
      ((Lifting₂.iso L₁ L₂ W₁ W₂ G G').hom.app X₁) M := by
  let := commShift₂OfLocalization L₁ L₂ W₁ W₂ G G' h
  refine ⟨fun m ↦ ?_⟩
  ext X₂
  have := commShift₂OfLocalization_obj_hom_app L₁ L₂ W₁ W₂ G G' h X₁ X₂ m
  dsimp at this ⊢
  rw [commShiftIso_comp_hom_app, this]
  simp [← Functor.map_comp, ← NatTrans.comp_app]

/-- The isomorphism that exhibits `G'` as a lift of `G` commutes with shifts in the first
variable. -/
lemma commShift_lifting₂Iso_hom_flip_app (X₂ : C₂) :
    letI := commShift₂OfLocalization L₁ L₂ W₁ W₂ G G' h
    NatTrans.CommShift (F₁ := L₁ ⋙ G'.flip.obj (L₂.obj X₂))
      ((Lifting₂.iso L₂ L₁ W₂ W₁ G.flip G'.flip).hom.app X₂) M := by
  let := commShift₂OfLocalization L₁ L₂ W₁ W₂ G G' h
  refine ⟨fun m ↦ ?_⟩
  ext X₁
  have := commShift₂OfLocalization_flip_obj_hom_app L₁ L₂ W₁ W₂ G G' h X₁ X₂ m
  dsimp at this ⊢
  rw [commShiftIso_comp_hom_app, Lifting₂.flip_iso_hom_app_app]
  dsimp
  rw [this]
  simp [← Functor.map_comp, ← NatTrans.comp_app]

end Bifunctor

end CategoryTheory.Functor
