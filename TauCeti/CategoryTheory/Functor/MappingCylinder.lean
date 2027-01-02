/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.InducedCategory
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration.Examples
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

/-!
# The mapping cylinder and the mapping path category of a functor

Every functor `F : C ⥤ D` factors strictly in two ways:

* through its mapping cylinder `F.MappingCylinder`, whose objects are those of `C` and of `D` and
  whose morphisms are the morphisms of `D` between the images, as a functor that is injective on
  objects followed by an equivalence that is surjective on objects. The target is included too, and
  a functor out of the mapping cylinder is the same as functors `G : C ⥤ E` and `H : D ⥤ E` with an
  isomorphism `G ≅ F ⋙ H` (`MappingCylinder.desc`, `MappingCylinder.functor_ext`);
* through its mapping path category, the categorical pullback of `F` and `𝟭 D`, whose objects are
  triples of an object `c` of `C`, an object `d` of `D` and an isomorphism `F.obj c ≅ d`, as the
  equivalence `F.mappingPathInclusion`, which is injective on objects, followed by the second
  projection, which is an isofibration
  (`CategoryTheory.Limits.CategoricalPullback.isIsofibration_π₂`).

The functors defined here are exposed, since the statements on their values on morphisms do not
type-check without their values on objects.

## References

* Charles Rezk, *A model category for categories*, proof of Theorem 3.1.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D)

/-- The mapping cylinder of a functor `F : C ⥤ D`: the objects are those of `C` and of `D`, and the
morphisms are the morphisms of `D` between the images of the objects under `F` and the identity. -/
abbrev MappingCylinder :=
  InducedCategory D (Sum.elim F.obj id)

namespace MappingCylinder

/-- The inclusion of the source of a functor in its mapping cylinder. -/
@[expose] def inclusion : C ⥤ F.MappingCylinder where
  obj c := .inl c
  map f := InducedCategory.homMk (F.map f)
  map_id X := InducedCategory.hom_ext (F.map_id X)
  map_comp f g := InducedCategory.hom_ext (F.map_comp f g)

/-- The projection of the mapping cylinder of a functor to its target. -/
@[expose] def projection : F.MappingCylinder ⥤ D :=
  inducedFunctor _

@[simp] theorem inclusion_obj (c : C) : (inclusion F).obj c = .inl c := rfl

@[simp] theorem inclusion_map_hom {X Y : C} (f : X ⟶ Y) :
    ((inclusion F).map f).hom = F.map f := rfl

@[simp] theorem projection_obj_inl (c : C) : (projection F).obj (.inl c) = F.obj c := rfl

@[simp] theorem projection_obj_inr (d : D) : (projection F).obj (.inr d) = d := rfl

@[simp] theorem projection_map {X Y : F.MappingCylinder} (f : X ⟶ Y) :
    (projection F).map f = f.hom := rfl

/-- A functor is the inclusion in its mapping cylinder followed by the projection. -/
@[simp] theorem inclusion_comp_projection : inclusion F ⋙ projection F = F := rfl

/-- The inclusion in the mapping cylinder is injective on objects. -/
theorem inclusion_obj_injective : Function.Injective (inclusion F).obj :=
  Sum.inl_injective

/-- The projection of the mapping cylinder is surjective on objects. -/
theorem projection_obj_surjective : Function.Surjective (projection F).obj :=
  fun d ↦ ⟨.inr d, projection_obj_inr F d⟩

/-- The projection of the mapping cylinder is full. -/
instance full_projection : (projection F).Full := by
  unfold projection
  infer_instance

/-- The projection of the mapping cylinder is faithful. -/
instance faithful_projection : (projection F).Faithful := by
  unfold projection
  infer_instance

/-- The projection of the mapping cylinder is essentially surjective. -/
instance essSurj_projection : (projection F).EssSurj :=
  essSurj_of_surj (projection_obj_surjective F)

/-- The projection of the mapping cylinder is an equivalence of categories. -/
instance isEquivalence_projection : (projection F).IsEquivalence where

/-! ### The inclusion of the target -/

/-- The inclusion of the target of a functor in its mapping cylinder. -/
@[expose] def targetInclusion : D ⥤ F.MappingCylinder where
  obj d := .inr d
  map f := InducedCategory.homMk f

@[simp] theorem targetInclusion_obj (d : D) : (targetInclusion F).obj d = .inr d := rfl

@[simp] theorem targetInclusion_map_hom {X Y : D} (f : X ⟶ Y) :
    ((targetInclusion F).map f).hom = f := rfl

/-- The inclusion of the target in the mapping cylinder is a section of the projection. -/
@[simp] theorem targetInclusion_comp_projection : targetInclusion F ⋙ projection F = 𝟭 D := rfl

/-- The inclusion of the target in the mapping cylinder is injective on objects. -/
theorem targetInclusion_obj_injective : Function.Injective (targetInclusion F).obj :=
  Sum.inr_injective

/-- The inclusion of the target in the mapping cylinder is an equivalence of categories. -/
instance isEquivalence_targetInclusion : (targetInclusion F).IsEquivalence :=
  have : (targetInclusion F ⋙ projection F).IsEquivalence := by
    rw [targetInclusion_comp_projection]
    infer_instance
  isEquivalence_of_comp_right _ (projection F)

/-- In the mapping cylinder an object `c` of the source is isomorphic to its image `F.obj c` in the
target, naturally in `c`. -/
@[expose] def inclusionIso : inclusion F ≅ F ⋙ targetInclusion F :=
  NatIso.ofComponents (fun c ↦ InducedCategory.isoMk (Iso.refl (F.obj c)))
    fun f ↦ InducedCategory.hom_ext ((Category.comp_id (F.map f)).trans
      (Category.id_comp (F.map f)).symm)

@[simp] theorem inclusionIso_hom_app_hom (c : C) :
    ((inclusionIso F).hom.app c).hom = 𝟙 (F.obj c) := rfl

@[simp] theorem inclusionIso_inv_app_hom (c : C) :
    ((inclusionIso F).inv.app c).hom = 𝟙 (F.obj c) := rfl

/-! ### The universal property -/

section Desc

variable {F} {E : Type u₃} [Category.{v₃} E] {G : C ⥤ E} {H : D ⥤ E}

/-- The isomorphism from the value of `desc α` at `X` to that of `H` at the projection of `X`: it is
`α` on the objects of `C` and the identity on those of `D`. -/
@[expose] def descObjIso (α : G ≅ F ⋙ H) : ∀ X : F.MappingCylinder,
    Sum.elim G.obj H.obj X ≅ H.obj ((projection F).obj X)
  | .inl c => α.app c
  | .inr d => Iso.refl (H.obj d)

@[simp] theorem descObjIso_inl (α : G ≅ F ⋙ H) (c : C) : descObjIso α (.inl c) = α.app c := rfl

@[simp] theorem descObjIso_inr (α : G ≅ F ⋙ H) (d : D) :
    descObjIso α (.inr d) = Iso.refl (H.obj d) := rfl

/-- **Functors out of the mapping cylinder.** Functors `G : C ⥤ E` and `H : D ⥤ E` with an
isomorphism `α : G ≅ F ⋙ H` define a functor on the mapping cylinder of `F : C ⥤ D`, which is `G` on
`C` and `H` on `D` (`inclusion_comp_desc`, `targetInclusion_comp_desc`) and sends the isomorphism
`inclusionIso F` to `α` (`desc_map_inclusionIso_hom_app`). -/
@[expose] def desc (α : G ≅ F ⋙ H) : F.MappingCylinder ⥤ E where
  obj X := Sum.elim G.obj H.obj X
  map {X Y} f := (descObjIso α X).hom ≫ H.map f.hom ≫ (descObjIso α Y).inv
  map_id X := by
    rw [InducedCategory.id_hom]
    exact (congrArg (_ ≫ · ≫ _) (H.map_id _)).trans (by simp)
  map_comp f g := by
    have h {a b c x y z : E} (p : a ⟶ x) (f : x ⟶ y) (e : b ≅ y) (g : y ⟶ z) (q : z ⟶ c) :
        p ≫ (f ≫ g) ≫ q = (p ≫ f ≫ e.inv) ≫ e.hom ≫ g ≫ q := by simp
    exact (congrArg (_ ≫ · ≫ _) (H.map_comp f.hom g.hom)).trans (h _ _ _ _ _)

@[simp] theorem desc_obj_inl (α : G ≅ F ⋙ H) (c : C) : (desc α).obj (.inl c) = G.obj c := rfl

@[simp] theorem desc_obj_inr (α : G ≅ F ⋙ H) (d : D) : (desc α).obj (.inr d) = H.obj d := rfl

theorem desc_map (α : G ≅ F ⋙ H) {X Y : F.MappingCylinder} (f : X ⟶ Y) :
    (desc α).map f = (descObjIso α X).hom ≫ H.map f.hom ≫ (descObjIso α Y).inv := rfl

/-- The functor `desc α` restricts to `G` on the source. -/
@[simp] theorem inclusion_comp_desc (α : G ≅ F ⋙ H) : inclusion F ⋙ desc α = G :=
  Functor.ext (fun _ ↦ rfl) fun c c' f ↦ by
    have h : α.hom.app c ≫ H.map (F.map f) ≫ α.inv.app c' = G.map f := by
      rw [← Functor.comp_map, ← α.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
    exact h.trans (by rw [Category.id_comp, Category.comp_id] : G.map f = 𝟙 _ ≫ G.map f ≫ 𝟙 _)

/-- The functor `desc α` restricts to `H` on the target. -/
@[simp] theorem targetInclusion_comp_desc (α : G ≅ F ⋙ H) : targetInclusion F ⋙ desc α = H :=
  Functor.ext (fun _ ↦ rfl) fun d d' f ↦ by
    exact (rfl : 𝟙 _ ≫ H.map f ≫ 𝟙 _ = 𝟙 _ ≫ H.map f ≫ 𝟙 _)

/-- The functor `desc α` sends the isomorphism between the two inclusions to `α`. -/
@[simp] theorem desc_map_inclusionIso_hom_app (α : G ≅ F ⋙ H) (c : C) :
    (desc α).map ((inclusionIso F).hom.app c) = α.hom.app c := by
  exact (congrArg (α.hom.app c ≫ ·) ((Category.comp_id _).trans (H.map_id _))).trans
    (Category.comp_id _)

/-- Two functors out of the mapping cylinder are equal if their restrictions to the source and to
the target are, and if they agree on the isomorphism between the two inclusions. -/
theorem functor_ext {K K' : F.MappingCylinder ⥤ E} (h₁ : inclusion F ⋙ K = inclusion F ⋙ K')
    (h₂ : targetInclusion F ⋙ K = targetInclusion F ⋙ K')
    (h : ∀ c, K.map ((inclusionIso F).hom.app c) = eqToHom (Functor.congr_obj h₁ c) ≫
      K'.map ((inclusionIso F).hom.app c) ≫ eqToHom (Functor.congr_obj h₂ (F.obj c)).symm) :
    K = K' := by
  have hobj : ∀ X, K.obj X = K'.obj X
    | .inl c => Functor.congr_obj h₁ c
    | .inr d => Functor.congr_obj h₂ d
  have hid (X : F.MappingCylinder) :
      K.map (𝟙 X) = eqToHom (hobj X) ≫ K'.map (𝟙 X) ≫ eqToHom (hobj X).symm := by simp
  -- Every object is isomorphic to one of the target, by an isomorphism on which `K`, `K'` agree.
  have hr : ∀ X : F.MappingCylinder, ∃ r : X ≅ (targetInclusion F).obj ((projection F).obj X),
      r.hom.hom = 𝟙 _ ∧
        K.map r.hom = eqToHom (hobj X) ≫ K'.map r.hom ≫ eqToHom (hobj _).symm
    | .inl c => ⟨(inclusionIso F).app c, rfl, h c⟩
    | .inr d => ⟨Iso.refl _, rfl, hid (.inr d)⟩
  refine Functor.ext hobj fun X Y f ↦ ?_
  obtain ⟨r, hr₁, hr₂⟩ := hr X
  obtain ⟨s, hs₁, hs₂⟩ := hr Y
  have hf : f ≫ s.hom = r.hom ≫ (targetInclusion F).map ((projection F).map f) :=
    InducedCategory.hom_ext (by
      rw [InducedCategory.comp_hom, InducedCategory.comp_hom, hr₁, hs₁]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have ht := Functor.congr_hom h₂ ((projection F).map f)
  simp only [Functor.comp_map] at ht
  have hf' := congrArg K'.map hf
  rw [Functor.map_comp, Functor.map_comp] at hf'
  rw [← cancel_mono (K.map s.hom), ← K.map_comp, hf, K.map_comp, hr₂, ht, hs₂]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% hf']

end Desc

/-- The projection of the mapping cylinder is an isofibration. -/
instance isIsofibration_projection : (projection F).IsIsofibration :=
  IsIsofibration.of_obj_surjective _ (projection_obj_surjective F)

end MappingCylinder

open Limits

/-- The inclusion of the source of a functor `F : C ⥤ D` in its mapping path category, the
categorical pullback of `F` and `𝟭 D`: it sends `c` to `c` and `F.obj c` with the identity. -/
@[expose] def mappingPathInclusion : C ⥤ CategoricalPullback F (𝟭 D) :=
  CategoricalPullback.patchingFunctor (F.leftUnitor ≪≫ F.rightUnitor.symm)

@[simp] theorem mappingPathInclusion_obj_fst (c : C) : (F.mappingPathInclusion.obj c).fst = c := rfl

@[simp] theorem mappingPathInclusion_obj_snd (c : C) :
    (F.mappingPathInclusion.obj c).snd = F.obj c := rfl

@[simp] theorem mappingPathInclusion_obj_iso (c : C) :
    (F.mappingPathInclusion.obj c).iso = Iso.refl (F.obj c) :=
  Iso.ext (Category.comp_id _)

@[simp] theorem mappingPathInclusion_map_fst {X Y : C} (f : X ⟶ Y) :
    (F.mappingPathInclusion.map f).fst = f := rfl

@[simp] theorem mappingPathInclusion_map_snd {X Y : C} (f : X ⟶ Y) :
    (F.mappingPathInclusion.map f).snd = F.map f := rfl

/-- The inclusion in the mapping path category is a section of the first projection. -/
@[simp] theorem mappingPathInclusion_comp_π₁ :
    F.mappingPathInclusion ⋙ CategoricalPullback.π₁ F (𝟭 D) = 𝟭 C := rfl

/-- A functor is the inclusion in its mapping path category followed by the second projection. -/
@[simp] theorem mappingPathInclusion_comp_π₂ :
    F.mappingPathInclusion ⋙ CategoricalPullback.π₂ F (𝟭 D) = F := rfl

/-- The inclusion in the mapping path category is injective on objects. -/
theorem mappingPathInclusion_obj_injective : Function.Injective F.mappingPathInclusion.obj :=
  fun _ _ h ↦ congrArg CategoricalPullback.fst h

/-- The inclusion in the mapping path category is an equivalence of categories. -/
instance isEquivalence_mappingPathInclusion : F.mappingPathInclusion.IsEquivalence :=
  have : (F.mappingPathInclusion ⋙ CategoricalPullback.π₁ F (𝟭 D)).IsEquivalence := by
    rw [mappingPathInclusion_comp_π₁]
    infer_instance
  isEquivalence_of_comp_right _ (CategoricalPullback.π₁ F (𝟭 D))

end CategoryTheory.Functor
