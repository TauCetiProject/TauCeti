/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Basic
public import TauCeti.CategoryTheory.Monoidal.EqToHom

/-!
# Tensor products of modules over a functor

The tensor product of two modules `M` and `N` over a presheaf `F` on the algebraic affine site is
computed pointwise: its value at a point `x ∈ F(A)` is `M_x ⊗_A N_x`. Its base change
isomorphisms are those of `M` and `N`, through the comonoidal structure of extension of scalars
`B ⊗_A (M_x ⊗_A N_x) ≅ (B ⊗_A M_x) ⊗_B (B ⊗_A N_x)`; the unit and cocycle conditions follow from
the monoidality of the unitor and compositor of extension of scalars. With the structure sheaf as
unit and the pointwise associator, unitors and symmetry, this makes `Module F` a symmetric
monoidal category.

## Main declarations

* `TauCeti.FunctorOfPoints.Module.tensorObj M N`, `TauCeti.FunctorOfPoints.Module.tensorHom`:
  the pointwise tensor product of modules and of morphisms.
* `TauCeti.FunctorOfPoints.Module.associator`, `TauCeti.FunctorOfPoints.Module.leftUnitor`,
  `TauCeti.FunctorOfPoints.Module.rightUnitor`, `TauCeti.FunctorOfPoints.Module.braiding`: the
  pointwise structure isomorphisms, the unit being `Module.structureSheaf F`.
* The `MonoidalCategory` and `SymmetricCategory` instances on `Module F`.
* Evaluation and pullback are braided monoidal functors. The identity and composition
  isomorphisms `pullbackId` and `pullbackComp` are monoidal.
-/

@[expose] public section

universe u

open CategoryTheory Opposite MonoidalCategory Functor.OplaxMonoidal

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

namespace Module

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- The pointwise tensor product of two modules over `F`. -/
@[simps obj, implicit_reducible]
noncomputable def tensorObj (M N : Module F) : Module F where
  obj x := M.obj x ⊗ N.obj x
  baseChange φ x := (Functor.Monoidal.μIso (ModuleCat.extendScalars.{u, u, u} _) _ _).symm ≪≫
    (M.baseChange φ x ⊗ᵢ N.baseChange φ x)
  baseChange_id {A} x := by
    have key := ModuleCat.δ_extendScalarsId'_hom_app
      (rfl : ((𝟙 A : A ⟶ A).hom : A →+* A) = RingHom.id A) (M.obj x) (N.obj x)
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom,
      M.baseChange_id, N.baseChange_id, ← tensorHom_comp_tensorHom]
    -- Abstract the unitor, whose statement only typechecks up to unfolding.
    generalize ModuleCat.extendScalarsId'
      (rfl : ((𝟙 A : A ⟶ A).hom : A →+* A) = RingHom.id A) = e at key ⊢
    rw [reassoc_of% key, TauCeti.eqToHom_tensorHom_eqToHom (by simp) (by simp)]
  baseChange_comp {A B C} φ ψ x := by
    have key := ModuleCat.δ_extendScalarsComp'_hom_app (φ.hom : A →+* B) (ψ.hom : B →+* C)
      ((φ ≫ ψ).hom : A →+* C) rfl (M.obj x) (N.obj x)
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom,
      M.baseChange_comp, N.baseChange_comp, ← tensorHom_comp_tensorHom, Functor.map_comp,
      Category.assoc]
    -- Abstract the compositor, whose statement only typechecks up to unfolding.
    generalize ModuleCat.extendScalarsComp' (φ.hom : A →+* B) (ψ.hom : B →+* C)
      ((φ ≫ ψ).hom : A →+* C) rfl = c at key ⊢
    rw [reassoc_of% key, δ_natural_assoc, TauCeti.eqToHom_tensorHom_eqToHom (by simp) (by simp)]

variable {M M' N N' P : Module F}

@[simp]
lemma tensorObj_baseChange_hom {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A))) :
    ((tensorObj M N).baseChange φ x).hom =
      δ (ModuleCat.extendScalars.{u, u, u} (φ.hom : A →+* B)) (M.obj x) (N.obj x) ≫
        ((M.baseChange φ x).hom ⊗ₘ (N.baseChange φ x).hom) :=
  rfl

/-- The pointwise tensor product of two morphisms of modules over `F`. -/
noncomputable def tensorHom (f : M ⟶ M') (g : N ⟶ N') : tensorObj M N ⟶ tensorObj M' N' where
  app x := f.app x ⊗ₘ g.app x
  naturality φ x := by
    simp only [tensorObj_obj, tensorObj_baseChange_hom]
    rw [← δ_natural_assoc, tensorHom_comp_tensorHom, Hom.naturality, Hom.naturality,
      ← tensorHom_comp_tensorHom, Category.assoc]

/-- The associator of the pointwise tensor product. -/
noncomputable def associator (M N P : Module F) :
    tensorObj (tensorObj M N) P ≅ tensorObj M (tensorObj N P) :=
  isoMk (fun x ↦ α_ (M.obj x) (N.obj x) (P.obj x)) fun φ x ↦ by
    simp only [tensorObj_obj, tensorObj_baseChange_hom, Category.assoc]
    rw [← whiskerLeft_comp_tensorHom, ← whiskerRight_comp_tensorHom, ← associativity_assoc]
    simp only [Category.assoc, associator_naturality]

/-- The left unitor of the pointwise tensor product. -/
noncomputable def leftUnitor (M : Module F) : tensorObj (structureSheaf F) M ≅ M :=
  isoMk (fun x ↦ λ_ (M.obj x)) fun φ x ↦ by
    simp only [tensorObj_obj, tensorObj_baseChange_hom, structureSheaf_baseChange, Iso.symm_hom,
      Functor.Monoidal.εIso_inv, Category.assoc]
    -- The value of the structure sheaf at `x` is the monoidal unit by definition.
    change _ = δ _ (𝟙_ _) (M.obj x) ≫ (η _ ⊗ₘ (M.baseChange φ x).hom) ≫ (λ_ _).hom
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, left_unitality_hom_assoc]
    -- What remains differs from reflexivity only in writing `(structureSheaf F).obj x` for the
    -- unit `𝟙_ (ModuleCat A)` in implicit arguments.
    rfl

/-- The right unitor of the pointwise tensor product. -/
noncomputable def rightUnitor (M : Module F) : tensorObj M (structureSheaf F) ≅ M :=
  isoMk (fun x ↦ ρ_ (M.obj x)) fun φ x ↦ by
    simp only [tensorObj_obj, tensorObj_baseChange_hom, structureSheaf_baseChange, Iso.symm_hom,
      Functor.Monoidal.εIso_inv, Category.assoc]
    -- The value of the structure sheaf at `x` is the monoidal unit by definition.
    change _ = δ _ (M.obj x) (𝟙_ _) ≫ ((M.baseChange φ x).hom ⊗ₘ η _) ≫ (ρ_ _).hom
    rw [tensorHom_def', Category.assoc, rightUnitor_naturality, right_unitality_hom_assoc]
    -- As for `leftUnitor`, only the presentation of the unit differs.
    rfl

noncomputable instance : MonoidalCategoryStruct (Module F) where
  tensorObj := tensorObj
  whiskerLeft M _ _ g := tensorHom (𝟙 M) g
  whiskerRight f N := tensorHom f (𝟙 N)
  tensorHom := tensorHom
  tensorUnit := structureSheaf F
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

@[simp]
lemma tensorHom_app' (f : M ⟶ M') (g : N ⟶ N') {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (f ⊗ₘ g).app x = f.app x ⊗ₘ g.app x :=
  rfl

@[simp]
lemma whiskerLeft_app (M : Module F) (g : N ⟶ N') {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) : (M ◁ g).app x = 𝟙 (M.obj x) ⊗ₘ g.app x :=
  rfl

@[simp]
lemma whiskerRight_app (f : M ⟶ M') (N : Module F) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) : (f ▷ N).app x = f.app x ⊗ₘ 𝟙 (N.obj x) :=
  rfl

@[simp]
lemma associator_hom_app' (M N P : Module F) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (α_ M N P).hom.app x = (α_ (M.obj x) (N.obj x) (P.obj x)).hom :=
  rfl

@[simp]
lemma leftUnitor_hom_app' (M : Module F) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (λ_ M).hom.app x = (λ_ (M.obj x)).hom :=
  rfl

@[simp]
lemma rightUnitor_hom_app' (M : Module F) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (ρ_ M).hom.app x = (ρ_ (M.obj x)).hom :=
  rfl

@[simp]
lemma leftUnitor_inv_app' (M : Module F) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (λ_ M).inv.app x = (λ_ (M.obj x)).inv :=
  rfl

@[simp]
lemma rightUnitor_inv_app' (M : Module F) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (ρ_ M).inv.app x = (ρ_ (M.obj x)).inv :=
  rfl

@[simp]
lemma tensorUnit_obj {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (𝟙_ (Module F)).obj x = 𝟙_ (ModuleCat.{u} A) :=
  rfl

@[simp]
lemma tensorObj_baseChange_hom' (M N : Module F) {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : F.obj (op (op A))) :
    ((M ⊗ N).baseChange φ x).hom =
      δ (ModuleCat.extendScalars.{u, u, u} (φ.hom : A →+* B)) (M.obj x) (N.obj x) ≫
        ((M.baseChange φ x).hom ⊗ₘ (N.baseChange φ x).hom) :=
  rfl

noncomputable instance : MonoidalCategory (Module F) :=
  .ofTensorHom
    (id_tensorHom_id := fun _ _ ↦ hom_ext fun _ ↦ id_tensorHom_id _ _)
    (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ ↦ hom_ext fun _ ↦ tensorHom_comp_tensorHom _ _ _ _)
    (associator_naturality := fun _ _ _ ↦ hom_ext fun _ ↦ associator_naturality _ _ _)
    (leftUnitor_naturality := fun _ ↦ hom_ext fun _ ↦
      (congrArg (· ≫ _) (id_tensorHom _ _)).trans (leftUnitor_naturality _))
    (rightUnitor_naturality := fun _ ↦ hom_ext fun _ ↦
      (congrArg (· ≫ _) (tensorHom_id _ _)).trans (rightUnitor_naturality _))
    (pentagon := fun M N P Q ↦ hom_ext fun x ↦ by
      simp only [comp_app, tensorHom_app', associator_hom_app', id_app, id_tensorHom,
        tensorHom_id]
      exact pentagon (M.obj x) (N.obj x) (P.obj x) (Q.obj x))
    (triangle := fun M N ↦ hom_ext fun x ↦ by
      simp only [comp_app, tensorHom_app', associator_hom_app', id_app, leftUnitor_hom_app',
        rightUnitor_hom_app']
      exact triangle (M.obj x) (N.obj x))

/-- The symmetry of the pointwise tensor product. -/
@[simps! hom_app]
noncomputable def braiding (M N : Module F) : tensorObj M N ≅ tensorObj N M :=
  isoMk (fun x ↦ β_ (M.obj x) (N.obj x)) fun φ x ↦ by
    simp only [tensorObj_obj, tensorObj_baseChange_hom, Category.assoc,
      BraidedCategory.braiding_naturality]
    rw [Functor.map_braiding_assoc, Functor.Monoidal.μ_δ_assoc]

@[simp]
lemma tensorObj_obj' (M N : Module F) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (M ⊗ N).obj x = M.obj x ⊗ N.obj x :=
  rfl

@[simp]
lemma associator_inv_app' (M N P : Module F) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (α_ M N P).inv.app x = (α_ (M.obj x) (N.obj x) (P.obj x)).inv :=
  rfl

noncomputable instance : SymmetricCategory (Module F) where
  braiding := braiding
  braiding_naturality_right M _ _ g := hom_ext fun x ↦ by
    simp
  braiding_naturality_left f N := hom_ext fun x ↦ by
    simp
  hexagon_forward M N P := hom_ext fun x ↦ by
    simpa only [comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app', braiding_hom_app,
      tensorObj_obj', id_tensorHom, tensorHom_id] using
      BraidedCategory.hexagon_forward (M.obj x) (N.obj x) (P.obj x)
  hexagon_reverse M N P := hom_ext fun x ↦ by
    simpa only [comp_app, whiskerLeft_app, whiskerRight_app, associator_inv_app', braiding_hom_app,
      tensorObj_obj', id_tensorHom, tensorHom_id] using
      BraidedCategory.hexagon_reverse (M.obj x) (N.obj x) (P.obj x)
  symmetry M N := hom_ext fun x ↦ by
    simpa only [comp_app, braiding_hom_app, id_app, tensorObj_obj'] using
      SymmetricCategory.symmetry (M.obj x) (N.obj x)

@[simp]
lemma braiding_hom_app' (M N : Module F) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (β_ M N).hom.app x = (β_ (M.obj x) (N.obj x)).hom :=
  rfl

@[simp]
lemma braiding_inv_app' (M N : Module F) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (β_ M N).inv.app x = (β_ (M.obj x) (N.obj x)).inv :=
  rfl

end Module

end TauCeti.FunctorOfPoints

end

public section

noncomputable section

open CategoryTheory Opposite MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

namespace Module

variable {F G H : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

section Evaluation

variable {A : CommAlgCat.{u} R} (x : F.obj (op (op A)))

/-- Evaluation preserves the symmetric monoidal structure pointwise. -/
instance evalAtBraided : (evalAt x).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left := by intros; simp
    μIso_hom_natural_right := by intros; simp
    associativity := by intros; simp
    left_unitality := by intros; simp
    right_unitality := by intros; simp }
  braided M N := (Category.id_comp _).trans (Category.comp_id _).symm

@[simp]
lemma evalAt_ε : ε (evalAt x) = 𝟙 (𝟙_ (ModuleCat.{u} A)) := (rfl)

@[simp]
lemma evalAt_η : η (evalAt x) = 𝟙 (𝟙_ (ModuleCat.{u} A)) := (rfl)

@[simp]
lemma evalAt_μ (M N : Module F) : μ (evalAt x) M N = 𝟙 (M.obj x ⊗ N.obj x) := (rfl)

@[simp]
lemma evalAt_δ (M N : Module F) : δ (evalAt x) M N = 𝟙 (M.obj x ⊗ N.obj x) := (rfl)

end Evaluation

section Pullback

variable (α : F ⟶ G)

-- The identity comparisons below have different source and target expressions.
-- Rewriting by `erw` identifies them by unfolding evaluation of a pullback.

/-- Pullback preserves the structure sheaf and tensor products by pointwise identities. -/
instance pullbackMonoidal : (pullback α).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := isoMk (fun _ ↦ Iso.refl _) fun φ x ↦ by
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
    μIso M N := isoMk (fun _ ↦ Iso.refl _) fun φ x ↦ by
      erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.refl_hom, Category.comp_id]
      simp [pullback, pullbackObj, ← tensorHom_comp_tensorHom]
    μIso_hom_natural_left := fun f N ↦ hom_ext fun x ↦ by simp [pullback, pullbackObj]
    μIso_hom_natural_right := fun M g ↦ hom_ext fun x ↦ by simp [pullback, pullbackObj]
    associativity := fun M N P ↦ hom_ext fun x ↦ by simp [pullback, pullbackObj]
    left_unitality := fun M ↦ hom_ext fun x ↦ by
      simp only [comp_app, whiskerRight_app, pullback_map_app,
        leftUnitor_hom_app']
      erw [id_tensorHom_id, Category.id_comp, Category.id_comp]
      -- Both left unitors act on (pullbackObj α M).obj x, which reduces to M.obj (α.app _ x).
      rfl
    right_unitality := fun M ↦ hom_ext fun x ↦ by
      simp only [comp_app, whiskerLeft_app, pullback_map_app,
        rightUnitor_hom_app']
      erw [id_tensorHom_id, Category.id_comp, Category.id_comp]
      -- Both right unitors act on (pullbackObj α M).obj x, which reduces to M.obj (α.app _ x).
      rfl }

variable {A : CommAlgCat.{u} R} (x : F.obj (op (op A)))

@[simp]
lemma pullback_ε_app :
    (ε (pullback α)).app x = 𝟙 (𝟙_ (ModuleCat.{u} A)) := (rfl)

@[simp]
lemma pullback_η_app :
    (η (pullback α)).app x = 𝟙 (𝟙_ (ModuleCat.{u} A)) := (rfl)

@[simp]
lemma pullback_μ_app (M N : Module G) :
    (μ (pullback α) M N).app x = 𝟙 (M.obj (α.app _ x) ⊗ N.obj (α.app _ x)) := (rfl)

@[simp]
lemma pullback_δ_app (M N : Module G) :
    (δ (pullback α) M N).app x = 𝟙 (M.obj (α.app _ x) ⊗ N.obj (α.app _ x)) := (rfl)

/-- Pullback preserves the pointwise braiding. -/
instance pullbackBraided : (pullback α).Braided where
  braided _ _ := hom_ext fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm

/-- The comparison of pullback along the identity with the identity functor is monoidal. -/
instance (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :
    NatTrans.IsMonoidal (pullbackId F).hom where
  unit := hom_ext fun _ ↦ Category.id_comp _
  tensor _ _ := hom_ext fun _ ↦
    (Category.id_comp _).trans ((id_tensorHom_id _ _).symm.trans (Category.comp_id _).symm)

/-- The comparison of pullback along a composite with iterated pullback is monoidal. -/
instance (β : G ⟶ H) : NatTrans.IsMonoidal (pullbackComp α β).hom where
  unit := hom_ext fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm
  tensor _ _ := hom_ext fun _ ↦ by
    simp only [comp_app, comp_μ, pullbackComp_hom_app_app, pullback_μ_app,
      tensorHom_app', pullback_map_app]
    erw [id_tensorHom_id, Category.id_comp]

end Pullback

end Module

end TauCeti.FunctorOfPoints
