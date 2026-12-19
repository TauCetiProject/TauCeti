/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Affine
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Monoidal
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal compatibility of the affine module equivalence

Evaluation at a point and pullback of modules preserve the unit, tensor product and symmetry
pointwise. In particular, evaluation at the universal point gives a symmetric monoidal
equivalence between modules over the affine functor represented by `B` and `B`-modules.
This allows the equivalence to act on commutative algebra objects.

We use Mathlib's `Equivalence.inverseMonoidal` for the inverse, so the unit and counit of
`moduleCorepresentableEquiv` are monoidal. The comparison `moduleCorepresentablePullbackIso`
with extension of scalars is monoidal as well.
-/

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
      rfl
    right_unitality := fun M ↦ hom_ext fun x ↦ by
      simp only [comp_app, whiskerLeft_app, pullback_map_app,
        rightUnitor_hom_app']
      erw [id_tensorHom_id, Category.id_comp, Category.id_comp]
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

instance pullbackBraided : (pullback α).Braided where
  braided _ _ := hom_ext fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm

instance (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :
    NatTrans.IsMonoidal (pullbackId F).hom where
  unit := hom_ext fun _ ↦ Category.id_comp _
  tensor _ _ := hom_ext fun _ ↦
    (Category.id_comp _).trans ((id_tensorHom_id _ _).symm.trans (Category.comp_id _).symm)

instance (β : G ⟶ H) : NatTrans.IsMonoidal (pullbackComp α β).hom where
  unit := hom_ext fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm
  tensor _ _ := hom_ext fun _ ↦ by
    simp only [comp_app, comp_μ, pullbackComp_hom_app_app, pullback_μ_app,
      tensorHom_app', pullback_map_app]
    erw [id_tensorHom_id, Category.id_comp]

end Pullback

end Module

open TauCeti.FunctorOfPoints.Module

variable (B : CommAlgCat.{u} R)

namespace Module

instance : (evalUniversal B).Braided :=
  evalAtBraided (F := yoneda.obj (op B)) (𝟙 (op B))

end Module

instance : (moduleCorepresentableEquiv B).functor.Braided :=
  inferInstanceAs (evalUniversal B).Braided

-- Simplify before the functor projection rewrites to evalUniversal. The monoidal
-- instance argument still refers to the projection after that rewrite.
@[simp↓]
lemma moduleCorepresentableEquiv_functor_ε :
    ε (moduleCorepresentableEquiv B).functor = 𝟙 (𝟙_ (ModuleCat.{u} B)) := (rfl)

@[simp↓]
lemma moduleCorepresentableEquiv_functor_η :
    η (moduleCorepresentableEquiv B).functor = 𝟙 (𝟙_ (ModuleCat.{u} B)) := (rfl)

@[simp↓]
lemma moduleCorepresentableEquiv_functor_μ (M N : Module (yoneda.obj (op B))) :
    μ (moduleCorepresentableEquiv B).functor M N = 𝟙 (M.obj (𝟙 (op B)) ⊗ N.obj (𝟙 (op B))) := (rfl)

@[simp↓]
lemma moduleCorepresentableEquiv_functor_δ (M N : Module (yoneda.obj (op B))) :
    δ (moduleCorepresentableEquiv B).functor M N = 𝟙 (M.obj (𝟙 (op B)) ⊗ N.obj (𝟙 (op B))) := (rfl)

instance : (moduleCorepresentableEquiv B).inverse.Monoidal :=
  (moduleCorepresentableEquiv B).inverseMonoidal

/-- The affine module equivalence is monoidal with its original unit and counit. -/
instance : (moduleCorepresentableEquiv B).IsMonoidal := by
  let := (moduleCorepresentableEquiv B).inverseMonoidal
  infer_instance

instance : (moduleCorepresentableEquiv B).inverse.Braided where
  toMonoidal := inferInstance
  braided := (moduleCorepresentableEquiv B).toAdjunction.rightAdjointLaxBraided.braided

variable {B} {B' : CommAlgCat.{u} R} (g : B ⟶ B')

/-- The comparison from extension of scalars to pullback preserves units and products. -/
instance : NatTrans.IsMonoidal (moduleCorepresentablePullbackIso g).inv where
  unit := by
    rw [moduleCorepresentablePullbackIso_inv_app, universalBaseChange_eq]
    -- The composite units involve evaluation of the pullback at the universal point.
    -- Unfold this evaluation to see the identity and the structure sheaf map η.
    change (ε (ModuleCat.extendScalars (g.hom : B →+* B')) ≫
      (ModuleCat.extendScalars (g.hom : B →+* B')).map (𝟙 _)) ≫
        η (ModuleCat.extendScalars (g.hom : B →+* B')) = 𝟙 _ ≫ 𝟙 _
    simp
  tensor M N := by
    simp only [moduleCorepresentablePullbackIso_inv_app, universalBaseChange_eq]
    let L := ModuleCat.extendScalars.{u, u, u} (g.hom : B →+* B')
    -- Unfold evaluation of the pullback to identify the two presentations of the point g.
    change (μ L _ _ ≫ L.map (𝟙 _)) ≫ ((M ⊗ N).baseChange g (𝟙 (op B))).hom =
      ((M.baseChange g (𝟙 (op B))).hom ⊗ₘ (N.baseChange g (𝟙 (op B))).hom) ≫ (𝟙 _ ≫ 𝟙 _)
    simp [L]

/-- Pullback along an affine map corresponds monoidally to extension of scalars. -/
instance : NatTrans.IsMonoidal (moduleCorepresentablePullbackIso g).hom := by
  let e := moduleCorepresentablePullbackIso g
  have : NatTrans.IsMonoidal e.symm.hom := inferInstanceAs (NatTrans.IsMonoidal e.inv)
  exact inferInstanceAs (NatTrans.IsMonoidal e.symm.inv)

end TauCeti.FunctorOfPoints
