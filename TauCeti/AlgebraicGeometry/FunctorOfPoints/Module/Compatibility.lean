/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Affine
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Monoidal

/-!
# Monoidal compatibility of the affine module equivalence

Evaluation at a point and pullback of modules preserve the unit, tensor product and symmetry
pointwise. In particular, evaluation at the universal point gives a symmetric monoidal
equivalence between modules over the affine functor represented by `B` and `B`-modules.
Both directions are braided, so the equivalence acts on commutative algebra objects.

We use Mathlib's `Equivalence.inverseMonoidal` for the inverse, so the unit and counit of
`moduleCorepresentableEquiv` are monoidal. At each point the inverse has the unit and tensor
maps of extension of scalars along that point. The comparison `moduleCorepresentablePullbackIso`
with extension of scalars is monoidal as well.
-/

public section

noncomputable section

open CategoryTheory Opposite MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

open TauCeti.FunctorOfPoints.Module

variable (B : CommAlgCat.{u} R)

namespace Module

/-- Evaluation at the universal point preserves the braiding. -/
instance : (evalUniversal B).Braided :=
  evalAtBraided (F := yoneda.obj (op B)) (𝟙 (op B))

@[simp]
lemma evalUniversal_ε : ε (evalUniversal B) = 𝟙 (𝟙_ (ModuleCat.{u} B)) := (rfl)

@[simp]
lemma evalUniversal_η : η (evalUniversal B) = 𝟙 (𝟙_ (ModuleCat.{u} B)) := (rfl)

@[simp]
lemma evalUniversal_μ (M N : Module (yoneda.obj (op B))) :
    μ (evalUniversal B) M N = 𝟙 (M.obj (𝟙 (op B)) ⊗ N.obj (𝟙 (op B))) := (rfl)

@[simp]
lemma evalUniversal_δ (M N : Module (yoneda.obj (op B))) :
    δ (evalUniversal B) M N = 𝟙 (M.obj (𝟙 (op B)) ⊗ N.obj (𝟙 (op B))) := (rfl)

end Module

/-- The forward functor of the affine module equivalence is braided. -/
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

/-- The inverse of the affine module equivalence carries the induced monoidal structure. -/
instance : (moduleCorepresentableEquiv B).inverse.Monoidal :=
  (moduleCorepresentableEquiv B).inverseMonoidal

/-- The affine module equivalence is monoidal with its original unit and counit. -/
instance : (moduleCorepresentableEquiv B).IsMonoidal := by
  let := (moduleCorepresentableEquiv B).inverseMonoidal
  infer_instance

/-- The inverse of the affine module equivalence preserves the braiding under the adjunction. -/
instance : (moduleCorepresentableEquiv B).inverse.Braided where
  toMonoidal := inferInstance
  braided := (moduleCorepresentableEquiv B).toAdjunction.rightAdjointLaxBraided.braided

variable {B} {A : CommAlgCat.{u} R} (x : (yoneda.obj (op B)).obj (op (op A)))

-- As for the forward functor, simplify before rewriting the inverse projection.
-- The rewrites below use `erw` to identify evaluation of the inverse at x with
-- extension of scalars, and evaluation of the tensor and unit with pointwise operations.

@[simp↓]
lemma moduleCorepresentableEquiv_inverse_ε_app :
    (ε (moduleCorepresentableEquiv B).inverse).app x =
      ε (ModuleCat.extendScalars.{u, u, u} (x.unop.hom : B →+* A)) := by
  erw [← Equivalence.unitIso_hom_app_comp_inverse_map_η_functor,
    moduleCorepresentableEquiv_functor_η, CategoryTheory.Functor.map_id, Category.comp_id,
    moduleCorepresentableEquiv_unitIso_hom_app_app]
  rw [universalBaseChange_eq]
  -- The tensor unit is the structure sheaf, whose base change is the inverse of εIso.
  rfl

@[simp↓]
lemma moduleCorepresentableEquiv_inverse_η_app :
    (η (moduleCorepresentableEquiv B).inverse).app x =
      η (ModuleCat.extendScalars.{u, u, u} (x.unop.hom : B →+* A)) := by
  rw [← Functor.Monoidal.inv_ε, ← Functor.Monoidal.inv_ε]
  refine ((evalAt x).map_inv (ε (moduleCorepresentableEquiv B).inverse)).trans ?_
  congr 1
  exact moduleCorepresentableEquiv_inverse_ε_app x

@[simp↓]
lemma moduleCorepresentableEquiv_inverse_μ_app (M N : ModuleCat.{u} B) :
    (μ (moduleCorepresentableEquiv B).inverse M N).app x =
      μ (ModuleCat.extendScalars (x.unop.hom : B →+* A)) M N := by
  let e := moduleCorepresentableEquiv B
  let L := ModuleCat.extendScalars.{u, u, u} (x.unop.hom : B →+* A)
  -- The adjunction formula evaluates the inverse on maps by extension of scalars.
  -- Its forward tensor comparison is the identity.
  change (universalBaseChange (e.inverse.obj M ⊗ e.inverse.obj N) x).inv ≫
    L.map (𝟙 _ ≫ (e.counit.app M ⊗ₘ e.counit.app N)) = μ L M N
  erw [Category.id_comp, Iso.inv_comp_eq, universalBaseChange_eq, tensorObj_baseChange_hom']
  -- At x the inverse of the unit on an inverse image is the extended counit.
  have h (P : ModuleCat.{u} B) :
      ((e.inverse.obj P).baseChange x.unop (𝟙 (op B))).hom = L.map (e.counit.app P) := by
    rw [← universalBaseChange_eq, ← moduleCorepresentableEquiv_unitIso_inv_app_app]
    exact congrArg (fun f ↦ f.app x) (e.unitInv_app_inverse P)
  erw [h, h, Category.assoc, μ_natural, Functor.Monoidal.δ_μ_assoc]
  -- Both sides map the tensor of the counits under L: evaluating the inverse at x
  -- unfolds to extension of scalars along x.unop.hom.
  rfl

@[simp↓]
lemma moduleCorepresentableEquiv_inverse_δ_app (M N : ModuleCat.{u} B) :
    (δ (moduleCorepresentableEquiv B).inverse M N).app x =
      δ (ModuleCat.extendScalars (x.unop.hom : B →+* A)) M N := by
  rw [← Functor.Monoidal.inv_μ, ← Functor.Monoidal.inv_μ]
  refine ((evalAt x).map_inv (μ (moduleCorepresentableEquiv B).inverse M N)).trans ?_
  congr 1
  exact moduleCorepresentableEquiv_inverse_μ_app x M N

variable {B' : CommAlgCat.{u} R} (g : B ⟶ B')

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
