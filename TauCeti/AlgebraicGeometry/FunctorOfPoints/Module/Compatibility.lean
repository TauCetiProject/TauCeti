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
`moduleCorepresentableEquiv` are monoidal. The comparison `moduleCorepresentablePullbackIso`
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
