/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Free.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Linear

/-!
# Pivotal structures on the free linear category

A pivotal structure extends to the linearization by embedding its components.
Naturality extends from embedded morphisms by linearity of the double right dual.
As in `TauCeti.CategoryTheory.Quotient.Pivotal`, the embedding is pivotal and
a pivotal interpretation remains pivotal after linear extension.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

universe v u

namespace CategoryTheory.Free

variable {R : Type*} [CommRing R] {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable (R) [RigidCategory C] [PivotalCategory C]

/-- The linearized pivotal structure has the images of the original pivotal components. -/
instance instPivotalCategory : PivotalCategory (Free R C) where
  pivotalIso := NatIso.ofComponents
    (fun (X : C) => (embedding R C).mapIso (pivotalIsoApp X))
    (by
      intro X Y f
      -- On the linearization the double dual acts by taking the additive right mate twice.
      have : (doubleRightDualFunctor (Free R C)).Additive := by
        constructor
        intro A B g h
        rw [doubleRightDualFunctor_map, rightAdjointMate_add, rightAdjointMate_add]
        exact congrArg₂ (· + ·) (doubleRightDualFunctor_map g).symm
          (doubleRightDualFunctor_map h).symm
      refine naturality_of_embedding R (F := 𝟭 (Free R C)) (G := doubleRightDualFunctor (Free R C))
        (fun Z => (embedding R C).map (pivotalIsoApp Z).hom) ?_ f
      intro A B g
      have h := congrArg (embedding R C).map (pivotalIsoApp_hom_naturality g)
      rw [Functor.map_comp, Functor.map_comp] at h
      -- In h the double mate has endpoints Aᘁᘁ and Bᘁᘁ, so rw cannot match the functor
      -- map with its functorial endpoints. Unfolding instRightRigidCategory and
      -- instHasRightDual identifies the bidual of each image with the image of its bidual.
      exact h.trans (congrArg (_ ≫ ·) (embedding_map_doubleRightDualFunctor_map R g)))
  pivotalIso_isMonoidal := {
    unit := by
      rw [id_ε, Category.id_comp]
      -- The unit of Free R C is the embedded unit by definition, and the same dual
      -- instances identify its bidual with the embedded bidual of the unit of C.
      exact (congrArg (embedding R C).map pivotalIsoApp_unit_hom).trans
        (embedding_map_doubleRightDualFunctor_ε R)
    tensor := by
      intro X Y
      rw [id_μ, Category.id_comp]
      have h := congrArg (embedding R C).map (pivotalIsoApp_tensor_hom (C := C) X Y)
      refine h.trans (((embedding R C).map_comp _ _).trans ?_)
      -- The tensor factors here have the same embedded double duals as in naturality.
      exact congrArg₂ (· ≫ ·) (embedding_map_tensorHom (R := R) (C := C)
        (pivotalIsoApp (C := C) X).hom (pivotalIsoApp (C := C) Y).hom)
        (embedding_map_doubleRightDualFunctor_μ R (C := C) X Y) }

/-- The pivotal isomorphism on an embedded object is the embedded pivotal isomorphism. -/
@[simp]
theorem pivotalIsoApp_embedding_obj (X : C) :
    pivotalIsoApp ((embedding R C).obj X) = (embedding R C).mapIso (pivotalIsoApp X) := by
  apply Iso.ext
  rw [← pivotalIso_hom_app]
  -- NatIso.ofComponents computes to the chosen image isomorphism at X.
  rfl

/-- The embedding is a pivotal functor. -/
instance isPivotal_embedding : (embedding R C).IsPivotal :=
  Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mpr fun X => by
    rw [embedding_mapDoubleRightDualIso, Iso.refl_hom, pivotalIsoApp_embedding_obj]
    -- The bidual of the image is definitionally the image of the bidual, so
    -- Category.comp_id applies directly at this common endpoint.
    exact Category.comp_id _

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear R D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear R D] (F : C ⥤ D) [F.Monoidal]

/-- A pivotal functor into a linear monoidal category extends to a pivotal functor. -/
instance isPivotal_lift [RigidCategory D] [PivotalCategory D] [F.IsPivotal] :
    (lift R F).IsPivotal :=
  Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mpr fun (X : C) => by
    have h := F.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mp
      inferInstance X
    -- Write X as an embedded object so both comparison lemmas match.
    change (lift R F).map (pivotalIsoApp ((embedding R C).obj X)).hom ≫
      ((lift R F).mapDoubleRightDualIso ((embedding R C).obj X)).hom = _
    rw [pivotalIsoApp_embedding_obj, lift_mapDoubleRightDualIso, Functor.mapIso_hom]
    -- The target of the component is the bidual of the image. It reduces to
    -- the image of the bidual, and the lift sends embedded objects to F.obj.
    erw [lift_map_embedding_map R F (pivotalIsoApp X).hom]
    exact h

end CategoryTheory.Free
