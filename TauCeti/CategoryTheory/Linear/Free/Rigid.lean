/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Free.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Linear

/-!
# Duals and pivotal structures on the free linear category

The linearization of a rigid category has the same chosen duals, with cups and caps
given by the embedded cups and caps. A pivotal structure likewise extends to the
linearization. This allows linear combinations of diagrams to be evaluated in a pivotal
category before imposing linear relations.

As in `TauCeti.CategoryTheory.Quotient.Rigid`, the comparison isomorphisms of the
canonical functor are identities. We follow `Functor.mapHasLeftDual` and
`Functor.mapHasRightDual`, keeping the dual objects computationally visible.
The pairings include the identity comparisons of the embedding, so we record their
evaluations and coevaluations explicitly. As in `TauCeti.CategoryTheory.Quotient.Pivotal`,
a pivotal interpretation retains its dual comparisons and is again pivotal after extension.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

universe v u

namespace CategoryTheory.Free

variable {R : Type*} [CommRing R] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Chosen duals -/

/-- The embedding carries a chosen left dual to a left dual. -/
instance instHasLeftDual (X : C) [HasLeftDual X] : HasLeftDual ((embedding R C).obj X) where
  leftDual := (embedding R C).obj (ᘁX)
  exact := (embedding R C).mapExactPairing (ᘁX) X

/-- The embedding carries a chosen right dual to a right dual. -/
instance instHasRightDual (X : C) [HasRightDual X] : HasRightDual ((embedding R C).obj X) where
  rightDual := (embedding R C).obj (Xᘁ)
  exact := (embedding R C).mapExactPairing X Xᘁ

/-- Left duals in the linearization are the original left duals. -/
instance instLeftRigidCategory [LeftRigidCategory C] : LeftRigidCategory (Free R C) where
  leftDual := fun (X : C) => instHasLeftDual (R := R) X

/-- Right duals in the linearization are the original right duals. -/
instance instRightRigidCategory [RightRigidCategory C] : RightRigidCategory (Free R C) where
  rightDual := fun (X : C) => instHasRightDual (R := R) X

/-- Linearization preserves rigidity. -/
instance instRigidCategory [RigidCategory C] : RigidCategory (Free R C) where

variable (R)

/-- The embedding preserves left duals on the nose. -/
theorem leftDual_embedding_obj (X : C) [HasLeftDual X] :
    (ᘁ((embedding R C).obj X) : Free R C) = (embedding R C).obj (ᘁX) := (rfl)

/-- The embedding preserves right duals on the nose. -/
theorem rightDual_embedding_obj (X : C) [HasRightDual X] :
    ((embedding R C).obj X)ᘁ = (embedding R C).obj Xᘁ := (rfl)

/-- The evaluation of an embedded pairing is the embedded evaluation. -/
theorem embedding_mapExactPairing_evaluation (X Y : C) [ExactPairing X Y] :
    letI := (embedding R C).mapExactPairing X Y
    ε_ ((embedding R C).obj X) ((embedding R C).obj Y) = (embedding R C).map (ε_ X Y) := by
  refine (Functor.mapExactPairing_evaluation (F := embedding R C) X Y).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id ((embedding R C).map (ε_ X Y)))

/-- The coevaluation of an embedded pairing is the embedded coevaluation. -/
theorem embedding_mapExactPairing_coevaluation (X Y : C) [ExactPairing X Y] :
    letI := (embedding R C).mapExactPairing X Y
    η_ ((embedding R C).obj X) ((embedding R C).obj Y) = (embedding R C).map (η_ X Y) := by
  refine (Functor.mapExactPairing_coevaluation (F := embedding R C) X Y).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id ((embedding R C).map (η_ X Y)))

-- The two general pairing equations do not match the chosen duals under rewriting.
-- Give the four matching forms for diagrams written using the dual notation.

/-- The evaluation for the left dual of an embedded object. -/
@[simp]
theorem evaluation_leftDual_embedding_obj (X : C) [HasLeftDual X] :
    ε_ (ᘁ((embedding R C).obj X)) ((embedding R C).obj X) =
      (embedding R C).map (ε_ (ᘁX) X) :=
  embedding_mapExactPairing_evaluation R (ᘁX) X

/-- The coevaluation for the left dual of an embedded object. -/
@[simp]
theorem coevaluation_leftDual_embedding_obj (X : C) [HasLeftDual X] :
    η_ (ᘁ((embedding R C).obj X)) ((embedding R C).obj X) =
      (embedding R C).map (η_ (ᘁX) X) :=
  embedding_mapExactPairing_coevaluation R (ᘁX) X

/-- The evaluation for the right dual of an embedded object. -/
@[simp]
theorem evaluation_rightDual_embedding_obj (X : C) [HasRightDual X] :
    ε_ ((embedding R C).obj X) ((embedding R C).obj X)ᘁ =
      (embedding R C).map (ε_ X Xᘁ) :=
  embedding_mapExactPairing_evaluation R X Xᘁ

/-- The coevaluation for the right dual of an embedded object. -/
@[simp]
theorem coevaluation_rightDual_embedding_obj (X : C) [HasRightDual X] :
    η_ ((embedding R C).obj X) ((embedding R C).obj X)ᘁ =
      (embedding R C).map (η_ X Xᘁ) :=
  embedding_mapExactPairing_coevaluation R X Xᘁ

/-- The left dual comparison of the embedding is the identity. -/
@[simp]
theorem embedding_mapLeftDualIso (X : C) [HasLeftDual X] :
    (embedding R C).mapLeftDualIso X = Iso.refl _ := by
  apply Iso.ext
  apply ExactPairing.leftDualHom_ext (Y := (embedding R C).obj X)
  rw [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
  exact Functor.whiskerLeft_mapLeftDualIso_hom_evaluation (F := embedding R C) X |>.trans
    (Functor.mapExactPairing_evaluation (F := embedding R C) (ᘁX) X).symm

/-- The right dual comparison of the embedding is the identity. -/
@[simp]
theorem embedding_mapRightDualIso (X : C) [HasRightDual X] :
    (embedding R C).mapRightDualIso X = Iso.refl _ := by
  apply Iso.ext
  apply ExactPairing.rightHom_ext (X := (embedding R C).obj X)
  rw [Iso.refl_hom, id_whiskerRight, Category.id_comp]
  exact Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := embedding R C) X |>.trans
    (Functor.mapExactPairing_evaluation (F := embedding R C) X Xᘁ).symm

/-- Taking the left mate commutes with embedding a morphism. -/
@[simp↓]
theorem leftAdjointMate_embedding_map {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    (ᘁ((embedding R C).map f)) = (embedding R C).map (ᘁf) := by
  apply ExactPairing.leftDualHom_ext (Y := (embedding R C).obj X)
  rw [leftAdjointMate_comp_evaluation]
  have h := congrArg (embedding R C).map (leftAdjointMate_comp_evaluation f)
  rw [Functor.map_comp, Functor.map_comp] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact congrArg₂ (· ≫ ·) (embedding_map_whiskerRight f (ᘁY)).symm
      (embedding_mapExactPairing_evaluation R (ᘁY) Y)
  · exact congrArg₂ (· ≫ ·) (embedding_map_whiskerLeft X (ᘁf))
      (embedding_mapExactPairing_evaluation R (ᘁX) X).symm

/-- Taking the right mate commutes with embedding a morphism. -/
@[simp↓]
theorem rightAdjointMate_embedding_map {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) :
    ((embedding R C).map f)ᘁ = (embedding R C).map (fᘁ) := by
  have h := Functor.mapRightDualIso_hom_naturality (F := embedding R C) f
  rw [embedding_mapRightDualIso, embedding_mapRightDualIso, Iso.refl_hom, Iso.refl_hom] at h
  exact (Category.id_comp _).symm.trans (h.symm.trans (Category.comp_id _))

section RightRigid

variable [RightRigidCategory C]

/-- The bidual comparison of the embedding is the identity. -/
@[simp]
theorem embedding_mapDoubleRightDualIso (X : C) :
    (embedding R C).mapDoubleRightDualIso X = Iso.refl _ := by
  apply Iso.ext
  rw [Functor.mapDoubleRightDualIso_hom]
  erw [embedding_mapRightDualIso R Xᘁ, embedding_mapRightDualIso R X]
  exact (Category.id_comp _).trans (rightAdjointMate_id (X := (embedding R C).obj Xᘁ))

/-- Linearization preserves the unit comparison of the double right dual. -/
theorem embedding_map_doubleRightDualFunctor_ε :
    (embedding R C).map (ε (doubleRightDualFunctor C)) =
      ε (doubleRightDualFunctor (Free R C)) := by
  have h := Functor.mapDoubleRightDualIso_unit (embedding R C)
  -- The embedding comparisons are identities across the type synonym. Normalize
  -- their endpoints before eliminating these identities.
  rw [embedding_mapDoubleRightDualIso] at h
  change 𝟙 _ ≫ (embedding R C).map (ε (doubleRightDualFunctor C)) ≫ 𝟙 _ =
    ε (doubleRightDualFunctor (Free R C)) ≫
      (doubleRightDualFunctor (Free R C)).map (𝟙 (𝟙_ (Free R C))) at h
  simpa only [Category.id_comp, Functor.map_id, Category.comp_id] using h

/-- Linearization preserves the tensor comparison of the double right dual. -/
theorem embedding_map_doubleRightDualFunctor_μ (X Y : C) :
    (embedding R C).map (μ (doubleRightDualFunctor C) X Y) =
      μ (doubleRightDualFunctor (Free R C))
        ((embedding R C).obj X) ((embedding R C).obj Y) := by
  have h := Functor.mapDoubleRightDualIso_tensor (embedding R C) X Y
  rw [embedding_mapDoubleRightDualIso, embedding_mapDoubleRightDualIso,
    embedding_mapDoubleRightDualIso] at h
  -- As for the unit, express the identity comparisons at matching endpoints.
  let D := doubleRightDualFunctor (Free R C)
  let E := embedding R C
  change 𝟙 _ ≫ E.map (μ (doubleRightDualFunctor C) X Y) ≫ 𝟙 _ =
    (𝟙 (D.obj (E.obj X)) ⊗ₘ 𝟙 (D.obj (E.obj Y))) ≫
      μ D (E.obj X) (E.obj Y) ≫ D.map (𝟙 (E.obj X ⊗ E.obj Y)) at h
  simpa only [id_tensorHom_id, Category.id_comp, Functor.map_id, Category.comp_id] using h

end RightRigid

/-! ### Pivotal structures -/

section Pivotal

variable [RigidCategory C] [PivotalCategory C]

/-- The linearized pivotal structure has the images of the original pivotal components. -/
instance instPivotalCategory : PivotalCategory (Free R C) where
  pivotalIso := NatIso.ofComponents
    (fun (X : C) => (embedding R C).mapIso (pivotalIsoApp X))
    (by
      intro X Y f
      refine naturality_of_embedding R (F := 𝟭 (Free R C)) (G := doubleRightDualFunctor (Free R C))
        (fun Z => (embedding R C).map (pivotalIsoApp Z).hom) ?_ f
      intro A B g
      have h := congrArg (embedding R C).map (pivotalIsoApp_hom_naturality g)
      rw [Functor.map_comp, Functor.map_comp] at h
      have hd := congrArg rightAdjointMate (rightAdjointMate_embedding_map R g)
      exact h.trans (congrArg (_ ≫ ·) (hd.trans (rightAdjointMate_embedding_map R (gᘁ))).symm))
  pivotalIso_isMonoidal := {
    unit := by
      rw [id_ε, Category.id_comp]
      exact (congrArg (embedding R C).map pivotalIsoApp_unit_hom).trans
        (embedding_map_doubleRightDualFunctor_ε R)
    tensor := by
      intro X Y
      rw [id_μ, Category.id_comp]
      have h := congrArg (embedding R C).map (pivotalIsoApp_tensor_hom (C := C) X Y)
      refine h.trans (((embedding R C).map_comp _ _).trans ?_)
      exact congrArg₂ (· ≫ ·) (embedding_map_tensorHom (R := R) (C := C)
        (pivotalIsoApp (C := C) X).hom (pivotalIsoApp (C := C) Y).hom)
        (embedding_map_doubleRightDualFunctor_μ R (C := C) X Y) }

/-- The pivotal isomorphism on an embedded object is the embedded pivotal isomorphism. -/
@[simp]
theorem pivotalIsoApp_embedding_obj (X : C) :
    pivotalIsoApp ((embedding R C).obj X) = (embedding R C).mapIso (pivotalIsoApp X) := by
  apply Iso.ext
  rw [← pivotalIso_hom_app]
  rfl

/-- The embedding is a pivotal functor. -/
instance isPivotal_embedding : (embedding R C).IsPivotal :=
  Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mpr fun X => by
    rw [embedding_mapDoubleRightDualIso, Iso.refl_hom, pivotalIsoApp_embedding_obj]
    exact Category.comp_id _

end Pivotal

/-! ### Linear extensions of monoidal functors -/

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear R D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear R D] (F : C ⥤ D) [F.Monoidal]

private theorem lift_μ_comp_map_evaluation_comp_η (X Y : C) [ExactPairing X Y] :
    letI := (embedding R C).mapExactPairing X Y
    μ (lift R F) ((embedding R C).obj Y) ((embedding R C).obj X) ≫
      (lift R F).map (ε_ ((embedding R C).obj X) ((embedding R C).obj Y)) ≫
      Functor.OplaxMonoidal.η (lift R F) =
        μ F Y X ≫ F.map (ε_ X Y) ≫ Functor.OplaxMonoidal.η F := by
  have h := congrArg (lift R F).map (embedding_mapExactPairing_evaluation R X Y)
  have he := h.trans ((lift_map_single R F (ε_ X Y) 1).trans (one_smul R _))
  exact congrArg₂ (· ≫ ·) (lift_μ (R := R) F Y X)
    (congrArg₂ (· ≫ ·) he (lift_η (R := R) F))

/-- The left dual comparison of the linear extension is the original comparison. -/
@[simp]
theorem lift_mapLeftDualIso (X : C) [HasLeftDual X]
    [h : HasLeftDual ((lift R F).obj ((embedding R C).obj X))] :
    (lift R F).mapLeftDualIso ((embedding R C).obj X) = F.mapLeftDualIso X (_hFY := h) := by
  let : HasLeftDual (F.obj X) := h
  apply Iso.ext
  apply ExactPairing.leftDualHom_ext (Y := (lift R F).obj ((embedding R C).obj X))
  refine (Functor.whiskerLeft_mapLeftDualIso_hom_evaluation (F := lift R F)
    ((embedding R C).obj X)).trans ?_
  refine Eq.trans ?_ (Functor.whiskerLeft_mapLeftDualIso_hom_evaluation (F := F) X).symm
  exact lift_μ_comp_map_evaluation_comp_η R F (ᘁX) X

/-- The right dual comparison of the linear extension is the original comparison. -/
@[simp]
theorem lift_mapRightDualIso (X : C) [HasRightDual X]
    [h : HasRightDual ((lift R F).obj ((embedding R C).obj X))] :
    (lift R F).mapRightDualIso ((embedding R C).obj X) = F.mapRightDualIso X (_hFX := h) := by
  let : HasRightDual (F.obj X) := h
  apply Iso.ext
  apply ExactPairing.rightHom_ext (X := (lift R F).obj ((embedding R C).obj X))
  refine (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := lift R F)
    ((embedding R C).obj X)).trans ?_
  refine Eq.trans ?_ (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) X).symm
  exact lift_μ_comp_map_evaluation_comp_η R F X Xᘁ

/-- A pivotal functor into a linear monoidal category extends to a pivotal functor. -/
instance isPivotal_lift [RigidCategory C] [PivotalCategory C] [RigidCategory D]
    [PivotalCategory D] [F.IsPivotal] : (lift R F).IsPivotal where
  map_pivotalIsoApp_hom := fun (X : C) => by
    have h := Functor.IsPivotal.map_pivotalIsoApp_hom (F := F) X
    refine (congrArg (lift R F).map (congrArg Iso.hom (pivotalIsoApp_embedding_obj R X))).trans ?_
    refine ((lift_map_single R F (pivotalIsoApp X).hom 1).trans (one_smul R _)).trans ?_
    erw [lift_mapRightDualIso R F X, lift_mapRightDualIso R F Xᘁ]
    exact h

end CategoryTheory.Free
