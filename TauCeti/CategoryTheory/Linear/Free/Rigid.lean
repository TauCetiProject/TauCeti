/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Free.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# Duals on the free linear category

The linearization of a rigid category has the same chosen duals, with cups and caps
given by the embedded cups and caps. Taking mates preserves the coefficients of
linear combinations.

As in `TauCeti.CategoryTheory.Quotient.Rigid`, the comparison isomorphisms of the
canonical functor are identities. We follow `Functor.mapHasLeftDual` and
`Functor.mapHasRightDual`, keeping the dual objects computationally visible.
The pairings include the identity comparisons of the embedding, so we record their
evaluations and coevaluations explicitly.
Linear extension preserves the dual and bidual comparisons of a monoidal functor.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

universe v u

namespace CategoryTheory.Free

variable {R : Type*} [CommRing R] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Chosen duals -/

-- The bodies of Functor.mapHasLeftDual and Functor.mapHasRightDual are hidden across
-- modules. Specify their fields here so the chosen objects reduce in the comparison types.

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
  rw [embedding_μ, embedding_η]
  -- The identity laws need the embedded tensor and unit to unfold to the tensor
  -- and unit of Free R C, which rw does not see.
  erw [Category.id_comp, Category.comp_id]

/-- The coevaluation of an embedded pairing is the embedded coevaluation. -/
theorem embedding_mapExactPairing_coevaluation (X Y : C) [ExactPairing X Y] :
    letI := (embedding R C).mapExactPairing X Y
    η_ ((embedding R C).obj X) ((embedding R C).obj Y) = (embedding R C).map (η_ X Y) := by
  refine (Functor.mapExactPairing_coevaluation (F := embedding R C) X Y).trans ?_
  rw [embedding_ε, embedding_δ]
  -- As for evaluation, the identity comparisons have definitionally equal endpoints.
  erw [Category.id_comp, Category.comp_id]

-- The two general pairing equations do not match the chosen duals under rewriting.
-- Use these four forms explicitly. Simplifying cups and caps to single terms first
-- would prevent the zigzag simp lemmas from matching.

/-- The evaluation for the left dual of an embedded object. -/
theorem evaluation_leftDual_embedding_obj (X : C) [HasLeftDual X] :
    ε_ (ᘁ((embedding R C).obj X)) ((embedding R C).obj X) =
      (embedding R C).map (ε_ (ᘁX) X) :=
  embedding_mapExactPairing_evaluation R (ᘁX) X

/-- The coevaluation for the left dual of an embedded object. -/
theorem coevaluation_leftDual_embedding_obj (X : C) [HasLeftDual X] :
    η_ (ᘁ((embedding R C).obj X)) ((embedding R C).obj X) =
      (embedding R C).map (η_ (ᘁX) X) :=
  embedding_mapExactPairing_coevaluation R (ᘁX) X

/-- The evaluation for the right dual of an embedded object. -/
theorem evaluation_rightDual_embedding_obj (X : C) [HasRightDual X] :
    ε_ ((embedding R C).obj X) ((embedding R C).obj X)ᘁ =
      (embedding R C).map (ε_ X Xᘁ) :=
  embedding_mapExactPairing_evaluation R X Xᘁ

/-- The coevaluation for the right dual of an embedded object. -/
theorem coevaluation_rightDual_embedding_obj (X : C) [HasRightDual X] :
    η_ ((embedding R C).obj X) ((embedding R C).obj X)ᘁ =
      (embedding R C).map (η_ X Xᘁ) :=
  embedding_mapExactPairing_coevaluation R X Xᘁ

/-- The left dual comparison of the embedding is the identity. -/
@[simp]
theorem embedding_mapLeftDualIso (X : C) [HasLeftDual X] :
    (embedding R C).mapLeftDualIso X = Iso.refl _ := by
  apply Iso.ext
  rw [Functor.mapLeftDualIso_hom_eq_leftMate]
  -- Both pairings coincide since instHasLeftDual uses mapExactPairing by definition.
  exact ExactPairing.leftMate_id ((embedding R C).mapExactPairing (ᘁX) X)

/-- The right dual comparison of the embedding is the identity. -/
@[simp]
theorem embedding_mapRightDualIso (X : C) [HasRightDual X] :
    (embedding R C).mapRightDualIso X = Iso.refl _ := by
  apply Iso.ext
  rw [Functor.mapRightDualIso_hom_eq_rightMate]
  -- Both pairings coincide since instHasRightDual uses mapExactPairing by definition.
  exact ExactPairing.rightMate_id ((embedding R C).mapExactPairing X Xᘁ)

/-- Taking the left mate commutes with embedding a morphism. -/
@[simp↓]
theorem leftAdjointMate_embedding_map {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    (ᘁ((embedding R C).map f)) = (embedding R C).map (ᘁf) := by
  apply ExactPairing.leftDualHom_ext (Y := (embedding R C).obj X)
  rw [leftAdjointMate_comp_evaluation]
  have h := congrArg (embedding R C).map (leftAdjointMate_comp_evaluation f)
  rw [Functor.map_comp, Functor.map_comp] at h
  -- The whiskering lemmas use the image of the dual, while the evaluations use
  -- the dual of the image. Rewriting misses these endpoints until instHasLeftDual
  -- unfolds, so compose the equalities at their definitionally equal endpoints.
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact congrArg₂ (· ≫ ·) (embedding_map_whiskerRight f (ᘁY)).symm
      (evaluation_leftDual_embedding_obj R Y)
  · exact congrArg₂ (· ≫ ·) (embedding_map_whiskerLeft X (ᘁf))
      (evaluation_leftDual_embedding_obj R X).symm

/-- Taking the right mate commutes with embedding a morphism. -/
@[simp↓]
theorem rightAdjointMate_embedding_map {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) :
    ((embedding R C).map f)ᘁ = (embedding R C).map (fᘁ) := by
  have h := Functor.mapRightDualIso_hom_naturality (F := embedding R C) f
  rw [embedding_mapRightDualIso, embedding_mapRightDualIso, Iso.refl_hom, Iso.refl_hom] at h
  rw [Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- The left mate of a single term has the same coefficient. -/
@[simp]
theorem leftAdjointMate_single {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) (r : R) :
    leftAdjointMate (X := (embedding R C).obj X) (Y := (embedding R C).obj Y)
      (Finsupp.single f r : (X ⟶ Y) →₀ R) = Finsupp.single (ᘁf) r := by
  have h := leftAdjointMate_smul r ((embedding R C).map f)
  rw [leftAdjointMate_embedding_map, embedding_map, embedding_map] at h
  -- The scalar action on Free homs becomes the Finsupp action only after
  -- unfolding the hom module, so rw cannot match smul_single_one.
  erw [Finsupp.smul_single_one, Finsupp.smul_single_one] at h
  exact h

/-- The right mate of a single term has the same coefficient. -/
@[simp]
theorem rightAdjointMate_single {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) (r : R) :
    rightAdjointMate (X := (embedding R C).obj X) (Y := (embedding R C).obj Y)
      (Finsupp.single f r : (X ⟶ Y) →₀ R) = Finsupp.single (fᘁ) r := by
  have h := rightAdjointMate_smul r ((embedding R C).map f)
  rw [rightAdjointMate_embedding_map, embedding_map, embedding_map] at h
  -- The scalar action on Free homs becomes the Finsupp action only after
  -- unfolding the hom module, so rw cannot match smul_single_one.
  erw [Finsupp.smul_single_one, Finsupp.smul_single_one] at h
  exact h

section RightRigid

variable [RightRigidCategory C]

/-- The bidual comparison of the embedding is the identity. -/
@[simp]
theorem embedding_mapDoubleRightDualIso (X : C) :
    (embedding R C).mapDoubleRightDualIso X = Iso.refl _ := by
  apply Iso.ext
  rw [Functor.mapDoubleRightDualIso_hom]
  -- The bidual formula uses the right rigid instance, while the embedding lemmas
  -- use the individual dual instances. They agree after unfolding instRightRigidCategory.
  erw [embedding_mapRightDualIso R Xᘁ, embedding_mapRightDualIso R X]
  exact (Category.id_comp _).trans (rightAdjointMate_id (X := (embedding R C).obj Xᘁ))

/-- The embedding commutes with the double right dual on morphisms. -/
theorem embedding_map_doubleRightDualFunctor_map {X Y : C} (f : X ⟶ Y) :
    (embedding R C).map ((doubleRightDualFunctor C).map f) =
      (doubleRightDualFunctor (Free R C)).map ((embedding R C).map f) := by
  rw [doubleRightDualFunctor_map, doubleRightDualFunctor_map]
  have h := Functor.mapDoubleRightDualIso_hom_naturality (F := embedding R C) f
  simp only [embedding_mapDoubleRightDualIso, Iso.refl_hom] at h
  -- The identities are on embedded biduals. Unfold the chosen duals of Free R C
  -- to match these with the biduals of embedded objects in the compositions.
  erw [Category.comp_id, Category.id_comp] at h
  exact h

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
  have he := h.trans (lift_map_embedding_map R F (ε_ X Y))
  -- rw cannot match lift_μ at the embedded objects. Congruence lets Lean reduce
  -- (lift R F).obj ((embedding R C).obj X) to F.obj X and the tensor and unit
  -- of Free R C to those of C when matching the endpoints.
  exact congrArg₂ (· ≫ ·) (lift_μ (R := R) F Y X)
    (congrArg₂ (· ≫ ·) he (lift_η (R := R) F))

/-- The left dual comparison of the linear extension is the original comparison. -/
@[simp]
theorem lift_mapLeftDualIso (X : C) [HasLeftDual X]
    [h : HasLeftDual ((lift R F).obj ((embedding R C).obj X))] :
    (lift R F).mapLeftDualIso ((embedding R C).obj X) = F.mapLeftDualIso X (_hFY := h) := by
  -- The lift sends the embedded X to F.obj X by definition. Give the instance
  -- this type so the evaluation formula for F uses the same chosen dual.
  let : HasLeftDual (F.obj X) := h
  apply Iso.ext
  apply ExactPairing.leftDualHom_ext (Y := (lift R F).obj ((embedding R C).obj X))
  refine (Functor.whiskerLeft_mapLeftDualIso_hom_evaluation (F := lift R F)
    ((embedding R C).obj X)).trans ?_
  refine Eq.trans ?_ (Functor.whiskerLeft_mapLeftDualIso_hom_evaluation (F := F) X).symm
  -- instHasLeftDual chooses the embedded left dual and mapExactPairing by definition.
  exact lift_μ_comp_map_evaluation_comp_η R F (ᘁX) X

/-- The right dual comparison of the linear extension is the original comparison. -/
@[simp]
theorem lift_mapRightDualIso (X : C) [HasRightDual X]
    [h : HasRightDual ((lift R F).obj ((embedding R C).obj X))] :
    (lift R F).mapRightDualIso ((embedding R C).obj X) = F.mapRightDualIso X (_hFX := h) := by
  -- The lift sends the embedded X to F.obj X by definition. Give the instance
  -- this type so the evaluation formula for F uses the same chosen dual.
  let : HasRightDual (F.obj X) := h
  apply Iso.ext
  apply ExactPairing.rightHom_ext (X := (lift R F).obj ((embedding R C).obj X))
  refine (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := lift R F)
    ((embedding R C).obj X)).trans ?_
  refine Eq.trans ?_ (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) X).symm
  -- instHasRightDual chooses the embedded right dual and mapExactPairing by definition.
  exact lift_μ_comp_map_evaluation_comp_η R F X Xᘁ

/-- The bidual comparison of the linear extension is the original comparison. -/
@[simp]
theorem lift_mapDoubleRightDualIso [RightRigidCategory C] [RightRigidCategory D] (X : C) :
    (lift R F).mapDoubleRightDualIso ((embedding R C).obj X) = F.mapDoubleRightDualIso X := by
  apply Iso.ext
  rw [Functor.mapDoubleRightDualIso_hom, Functor.mapDoubleRightDualIso_hom]
  -- The dual of the embedded X reduces to the embedding of Xᘁ only after
  -- unfolding the chosen right dual in Free R C.
  erw [lift_mapRightDualIso R F Xᘁ, lift_mapRightDualIso R F X]
  rfl

end CategoryTheory.Free
