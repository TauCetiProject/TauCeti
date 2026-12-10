/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
import TauCeti.AlgebraicGeometry.RelativeProj.Proper

/-!
# Projective morphisms

A morphism of schemes is projective if it is a closed subscheme of the projective bundle of
a finite-type quasi-coherent module on the base. This is the definition in the Stacks Project,
[Definition 29.44.1](https://stacks.math.columbia.edu/tag/01W8). Projective morphisms are proper
and stable under base change. Their closed subschemes are again projective over the base.
In particular, the relative `Proj` of an algebra generated in degree one is projective whenever
its degree-one component is of finite type.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open ProjectiveBundles projectiveBundle

universe u

variable {X Y S : Scheme.{u}}

/-- A scheme morphism `X ⟶ S` is projective if it admits a closed immersion over `S` into the
projective bundle of a finite-type quasi-coherent module on `S`. -/
@[mk_iff, stacks 01W8]
class IsProjective (f : X ⟶ S) : Prop where
  /-- A closed immersion over the base into a projective bundle of a finite-type module. -/
  exists_isClosedImmersion : ∃ (F : QuasicoherentSheaf S) (_ : F.obj.IsFiniteType)
    (i : X ⟶ projectiveBundle S F.obj), IsClosedImmersion i ∧ i ≫ projection S F.obj = f

namespace IsProjective

/-- A projective bundle of a finite-type module is projective over its base. -/
instance (F : S.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    IsProjective (projection S F) :=
  ⟨⟨⟨F, inferInstance⟩, inferInstance, 𝟙 _, inferInstance, Category.id_comp _⟩⟩

/-- A closed subscheme of a projective scheme over `S` is projective over `S`. -/
instance comp_of_isClosedImmersion (g : Y ⟶ S) [IsProjective g] (i : X ⟶ Y)
    [IsClosedImmersion i] : IsProjective (i ≫ g) := by
  obtain ⟨F, hF, j, _, rfl⟩ := IsProjective.exists_isClosedImmersion (f := g)
  exact ⟨⟨F, hF, i ≫ j, inferInstance, Category.assoc _ _ _⟩⟩

/-- Closed immersions are projective, using the projective bundle of the structure sheaf. -/
instance (priority := 100) of_isClosedImmersion (i : X ⟶ S) [IsClosedImmersion i] :
    IsProjective i := by
  let L : InvertibleSheaf S := ⟨SheafOfModules.unit S.ringCatSheaf, inferInstance⟩
  let e := projectiveBundle.rankOne L
  have h : IsProjective ((i ≫ e.inv) ≫ projection S L.obj) := inferInstance
  simpa only [Category.assoc, projectiveBundle.rankOne_inv_projection, Category.comp_id, e]
    using h

/-- Every projective morphism is proper. -/
instance isProper (f : X ⟶ S) [IsProjective f] : IsProper f := by
  obtain ⟨F, _, i, _, rfl⟩ := IsProjective.exists_isClosedImmersion (f := f)
  have : IsProper (projection S F.obj) :=
    isProper_relativeProjToBase_gradedSymmetricAlgebra F
  infer_instance

/-- Projectivity is preserved under arbitrary base change. -/
instance : MorphismProperty.IsStableUnderBaseChange @IsProjective.{u} where
  of_isPullback {X Y Y' S f g f' g'} h hg := by
    obtain ⟨F, hfinite, i, hi, rfl⟩ := hg.exists_isClosedImmersion
    have hF : ((QuasicoherentSheaf.pullback f).obj F).obj.IsFiniteType := by
      rw [QuasicoherentSheaf.pullback_obj_obj]
      exact @Scheme.Modules.isFiniteType_pullback _ _ f F.obj hfinite
    have b := projectiveBundle.isPullback f F
    have h' := h.flip.of_right' b
    exact ⟨⟨(QuasicoherentSheaf.pullback f).obj F, hF, _,
      MorphismProperty.of_isPullback h'.flip hi, b.lift_fst _ _ _⟩⟩

end IsProjective

open GradedQuasicoherentAlgebra in
/-- The relative `Proj` of an algebra generated in degree one, with degree-one component of
finite type, is projective over the base. The projective presentation is induced by the graded
map from the symmetric algebra on the degree-one component. -/
theorem _root_.CategoryTheory.CommMon.isProjective_relativeProjToBase_of_isGeneratedInDegreeOne
    {A : CommMon (GradedObject ℕ S.Modules)} [∀ n, (A.X n).IsQuasicoherent]
    (h : A.IsGeneratedInDegreeOne) [(A.X 1).IsFiniteType] : IsProjective A.relativeProjToBase := by
  let B : GradedQuasicoherentAlgebra S :=
    ⟨A, (isGradedQuasicoherentAlgebra_iff A).mpr inferInstance⟩
  let F := degreeOne.obj B
  have hF : F.obj.IsFiniteType := degree_obj_obj B 1 ▸ inferInstance
  let φ := (gradedSymmetricAlgebraLift (𝟙 F)).hom
  let hφ := irrelevant_le_map_gradedSymmetricAlgebraLift B h
  exact ⟨⟨F, hF, CommMon.relativeProjMap φ hφ,
    isClosedImmersion_relativeProjMap_gradedSymmetricAlgebraLift B h,
    CommMon.relativeProjMap_relativeProjToBase φ hφ⟩⟩

end TauCeti.AlgebraicGeometry
