/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
import TauCeti.AlgebraicGeometry.RelativeProj.ProjectiveBundle
import TauCeti.AlgebraicGeometry.RelativeProj.Proper

/-!
# Projective morphisms

A morphism of schemes is projective if it is a closed subscheme of the projective bundle of
a finite-type quasi-coherent module on the base. This is the definition in the Stacks Project,
[Definition 29.44.1](https://stacks.math.columbia.edu/tag/01W8). Projective morphisms are proper
and stable under base change. The projective bundle of a finite-type module, in particular
projective space `P(𝒪_S^I)` (`ProjectiveBundles.projectiveBundle.isProjective_projection_free`),
is projective over the base. Closed immersions are projective, and closed subschemes of projective
schemes over the base are again projective over the base.
In particular, the relative `Proj` of an algebra generated in degree one is projective whenever
its degree-one component is of finite type. Conversely, a universally closed morphism with an
immersion over the base into the projective bundle of a finite-type module is projective
(`IsProjective.of_isImmersion`), since the immersion is then closed. For a morphism locally of
finite type over a quasi-compact quasi-separated base, a relatively ample line bundle provides such
an immersion, so a proper morphism with a relatively ample line bundle is projective
(`IsProjective.of_isRelativelyAmple`, proved with the line-bundle machinery in
`TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.RelativelyAmple`).

The positive twists `𝒪(n)` of the projective bundle of a finite-type module are relatively ample
for its projection (`projectiveBundle.isRelativelyAmple_twistingSheaf`), so the pullback of `𝒪(1)`
along a closed immersion into it is relatively ample: every projective morphism carries a
relatively ample line bundle (`IsProjective.exists_isRelativelyAmple`). Over a quasi-compact base,
relative ampleness composes after twisting by a large power (Stacks, Tag 0C4K), so a composite of
projective morphisms also carries one (`IsProjective.exists_isRelativelyAmple_comp`).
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

namespace ProjectiveBundles.projectiveBundle

/-- A projective bundle of a finite-type module is projective over its base. -/
instance isProjective_projection (F : S.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    IsProjective (projection S F) :=
  ⟨⟨⟨F, inferInstance⟩, inferInstance, 𝟙 _, inferInstance, Category.id_comp _⟩⟩

-- Instance search does not find `isProjective_projection` for the underlying module `F.obj` of a
-- bundled sheaf `F`, so this case is a separate instance.
/-- The projective bundle of the underlying module of a finite-type quasi-coherent sheaf is
projective over `S`. -/
instance isProjective_projection_obj (F : QuasicoherentSheaf S) [F.obj.IsFiniteType] :
    IsProjective (projection S F.obj) :=
  isProjective_projection F.obj

-- Instance search finds neither instance above for `𝒪_S^I`: the module
-- `(QuasicoherentSheaf.free S I).obj` unfolds to `SheafOfModules.free I`, which does not unify
-- with `QuasicoherentSheaf.obj ?F`, nor with `?F : S.Modules` under the instance transparency.
/-- Projective space `P(𝒪_S^I)` over `S` is projective over `S`. -/
instance isProjective_projection_free (I : Type u) [Finite I] :
    IsProjective (projection S (QuasicoherentSheaf.free S I).obj) :=
  isProjective_projection (QuasicoherentSheaf.free S I).obj

end ProjectiveBundles.projectiveBundle

namespace IsProjective

/-- A closed subscheme of a projective scheme over `S` is projective over `S`. -/
instance comp_of_isClosedImmersion (g : Y ⟶ S) [IsProjective g] (i : X ⟶ Y)
    [IsClosedImmersion i] : IsProjective (i ≫ g) := by
  obtain ⟨F, hF, j, _, rfl⟩ := IsProjective.exists_isClosedImmersion (f := g)
  exact ⟨⟨F, hF, i ≫ j, inferInstance, Category.assoc _ _ _⟩⟩

/-- A closed immersion is projective: it is a closed subscheme of the projective bundle of the
structure sheaf, whose projection to the base is an isomorphism. -/
instance of_isClosedImmersion (i : X ⟶ S) [IsClosedImmersion i] : IsProjective i := by
  let L := InvertibleSheaf.trivial S
  exact ⟨⟨⟨L.obj, inferInstance⟩, inferInstance, i ≫ (rankOne L).inv, inferInstance, by simp⟩⟩

/-- **A universally closed subscheme of a projective bundle is projective.** If `f : X ⟶ S` is
universally closed, for instance proper, and `i : X ⟶ P(F)` is an immersion over `S` into the
projective bundle of a finite-type quasi-coherent module, then `f` is projective: `i` is universally
closed, since `P(F) ⟶ S` is separated, hence a closed immersion. -/
theorem of_isImmersion (f : X ⟶ S) [UniversallyClosed f] (F : QuasicoherentSheaf S)
    [F.obj.IsFiniteType] (i : X ⟶ projectiveBundle S F.obj) [IsImmersion i]
    (hi : i ≫ projection S F.obj = f) : IsProjective f := by
  subst hi
  have : IsSeparated (projection S F.obj) := isSeparated_projection F.obj
  exact ⟨⟨F, inferInstance, i, .of_comp_of_isSeparated i (projection S F.obj), rfl⟩⟩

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

/-- The base change `X ×_S Y ⟶ Y` of a projective morphism `X ⟶ S` is projective. -/
instance pullback_snd (f : X ⟶ S) (g : Y ⟶ S) [IsProjective f] :
    IsProjective (pullback.snd f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) ‹_›

/-- The base change `X ×_S Y ⟶ X` of a projective morphism `Y ⟶ S` is projective. -/
instance pullback_fst (f : X ⟶ S) (g : Y ⟶ S) [IsProjective g] :
    IsProjective (pullback.fst f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip ‹_›

/-- **A projective morphism carries a relatively ample line bundle**, for instance the pullback of
the twisting sheaf `𝒪(1)` along a closed immersion over the base into the projective bundle of a
finite-type module. -/
theorem exists_isRelativelyAmple (f : X ⟶ S) [IsProjective f] :
    ∃ a : LineBundleClass X, a.IsRelativelyAmple f := by
  obtain ⟨F, _, i, _, rfl⟩ := IsProjective.exists_isClosedImmersion (f := f)
  exact ⟨_, (projectiveBundle.isRelativelyAmple_twistingSheaf S F.obj one_pos).pullback i⟩

/-- **A composite of projective morphisms over a quasi-compact base carries a relatively ample
line bundle.** For projective `f : X ⟶ Y` and `g : Y ⟶ S` with `S` quasi-compact, some line-bundle
class on `X` is relatively ample for `f ≫ g` (Stacks, Tag 0C4K). -/
theorem exists_isRelativelyAmple_comp [CompactSpace S] (f : X ⟶ Y) (g : Y ⟶ S) [IsProjective f]
    [IsProjective g] : ∃ a : LineBundleClass X, a.IsRelativelyAmple (f ≫ g) := by
  -- A class `a * f^*b ^ n` with `a` relatively ample for `f`, `b` for `g` and `n` large works
  -- (`LineBundleClass.IsRelativelyAmple.eventually_isRelativelyAmple_comp_mul_pullback_pow`).
  obtain ⟨a, ha⟩ := exists_isRelativelyAmple f
  obtain ⟨b, hb⟩ := exists_isRelativelyAmple g
  obtain ⟨n, hn⟩ := (ha.eventually_isRelativelyAmple_comp_mul_pullback_pow hb).exists
  exact ⟨_, hn⟩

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
  exact ⟨⟨F, hF, B.relativeProjToProjectiveBundle h, inferInstance,
    B.relativeProjToProjectiveBundle_projection h⟩⟩

end TauCeti.AlgebraicGeometry
