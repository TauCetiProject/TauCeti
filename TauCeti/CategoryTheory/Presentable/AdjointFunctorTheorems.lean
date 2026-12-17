/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable
public import Mathlib.CategoryTheory.Presentable.SolutionSetCondition
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Uniformization
import TauCeti.CategoryTheory.Functor.KanExtension.Dense
import TauCeti.CategoryTheory.Generator.StrongGenerator

/-!
# Adjoint functor theorems for locally presentable categories

A functor `F : C ⥤ D` from a locally presentable category to a locally small category is a left
adjoint exactly when it preserves small colimits. The `κ`-presentable objects of `C` form a
small dense subcategory, so this is an instance of the left adjoint functor theorem for categories
with a small dense subcategory,
`CategoryTheory.Functor.IsDense.isLeftAdjoint_of_preservesColimits`.

A functor `G : D ⥤ C` between accessible categories, with `D` complete, is a right adjoint
exactly when it is accessible and preserves small limits. Accessible functors between accessible
categories satisfy the solution set condition, which gives one direction by the general adjoint
functor theorem. For the other, a right adjoint between accessible categories is accessible: if
the left adjoint `F` sends `κ`-presentable objects to `κ`-presentable objects and `C` is
`κ`-accessible, then `G` preserves `κ`-filtered colimits, because morphisms from a
`κ`-presentable object `X` into `G` of such a colimit are morphisms from the `κ`-presentable object
`F.obj X` into the colimit, and the `κ`-presentable objects of `C` detect isomorphisms. The
uniformization theorem provides such a `κ`.

## Main results

* `CategoryTheory.Functor.isLeftAdjoint_iff_preservesColimits`: a functor from a locally
  presentable category to a locally small one is a left adjoint if and only if it preserves
  small colimits.
* `CategoryTheory.Adjunction.isCardinalAccessible_of_preservesCardinalPresentable`: if `F ⊣ G`,
  the source of `F` is `κ`-accessible and `F` preserves `κ`-presentable objects, then `G` is
  `κ`-accessible.
* `CategoryTheory.Functor.isAccessible_of_isRightAdjoint`: a right adjoint between accessible
  categories is accessible.
* `CategoryTheory.Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits`: a functor
  between accessible categories with complete source is a right adjoint if and only if it is
  accessible and preserves small limits.

## References

* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Math. Soc.
  Lecture Note Series 189, Cambridge Univ. Press (1994), Theorem 1.66 and Proposition 2.23.
-/

public section

universe w v v' u u'

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace Functor

/-- Left adjoint functor theorem: a functor from a locally presentable category to a locally
small category that preserves small colimits is a left adjoint. -/
theorem isLeftAdjoint_of_preservesColimits [IsLocallyPresentable.{w} C]
    [LocallySmall.{w} D] (F : C ⥤ D) [PreservesColimitsOfSize.{w, w} F] : F.IsLeftAdjoint := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  exact IsDense.isLeftAdjoint_of_preservesColimits
    ((equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse ⋙
      (isCardinalPresentable C κ).ι) F

/-- A functor from a locally presentable category to a locally small category is a left adjoint
if and only if it preserves small colimits. -/
theorem isLeftAdjoint_iff_preservesColimits [IsLocallyPresentable.{w} C]
    [LocallySmall.{w} D] (F : C ⥤ D) :
    F.IsLeftAdjoint ↔ PreservesColimitsOfSize.{w, w} F :=
  ⟨fun _ ↦ (Adjunction.ofIsLeftAdjoint F).leftAdjoint_preservesColimits,
    fun _ ↦ F.isLeftAdjoint_of_preservesColimits⟩

end Functor

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C}

/-- If `F ⊣ G`, the category `C` is `κ`-accessible and `F` preserves `κ`-presentable objects,
then `G` preserves `κ`-filtered colimits. -/
lemma isCardinalAccessible_of_preservesCardinalPresentable (adj : F ⊣ G) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ] [F.PreservesCardinalPresentable κ] :
    G.IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := ⟨fun {K} ↦ ⟨fun {c} hc ↦ by
    have := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    have := isFiltered_of_isCardinalFiltered J κ
    let hK := colimit.isColimit (K ⋙ G)
    suffices IsIso (hK.desc (G.mapCocone c)) from ⟨IsColimit.ofPointIso hK⟩
    -- The comparison morphism is tested against the `κ`-presentable objects `X` of `C`: a
    -- morphism `X ⟶ G.obj c.pt` is the transpose of one `F.obj X ⟶ c.pt`, which factors
    -- essentially uniquely through the colimit cocone since `F.obj X` is `κ`-presentable.
    refine (isCardinalFilteredGenerator_isCardinalPresentable C κ).isStrongGenerator.isDetecting
      _ fun X (hX : IsCardinalPresentable X κ) h ↦ ?_
    obtain ⟨j, u, hu⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc
      ((adj.homEquiv _ _).symm h)
    refine ⟨adj.homEquiv _ _ u ≫ colimit.ι (K ⋙ G) j, ?_, fun g hg ↦ ?_⟩
    · simp [hK, ← adj.homEquiv_naturality_right, hu]
    · obtain ⟨j', v, rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hK g
      obtain ⟨k, a, b, hab⟩ := IsCardinalPresentable.exists_eq_of_isColimit κ hc
        ((adj.homEquiv _ _).symm v) u (by
          rw [hu, ← adj.homEquiv_naturality_right_symm]
          congr 1
          simpa [hK] using hg)
      -- Transposing `hab` along `adj` identifies `v` and `adj.homEquiv _ _ u` at stage `k`.
      have key : v ≫ G.map (K.map a) = adj.homEquiv _ _ u ≫ G.map (K.map b) := by
        simpa [adj.homEquiv_naturality_right] using congrArg (adj.homEquiv _ _) hab
      simp [← colimit.w (K ⋙ G) a, ← colimit.w (K ⋙ G) b, reassoc_of% key]⟩⟩

end Adjunction

namespace Functor

/-- A right adjoint between accessible categories is accessible. -/
theorem isAccessible_of_isRightAdjoint [IsAccessibleCategory.{w} C]
    [IsAccessibleCategory.{w} D] (G : D ⥤ C) [G.IsRightAdjoint] : G.IsAccessible.{w} := by
  have := G.leftAdjoint.isAccessible_of_isCardinalAccessible Cardinal.aleph0.{w}
  obtain ⟨κ, _, _, -, -, _⟩ := IsCardinalAccessibleCategory.uniformization.{w} G.leftAdjoint
  have := (Adjunction.ofIsRightAdjoint G).isCardinalAccessible_of_preservesCardinalPresentable κ
  exact G.isAccessible_of_isCardinalAccessible κ

/-- Right adjoint functor theorem: a functor between accessible categories whose source is
complete is a right adjoint if and only if it is accessible and preserves small limits. -/
theorem isRightAdjoint_iff_isAccessible_and_preservesLimits [IsAccessibleCategory.{w} C]
    [IsAccessibleCategory.{w} D] [HasLimitsOfSize.{w, w} D] (G : D ⥤ C) :
    G.IsRightAdjoint ↔ G.IsAccessible.{w} ∧ PreservesLimitsOfSize.{w, w} G :=
  ⟨fun _ ↦ ⟨G.isAccessible_of_isRightAdjoint,
      (Adjunction.ofIsRightAdjoint G).rightAdjoint_preservesLimits⟩,
    fun ⟨_, _⟩ ↦ isRightAdjoint_of_preservesLimits_of_solutionSetCondition G
      (SolutionSetCondition.of_isCardinalAccessible G)⟩

end Functor

end CategoryTheory
