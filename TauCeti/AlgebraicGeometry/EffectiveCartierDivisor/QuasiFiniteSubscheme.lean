/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Fiber
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Quasi-finite subschemes of smooth relative curves

A closed subscheme of a smooth relative curve is a relative effective Cartier divisor if
its projection to the base is flat, locally quasi-finite, and locally of finite presentation.
Over a field its ideal is the unit ideal away from its support and a nonzero ideal in a
discrete valuation ring at every point of the support. The fibre criterion then gives
the result over an arbitrary base.

## References

* [The Stacks Project, Lemma 44.3.1](https://stacks.math.columbia.edu/tag/0B9D).
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X S : Scheme.{u}} {I : X.IdealSheafData}

/-- A locally quasi-finite closed subscheme of a smooth curve over a field is an effective
Cartier divisor. -/
theorem isEffectiveCartier_of_locallyQuasiFinite_of_field {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [hSmooth : SmoothOfRelativeDimension 1 f]
    [hQuasiFinite : LocallyQuasiFinite (I.subschemeι ≫ f)] : I.IsEffectiveCartier := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyArtinian I.subscheme := .of_locallyQuasiFinite (I.subschemeι ≫ f)
  refine (isEffectiveCartier_iff_forall_exists_map_germ_eq_span_singleton I).mpr
    fun U x hxU ↦ ?_
  rw [← I.stalkIdeal_eq_map U x hxU]
  by_cases hx : x ∈ I.support
  · obtain ⟨z, rfl⟩ : x ∈ Set.range I.subschemeι := by rwa [range_subschemeι]
    have hz : IsClosed ({I.subschemeι z} : Set X) := by
      rw [← Set.image_singleton]
      exact I.subschemeι.isClosedEmbedding.isClosedMap _ (isClosed_discrete _)
    have hdim := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 1).mp
      inferInstance).2 _ hz
    have : IsRegularLocalRing (X.presheaf.stalk (I.subschemeι z)) :=
      isRegularLocalRing_stalk_of_smooth f _
    have : IsDiscreteValuationRing (X.presheaf.stalk (I.subschemeι z)) :=
      TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr hdim
    have hne : I.stalkIdeal (I.subschemeι z) ≠ ⊥ := by
      intro h
      let e := RingEquiv.ofBijective (I.subschemeι.stalkMap z).hom
        ((I.subschemeι.stalkMap_bijective_iff_stalkIdeal_ker_eq_bot z).mpr
          (by simpa only [ker_subschemeι] using h))
      have hle : ringKrullDim (I.subscheme.presheaf.stalk z) ≤ 0 :=
        (ringKrullDim_stalk_eq_coheight z).le.trans
          ((TauCeti.coheight_le_topologicalKrullDim z).trans
            (topologicalKrullDim_zero_of_discreteTopology I.subscheme))
      rw [← ringKrullDim_eq_of_ringEquiv e, hdim] at hle
      exact (by simp : ¬ ((1 : WithBot ℕ∞) ≤ 0)) hle
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (I.stalkIdeal (I.subschemeι z))).principal
    exact ⟨a, IsSMulRegular.of_ne_zero (fun h ↦ hne (by simpa [h] using ha)), ha⟩
  · refine ⟨1, IsSMulRegular.one _, ?_⟩
    rw [Ideal.span_singleton_one]
    exact not_not.mp (mt ((I.mem_support_iff_stalkIdeal_ne_top x).mpr) hx)

/-- A flat, locally quasi-finite closed subscheme of a smooth relative curve is a relative
effective Cartier divisor if it is locally of finite presentation over the base. -/
theorem isRelativeEffectiveCartier_of_locallyQuasiFinite (f : X ⟶ S)
    [SmoothOfRelativeDimension 1 f] [LocallyQuasiFinite (I.subschemeι ≫ f)]
    [Flat (I.subschemeι ≫ f)] [LocallyOfFinitePresentation (I.subschemeι ≫ f)] :
    I.IsRelativeEffectiveCartier f := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have : LocallyOfFinitePresentation I.subschemeι :=
    locallyOfFinitePresentation_of_comp I.subschemeι f
  refine (isRelativeEffectiveCartier_iff_forall_isEffectiveCartier_comap_fiberι_of_smooth).mpr
    fun s ↦ ?_
  have H := IsPullback.of_hasPullback f (S.fromSpecResidueField s)
  have hSmooth : SmoothOfRelativeDimension 1 (pullback.snd f (S.fromSpecResidueField s)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback H ‹_›
  have hQuasiFinite : LocallyQuasiFinite ((I.comap (f.fiberι s)).subschemeι ≫
      pullback.snd f (S.fromSpecResidueField s)) :=
    MorphismProperty.of_isPullback (I.isPullback_subschemeMap_comap f H) inferInstance
  exact isEffectiveCartier_of_locallyQuasiFinite_of_field (I := I.comap (f.fiberι s))
    (pullback.snd f (S.fromSpecResidueField s)) (hSmooth := hSmooth)
    (hQuasiFinite := hQuasiFinite)

end AlgebraicGeometry.Scheme.IdealSheafData
