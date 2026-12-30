/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section.LineBundle
public import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.Curves.Degree.Criterion
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.Hilbert.RelativelyAmple
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.AmpleLocus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# A section of a family of curves is relatively ample

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves over an arbitrary
scheme, with a section `s`. The line bundle `𝒪(s)` has degree one on every fibre, so it is ample on
every fibre, and hence relatively ample (`isRelativelyAmple_mk_sectionDivisorLineBundle`).

On a smooth proper family of curves with a relatively ample class, the functor of relative effective
Cartier divisors of degree `d` is representable for every `d`
(`isRepresentable_relativeEffectiveCartierDegreeSubfunctor_of_isRelativelyAmple`). In particular
this holds for a family with a section
(`isRepresentable_relativeEffectiveCartierDegreeSubfunctor_of_section`).

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 8.2.
* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, §3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- **Divisors on a family of curves with a relatively ample class.** Let `f` be a proper morphism,
smooth of relative dimension one, over an arbitrary scheme. If `f` has a relatively ample
line-bundle class, its functor of relative effective Cartier divisors of degree `d` is representable
for every `d`. The fibres need not be connected. -/
theorem isRepresentable_relativeEffectiveCartierDegreeSubfunctor_of_isRelativelyAmple
    {a : LineBundleClass X} (ha : a.IsRelativelyAmple f) (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.IsRepresentable :=
  have := Hilbert.isRepresentable_hilbertFunctor_of_isRelativelyAmple ha d
  isRepresentable_of_natIso _ (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d)

variable [GeometricallyConnected f] {s : S ⟶ X}

/-- **A section of a family of curves is relatively ample.** For a section `s` of a smooth proper
family of geometrically connected curves, the class of `𝒪(s)` is relatively ample. -/
theorem isRelativelyAmple_mk_sectionDivisorLineBundle (hs : s ≫ f = 𝟙 S) :
    (LineBundleClass.mk (sectionDivisorLineBundle hs 1)).IsRelativelyAmple f := by
  have := SmoothOfRelativeDimension.smooth 1 f
  refine LineBundleClass.isRelativelyAmple_iff_forall_isAmple_pullback_fiberι.mpr fun t ↦ ?_
  let K := S.residueField t
  let _ : (f.fiber t).Over (Spec (.of K)) := f.fiberOverSpecResidueField t
  have H : IsPullback (f.fiberι t) (f.fiber t ↘ Spec (.of K)) f (S.fromSpecResidueField t) :=
    IsPullback.of_hasPullback _ _
  have : IsProper (f.fiber t ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 (f.fiber t ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected (f.fiber t ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  have := SmoothOfRelativeDimension.smooth 1 (f.fiber t ↘ Spec (.of K))
  have : IsIntegral (f.fiber t) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (f.fiber t ↘ Spec (.of K))
  have : (f.fiber t).IsProjectiveOver K := Scheme.isProjectiveOver_of_topologicalKrullDim_le_one
    ((relativeDimensionLE_iff_of_field (f.fiber t ↘ Spec (.of K))).mp inferInstance)
  refine LineBundleClass.isAmple_of_eulerDegree_pos K ?_
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk,
    eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback hs 1 K H]
  exact one_pos

include s in
/-- **Divisors on a family of curves with a section.** Let `f` be a smooth proper family of
geometrically connected curves over an arbitrary scheme. If `f` has a section, its functor of
relative effective Cartier divisors of degree `d` is representable for every `d`. -/
theorem isRepresentable_relativeEffectiveCartierDegreeSubfunctor_of_section (hs : s ≫ f = 𝟙 S)
    (d : ℕ) : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.IsRepresentable :=
  isRepresentable_relativeEffectiveCartierDegreeSubfunctor_of_isRelativelyAmple
    (isRelativelyAmple_mk_sectionDivisorLineBundle hs) d

end TauCeti.AlgebraicGeometry
