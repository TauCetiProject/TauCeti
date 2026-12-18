/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Smoothness of point blowups on surfaces

Blowing up a smooth surface over a field at a separable closed point gives another smooth
surface. The exceptional Cartier divisor is the projective line over the residue field and
is therefore smooth of relative dimension one over the base field.

Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/Blowup/Smooth.lean` at commit
`fbf24d0498f093cb364f38006b99a5182db89c71`.
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- The blowup of a smooth surface over a field at a separable closed point is smooth of
relative dimension two. Separability is expressed by the étale residue-field morphism. -/
theorem smoothOfRelativeDimension_blowupToBase_comp_of_closedPoint
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] {x : X} (hx : IsClosed {x})
    [Etale (X.fromSpecResidueField x ≫ f)] :
    SmoothOfRelativeDimension 2 ((X.fromSpecResidueField x).ker.blowupToBase ≫ f) := by
  let I := (X.fromSpecResidueField x).ker
  let π := I.blowupToBase
  let E := I.comap π
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsRegularLocalRing (X.presheaf.stalk x) := isRegularLocalRing_stalk_of_smooth f x
  have hdim := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 2).mp inferInstance).2 x hx
  obtain ⟨e, he, -⟩ :=
    Scheme.IdealSheafData.exists_blowupExceptionalIsoProjectiveLine_of_closedPoint x hx hdim
  have : SmoothOfRelativeDimension 1 (E.subschemeι ≫ π ≫ f) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1) e.hom,
      ← Category.assoc e.hom E.subschemeι, he.w_assoc]
    have hs : SmoothOfRelativeDimension (1 + 0)
        ((projectiveLine (X.residueField x) ↘ Spec (.of (X.residueField x))) ≫
          X.fromSpecResidueField x ≫ f) := inferInstance
    simpa only [Nat.add_zero] using hs
  let U : X.Opens := I.support.compl
  have hU : E.support.compl = π ⁻¹ᵁ U := I.compl_support_comap π
  have : SmoothOfRelativeDimension 2 (Scheme.Opens.ι E.support.compl ≫ π ≫ f) := by
    rw [hU, ← morphismRestrict_ι_assoc]
    have : IsIso (π ∣_ U) := I.isIso_blowupToBase_restrict_compl_support
    exact IsZariskiLocalAtSource.comp
      (IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 2) inferInstance U.ι) (π ∣_ U)
  exact I.isEffectiveCartier_comap_blowupToBase.smoothOfRelativeDimension_succ (n := 1) (π ≫ f)

/-- Blowing up the ideal of a closed point of residue degree one preserves smooth surfaces. -/
theorem smoothOfRelativeDimension_blowupToBase_comp_of_residueDegree_eq_one
    {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] {p : Z} (hp : IsClosed ({p} : Set Z))
    (hdeg : f.residueDegree p = 1) (I : Z.IdealSheafData)
    (hI : (Z.fromSpecResidueField p).ker = I) :
    SmoothOfRelativeDimension 2 (I.blowupToBase ≫ f) := by
  subst hI
  have := (f.isIso_fromSpecResidueField_comp_iff_residueDegree_eq_one p).mpr hdeg
  exact Scheme.Hom.smoothOfRelativeDimension_blowupToBase_comp_of_closedPoint f hp

end AlgebraicGeometry.Scheme.Hom
