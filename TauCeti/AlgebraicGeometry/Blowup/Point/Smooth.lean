/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Blowup.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Smoothness of point blowups

Blowing up a smooth scheme over a field at a separable closed point yields another smooth scheme of
the same relative dimension. This is the closed-point specialization of
`AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_blowupToBase_comp`.

Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/Blowup/Smooth.lean` at commit
`fbf24d0498f093cb364f38006b99a5182db89c71`.
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- The blowup of a smooth scheme of relative dimension `n` over a field at a separable closed
point is smooth of relative dimension `n`. Separability is expressed by the étale residue-field
morphism. -/
theorem smoothOfRelativeDimension_blowupToBase_comp_of_closedPoint
    {k : Type u} [Field k] {X : Scheme.{u}} {n : ℕ} (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n f] {x : X} (hx : IsClosed {x})
    [Etale (X.fromSpecResidueField x ≫ f)] :
    SmoothOfRelativeDimension n ((X.fromSpecResidueField x).ker.blowupToBase ≫ f) := by
  let I := (X.fromSpecResidueField x).ker
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsRegularLocalRing (X.presheaf.stalk x) := isRegularLocalRing_stalk_of_smooth f x
  have hdim := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f n).mp inferInstance).2 x hx
  have hI : I.IsLocallyRegular n := by
    dsimp only [I]
    rw [X.ker_fromSpecResidueField_eq_vanishingIdeal]
    exact IdealSheafData.isLocallyRegular_vanishingIdeal_closure_singleton hx hdim
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have : SmoothOfRelativeDimension 0 (I.subschemeι ≫ f) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 0)
      (X.fromSpecResidueField x).toImage, ← Category.assoc, Scheme.Hom.toImage_imageι]
    exact inferInstance
  exact f.smoothOfRelativeDimension_blowupToBase_comp hI (Nat.zero_add n)

/-- Blowing up the ideal of a closed point of residue degree one preserves smoothness. -/
theorem smoothOfRelativeDimension_blowupToBase_comp_of_residueDegree_eq_one
    {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    {n : ℕ} [SmoothOfRelativeDimension n f] {p : Z} (hp : IsClosed ({p} : Set Z))
    (hdeg : f.residueDegree p = 1) (I : Z.IdealSheafData)
    (hI : (Z.fromSpecResidueField p).ker = I) :
    SmoothOfRelativeDimension n (I.blowupToBase ≫ f) := by
  subst hI
  have := (f.isIso_fromSpecResidueField_comp_iff_residueDegree_eq_one p).mpr hdeg
  exact Scheme.Hom.smoothOfRelativeDimension_blowupToBase_comp_of_closedPoint f hp

end AlgebraicGeometry.Scheme.Hom
