/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.NumericallyTrivial
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.BaseChange

/-!
# Numerical equivalence on a surface under extension of the ground field

Let `X` be a proper, geometrically integral surface, smooth over a field `k`, let `K / k` be an
arbitrary field extension, and let `g : X_K ⟶ X` be the projection from the base change. Two
line-bundle classes `a` and `b` on `X` are numerically equivalent if and only if `g^* a` and `g^* b`
are (`TauCeti.AlgebraicGeometry.Chow.numericallyEquivalent_pullback_iff`).

Since pullback preserves intersection numbers, numerical equivalence descends from `X_K` to `X`
(`TauCeti.AlgebraicGeometry.Chow.NumericallyEquivalent.of_pullback`). For the converse, numerical
equivalence on a smooth surface is numerical triviality of the quotient of the two classes
(`numericallyEquivalent_iff_numericallyTrivial_of_smooth`). This property is preserved by
`LineBundleClass.NumericallyTrivial.pullback_of_comp_eq` over any field extension.

The surface is not assumed to be projective.

## Main results

* `TauCeti.AlgebraicGeometry.Chow.NumericallyEquivalent.pullback`: numerical equivalence is
  preserved by extension of the ground field;
* `TauCeti.AlgebraicGeometry.Chow.numericallyEquivalent_pullback_iff`: it is preserved and
  reflected.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section FieldExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))] {g : Y ⟶ X}
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))]

/-- **Numerical equivalence is preserved by extension of the ground field.** Let `X` be a proper,
geometrically integral surface, smooth over a field `k`, and let `Y` be its base change along an
arbitrary field extension `K / k`, given as a cartesian square with projection `g : Y ⟶ X`. If two
line-bundle classes on `X` are numerically equivalent, then so are their pullbacks to `Y`. The test
classes on `Y` need not come from `X`. -/
theorem NumericallyEquivalent.pullback
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {a b : LineBundleClass X} (h : NumericallyEquivalent k X a b) :
    NumericallyEquivalent K Y (LineBundleClass.pullback g a) (LineBundleClass.pullback g b) := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of K)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 2).of_isPullback H ‹_›
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H ‹_›
  have : GeometricallyIntegral (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H ‹_›
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton (Y ↘ Spec (.of K))
  rw [numericallyEquivalent_iff_numericallyTrivial_of_smooth] at h ⊢
  rw [← LineBundleClass.pullback_inv, ← LineBundleClass.pullback_mul]
  exact h.pullback_of_comp_eq H.w

/-- **Numerical equivalence and extension of the ground field.** On a proper, geometrically integral
surface, smooth over a field `k`, two line-bundle classes are numerically equivalent exactly when
their pullbacks to the base change along an arbitrary field extension `K / k` are. -/
theorem numericallyEquivalent_pullback_iff
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {a b : LineBundleClass X} :
    NumericallyEquivalent K Y (LineBundleClass.pullback g a) (LineBundleClass.pullback g b) ↔
      NumericallyEquivalent k X a b :=
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  ⟨NumericallyEquivalent.of_pullback H, NumericallyEquivalent.pullback H⟩

end FieldExtension

end TauCeti.AlgebraicGeometry.Chow
