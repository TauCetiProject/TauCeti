/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Fibers.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Fiber
import TauCeti.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# The smooth locus on the geometric fibres of a flat morphism

Let `f : X ⟶ S` be flat and locally of finite presentation. The smooth locus of the fibre `X_s` over
`κ(s)` is the part of the smooth locus of `f` in `X_s`
(`AlgebraicGeometry.Scheme.Hom.preimage_fiberι_smoothLocus`). If `X_s` is geometrically reduced over
`κ(s)`, its smooth locus is dense, so the smooth locus of `f` is dense in `X_s`. It is then also
dense in the base change of `X` to a field `K` along any point `Spec K ⟶ S` with image `s`, since
the projection from this base change to `X_s` is open.

## Main results

* `AlgebraicGeometry.Scheme.Hom.dense_preimage_smoothLocus_pullback_fst`: for a point
  `x : Spec K ⟶ S` with values in a field, such that the fibre of `f` over the image of `x` is
  geometrically reduced, the inverse image of the smooth locus in `X ×_S Spec K` is dense.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV₄*, Publ. Math. IHÉS 32 (1967),
  Théorème 17.5.1: smoothness at a point is flatness together with smoothness of the fibre at the
  point.
* The Stacks Project, *Varieties*, Lemma 33.25.7,
  [Tag 056V](https://stacks.math.columbia.edu/tag/056V), for the density of the smooth locus of a
  geometrically reduced scheme over a field.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- **The smooth locus is dense in the geometric fibres.** Let `f : X ⟶ S` be flat and locally of
finite presentation, and let `x : Spec K ⟶ S` be a point of `S` with values in a field, such that
the fibre of `f` over the image `s` of `x` is geometrically reduced over `κ(s)`. Then the inverse
image of the smooth locus of `f` is dense in the base change `X ×_S Spec K`. -/
theorem dense_preimage_smoothLocus_pullback_fst {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] [Flat f] {K : Type u} [Field K] (x : Spec (.of K) ⟶ S)
    [GeometricallyReduced (f.fiberToSpecResidueField (x (IsLocalRing.closedPoint K)))] :
    Dense (pullback.fst f x ⁻¹ᵁ f.smoothLocus : Set ↥(pullback f x)) := by
  -- `X ×_S Spec K` is a base change of the fibre over the image of `x`.
  obtain ⟨p, hp, H⟩ :=
    (IsPullback.of_hasPullback f x).exists_isPullback_fiberToSpecResidueField
  have hd := dense_smoothLocus_of_geometricallyReduced
    (k := S.residueField (x (IsLocalRing.closedPoint K))) (f.fiberToSpecResidueField _)
  rw [← f.preimage_fiberι_smoothLocus] at hd
  rw [← hp, Scheme.Hom.comp_preimage]
  exact Scheme.dense_preimage_of_isPullback_of_universallyOpen H hd

end AlgebraicGeometry.Scheme.Hom
