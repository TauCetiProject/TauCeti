/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Basic
public import TauCeti.AlgebraicGeometry.Hilbert.Curve.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Geometry
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Ordered.Cover
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Smooth
import TauCeti.AlgebraicGeometry.Hilbert.Curve.RelativeDivisor
import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Geometry of the Hilbert schemes of smooth proper curves

When the lower-degree Hilbert functors are representable, a degree-`d` Hilbert representative of
a smooth proper curve is proper and smooth of relative dimension `d`. For a geometrically connected
curve, the representative is also geometrically integral. All three properties follow from the
comparison with the effective Cartier divisor functor. Over a field, curve Hilbert
representability supplies the representatives in all degrees, so the Hilbert scheme `Hilbᵈ` of a
smooth proper curve is smooth and proper of relative dimension `d`, and it has dimension `d` when
the curve is nonempty.

## References

* The Stacks Project, Tag 0B9I.
* The Stacks Project, Tag 0B9G, for the addition map.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.Hilbert

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- Every degree-`d` Hilbert representative of a smooth proper curve is smooth of relative
dimension `d` if the Hilbert functors in lower degrees are representable. -/
theorem smoothOfRelativeDimension_of_representableBy_hilbertFunctor
    (d : ℕ) (hrep : ∀ n < d, (hilbertFunctor f n).IsRepresentable)
    {H : Over S} (e : (hilbertFunctor f d).RepresentableBy H) :
    SmoothOfRelativeDimension d H.hom := by
  refine smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor d
    ?_ (e.ofIso (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d))
  intro n hn
  let := hrep n hn
  exact isRepresentable_of_natIso _ (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f n)

/-- Every degree-`d` Hilbert representative of a smooth proper curve with geometrically
connected fibres is geometrically integral if the lower-degree Hilbert functors are
representable. -/
theorem geometricallyIntegral_of_representableBy_hilbertFunctor [GeometricallyConnected f]
    (d : ℕ) (hrep : ∀ n < d, (hilbertFunctor f n).IsRepresentable)
    {H : Over S} (e : (hilbertFunctor f d).RepresentableBy H) :
    GeometricallyIntegral H.hom := by
  refine geometricallyIntegral_of_representableBy_relativeEffectiveCartierDegreeSubfunctor d
    ?_ (e.ofIso (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d))
  intro n hn
  let := hrep n hn
  exact isRepresentable_of_natIso _ (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f n)

/-- Every degree-`d` Hilbert representative of a smooth proper curve is proper over the base
if the Hilbert functors in lower degrees are representable. -/
theorem isProper_of_representableBy_hilbertFunctor
    (d : ℕ) (hrep : ∀ n < d, (hilbertFunctor f n).IsRepresentable)
    {H : Over S} (e : (hilbertFunctor f d).RepresentableBy H) :
    IsProper H.hom := by
  refine isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor d
    ?_ (e.ofIso (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d))
  intro n hn
  let := hrep n hn
  exact isRepresentable_of_natIso _ (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f n)

/-- The chosen degree-`d` Hilbert representative of a smooth proper curve over a field
is smooth of relative dimension `d`. -/
theorem smoothOfRelativeDimension_reprX_hilbertFunctor_of_isProper
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsProper g] [SmoothOfRelativeDimension 1 g] (d : ℕ) :
    letI := isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
    SmoothOfRelativeDimension d (hilbertFunctor g d).reprX.hom := by
  let := isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
  exact smoothOfRelativeDimension_of_representableBy_hilbertFunctor g d
    (fun n _ ↦ isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g n)
    (Functor.representableBy _)

/-- The chosen degree-`d` Hilbert representative of a smooth proper geometrically connected
curve over a field is geometrically integral. -/
theorem geometricallyIntegral_reprX_hilbertFunctor_of_isProper
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g] (d : ℕ) :
    letI := isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
    GeometricallyIntegral (hilbertFunctor g d).reprX.hom := by
  let := isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
  exact geometricallyIntegral_of_representableBy_hilbertFunctor g d
    (fun n _ ↦ isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g n)
    (Functor.representableBy _)

/-- The chosen degree-`d` Hilbert representative of a smooth proper curve over a field
is proper. -/
theorem isProper_reprX_hilbertFunctor_of_isProper
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsProper g] [SmoothOfRelativeDimension 1 g] (d : ℕ) :
    letI := isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
    IsProper (hilbertFunctor g d).reprX.hom := by
  let := isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
  exact isProper_of_representableBy_hilbertFunctor g d
    (fun n _ ↦ isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g n)
    (Functor.representableBy _)

/-- The chosen degree-`d` Hilbert representative of a smooth proper curve over a field is a
Noetherian scheme. -/
theorem isNoetherian_reprX_hilbertFunctor_of_isProper
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsProper g] [SmoothOfRelativeDimension 1 g] (d : ℕ) :
    letI := isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
    IsNoetherian (hilbertFunctor g d).reprX.left := by
  let := isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
  have := isProper_reprX_hilbertFunctor_of_isProper g d
  exact isNoetherian_of_finiteType (hilbertFunctor g d).reprX.hom

/-- The chosen degree-`d` Hilbert representative of a nonempty smooth proper curve over a field
has dimension `d`. -/
theorem topologicalKrullDim_reprX_hilbertFunctor_of_isProper
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsProper g] [SmoothOfRelativeDimension 1 g] [Nonempty C] (d : ℕ) :
    letI := isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
    topologicalKrullDim (hilbertFunctor g d).reprX.left = d := by
  let := isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
  have := smoothOfRelativeDimension_reprX_hilbertFunctor_of_isProper g d
  have := surjective_hom_of_relativeEffectiveCartierDegreeSubfunctor_representableBy g
    (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert g) d
  have : Nonempty (hilbertFunctor g d).reprX.left :=
    (hilbertFunctor g d).reprX.hom.surjective.nonempty
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (hilbertFunctor g d).reprX.hom

end TauCeti.AlgebraicGeometry.Hilbert
