/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Curve.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Smooth
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Hilbert.Degree.Zero
import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Geometry of the Hilbert schemes of smooth proper curves

When the lower-degree Hilbert functors are representable, a degree-`d` Hilbert representative of
a smooth proper curve is smooth of relative dimension `d`. For a geometrically connected curve,
the representative is also geometrically integral. Smoothness follows from the comparison
with the effective Cartier divisor functor. Geometric integrality uses induction through the
finite locally free surjection `effectiveCartierAddition`. Over a field, curve Hilbert
representability supplies the representatives in all degrees.

## References

* The Stacks Project, Tag 0B9I.
* The Stacks Project, Tag 0B9J, for the addition map.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.Hilbert

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]

private noncomputable abbrev hilbertAddition {d : ℕ} {D H : Over S}
    (eD : (hilbertFunctor f d).RepresentableBy D)
    (e : (hilbertFunctor f (d + 1)).RepresentableBy H) : D ⊗ Over.mk f ⟶ H :=
  (eD.ofIso (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d))
    |>.effectiveCartierAddition (e.ofIso
      (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f (d + 1)))

private theorem hilbertAddition_left_comp_hom {d : ℕ} {D H : Over S}
    (eD : (hilbertFunctor f d).RepresentableBy D)
    (e : (hilbertFunctor f (d + 1)).RepresentableBy H) :
    (hilbertAddition f eD e).left ≫ H.hom = pullback.fst D.hom f ≫ D.hom := by
  simp only [Over.w, Over.tensorObj_hom, Over.mk_hom]

/-- Every degree-`d` Hilbert representative of a smooth proper curve is smooth of relative
dimension `d` if the Hilbert functors in lower degrees are representable. -/
theorem smoothOfRelativeDimension_of_representableBy_hilbertFunctor
    (d : ℕ) (hrep : ∀ n < d, (hilbertFunctor f n).IsRepresentable)
    {H : Over S} (e : (hilbertFunctor f d).RepresentableBy H) :
    SmoothOfRelativeDimension d H.hom := by
  refine smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor d
    ?_ (e.ofIso (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d))
  intro n hn
  obtain ⟨D, ⟨eD⟩⟩ := hrep n hn
  exact (eD.ofIso (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f n)).isRepresentable

/-- Every degree-`d` Hilbert representative of a smooth proper curve with geometrically
connected fibres is geometrically integral if the lower-degree Hilbert functors are
representable. -/
theorem geometricallyIntegral_of_representableBy_hilbertFunctor [GeometricallyConnected f]
    (d : ℕ) (hrep : ∀ n < d, (hilbertFunctor f n).IsRepresentable)
    {H : Over S} (e : (hilbertFunctor f d).RepresentableBy H) :
    GeometricallyIntegral H.hom := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : GeometricallyIntegral f := Smooth.geometricallyIntegral f
  induction d generalizing H with
  | zero =>
    have := isIso_hom_of_representableBy_zero e
    exact geometricallyIntegral_of_isIso _
  | succ d ih =>
    obtain ⟨D, ⟨eD⟩⟩ := hrep d (Nat.lt_succ_self d)
    have := ih (fun n hn ↦ hrep n (Nat.lt_succ_of_lt hn)) eD
    have hD := smoothOfRelativeDimension_of_representableBy_hilbertFunctor f d
      (fun n hn ↦ hrep n (Nat.lt_succ_of_lt hn)) eD
    have : Smooth D.hom := hD.smooth
    let a := hilbertAddition f eD e
    have : GeometricallyIrreducible (a.left ≫ H.hom) := by
      rw [hilbertAddition_left_comp_hom]
      exact GeometricallyIrreducible.comp _ _
    have := smoothOfRelativeDimension_of_representableBy_hilbertFunctor f (d + 1) hrep e
    have : Smooth H.hom := SmoothOfRelativeDimension.smooth (d + 1) H.hom
    have : GeometricallyIrreducible H.hom :=
      GeometricallyIrreducible.of_comp_of_surjective a.left H.hom
    exact .of_geometricallyReduced_of_geometricallyIrreducible _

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

/-- Every degree of the Hilbert functor of a smooth proper geometrically connected curve
over a field has a smooth geometrically integral representative of the corresponding dimension. -/
theorem exists_smoothOfRelativeDimension_geometricallyIntegral_hilbertFunctor_representative
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g] (d : ℕ) :
    ∃ H : Over (Spec (.of k)), Nonempty ((hilbertFunctor g d).RepresentableBy H) ∧
      SmoothOfRelativeDimension d H.hom ∧ GeometricallyIntegral H.hom := by
  let := isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
  exact ⟨(hilbertFunctor g d).reprX, ⟨Functor.representableBy _⟩,
    smoothOfRelativeDimension_reprX_hilbertFunctor_of_isProper g d,
    geometricallyIntegral_reprX_hilbertFunctor_of_isProper g d⟩

end TauCeti.AlgebraicGeometry.Hilbert
