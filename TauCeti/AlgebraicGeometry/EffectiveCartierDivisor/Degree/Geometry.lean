/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Smooth
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Separated
public import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced

/-!
# Properness and geometric integrality of the scheme of effective divisors of a curve

Let `f : X ⟶ S` be proper and smooth of relative dimension one. A scheme `Divᵈ` representing the
functor of relative effective Cartier divisors of degree `d` on `X` over `S` is proper over `S`,
provided the divisor functors of all lower degrees are representable as well. It is smooth of
relative dimension `d` under the same hypothesis, by
`smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor` in the
namespace `TauCeti.AlgebraicGeometry`. If the fibres of `f` are geometrically connected, then `Divᵈ`
is also geometrically integral over `S`.
Over a field `k` every degree is representable, through the Hilbert scheme of points
(`TauCeti.AlgebraicGeometry.isRepresentable_relativeEffectiveCartierDegreeSubfunctor`), so the
chosen representing scheme `Divᵈ` is smooth of relative dimension `d` and proper over `k`.

The proofs are inductions on `d`. The base `Div⁰` is `S` itself. Adding the graph of a point is a
finite, flat, finitely presented surjection `Divᵈ ×_S X ⟶ Divᵈ⁺¹`
(`CategoryTheory.Functor.RepresentableBy.effectiveCartierAddition`), and its source is smooth and
proper over `S` by induction. Local finite presentation and universal closedness then descend
from the source to the target, and `Divᵈ⁺¹` is separated as the representing object of a functor
of closed subschemes. Geometric irreducibility passes from the source to the target of a surjection,
and a smooth morphism is geometrically reduced.

## Main results

* `TauCeti.AlgebraicGeometry.isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor`:
  a representing scheme of `Divᵈ` is proper over `S` when `Divⁿ` is representable for every
  `n < d`.
* `geometricallyIntegral_of_representableBy_relativeEffectiveCartierDegreeSubfunctor`, in the same
  namespace: if the fibres of `f` are geometrically connected, a representing scheme of `Divᵈ` is
  geometrically integral over `S` when `Divⁿ` is representable for every `n < d`.
* The instances `isProper_reprX_relativeEffectiveCartierDegreeSubfunctor` and
  `smoothOfRelativeDimension_reprX_relativeEffectiveCartierDegreeSubfunctor`, in the namespace
  `TauCeti.AlgebraicGeometry`: over a field, the chosen representing scheme `Divᵈ` is proper and
  smooth of relative dimension `d`.

## References

* The Stacks Project, Tags 0B9I and 0B9J.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry

section Base

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- **The scheme of effective divisors of a curve is proper.** For `f : X ⟶ S` proper and smooth
of relative dimension one, a scheme representing the relative effective Cartier divisors of degree
`d` is proper over `S`, provided the divisors of every lower degree form a representable functor.
-/
theorem isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor (d : ℕ)
    (hd : ∀ n < d, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.IsRepresentable)
    {H : Over S} (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    IsProper H.hom := by
  induction d generalizing H with
  | zero =>
    have := isIso_hom_of_representableBy_relativeEffectiveCartierDegreeSubfunctor_zero e
    infer_instance
  | succ d ih =>
    have := SmoothOfRelativeDimension.smooth 1 f
    have hd' : ∀ n < d, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.IsRepresentable :=
      fun n hn ↦ hd n (hn.trans d.lt_succ_self)
    have := hd d d.lt_succ_self
    let e₀ := (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.representableBy
    let D := (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.reprX
    have : IsProper D.hom := ih hd' e₀
    have := smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor
      d hd' e₀
    have : Smooth D.hom := SmoothOfRelativeDimension.smooth d D.hom
    -- Point addition `p : Divᵈ ×_S X ⟶ Divᵈ⁺¹` is a finite, flat, finitely presented surjection
    -- whose source is smooth and proper over `S`.
    let p := (e₀.effectiveCartierAddition e).left
    have hp : p ≫ H.hom = pullback.fst D.hom f ≫ D.hom :=
      (Over.w (e₀.effectiveCartierAddition e)).trans (Over.tensorObj_hom D (Over.mk f))
    have : Smooth (p ≫ H.hom) := hp ▸ inferInstance
    have : IsProper (p ≫ H.hom) := hp ▸ inferInstance
    have : LocallyOfFinitePresentation H.hom := .of_comp_isFinite_flat_surjective p H.hom
    have : IsSeparated H.hom :=
      isSeparated_of_representableBy_relativeEffectiveCartierDegreeSubfunctor f (d + 1) e
    exact IsProper.of_comp_surjective p H.hom

/-- **The scheme of effective divisors of a curve is geometrically integral.** For `f : X ⟶ S`
proper and smooth of relative dimension one with geometrically connected fibres, a scheme
representing the relative effective Cartier divisors of degree `d` is geometrically integral over
`S`, provided the divisors of every lower degree form a representable functor. -/
theorem geometricallyIntegral_of_representableBy_relativeEffectiveCartierDegreeSubfunctor
    [GeometricallyConnected f] (d : ℕ)
    (hd : ∀ n < d, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.IsRepresentable)
    {H : Over S} (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    GeometricallyIntegral H.hom := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : GeometricallyIntegral f := Smooth.geometricallyIntegral f
  induction d generalizing H with
  | zero =>
    have := isIso_hom_of_representableBy_relativeEffectiveCartierDegreeSubfunctor_zero e
    exact geometricallyIntegral_of_isIso _
  | succ d ih =>
    have hd' : ∀ n < d, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.IsRepresentable :=
      fun n hn ↦ hd n (hn.trans d.lt_succ_self)
    obtain ⟨D, ⟨eD⟩⟩ := hd d d.lt_succ_self
    have := ih hd' eD
    have := smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor
      d hd' eD
    have : Smooth D.hom := SmoothOfRelativeDimension.smooth d D.hom
    have := smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor
      (d + 1) hd e
    have : Smooth H.hom := SmoothOfRelativeDimension.smooth (d + 1) H.hom
    -- Point addition `Divᵈ ×_S X ⟶ Divᵈ⁺¹` is surjective with geometrically irreducible source.
    let a := eD.effectiveCartierAddition e
    have : GeometricallyIrreducible (a.left ≫ H.hom) := by
      simp only [Over.w, Over.tensorObj_hom, Over.mk_hom]
      exact GeometricallyIrreducible.comp _ _
    have : GeometricallyIrreducible H.hom :=
      GeometricallyIrreducible.of_comp_of_surjective a.left H.hom
    exact .of_geometricallyReduced_of_geometricallyIrreducible _

end Base

section Field

variable {k : Type u} [Field k] {C : Scheme.{u}} {g : C ⟶ Spec (.of k)}
  [SmoothOfRelativeDimension 1 g] [IsProper g]

/-- Over a field, the chosen scheme `Divᵈ` of effective divisors of degree `d` on a proper curve
smooth of relative dimension one is proper over `k`. -/
instance isProper_reprX_relativeEffectiveCartierDegreeSubfunctor (d : ℕ) :
    IsProper (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.reprX.hom :=
  isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor d
    (fun _ _ ↦ inferInstance)
    (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.representableBy

/-- Over a field, the chosen scheme `Divᵈ` of effective divisors of degree `d` on a proper curve
smooth of relative dimension one is smooth of relative dimension `d` over `k`. -/
instance smoothOfRelativeDimension_reprX_relativeEffectiveCartierDegreeSubfunctor (d : ℕ) :
    SmoothOfRelativeDimension d
      (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.reprX.hom :=
  smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor d
    (fun _ _ ↦ inferInstance)
    (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.representableBy

end Field

end TauCeti.AlgebraicGeometry
