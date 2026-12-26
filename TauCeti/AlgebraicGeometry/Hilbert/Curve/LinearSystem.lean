/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Hilbert.Curve.RelativeDivisor
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.CompleteLinearSystem.RelativeDivisor
public import TauCeti.AlgebraicGeometry.LineBundle.CompleteLinearSystem.Field
public import TauCeti.AlgebraicGeometry.LineBundle.CompleteLinearSystem.SectionBundle
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral

/-!
# Complete linear systems in the Hilbert scheme of a curve

For a smooth proper geometrically connected curve over a field, the complete linear system of an
invertible sheaf maps to the Hilbert scheme of effective divisors of its degree
(`InvertibleSheaf.completeLinearSystemHilbertHom`). The Hilbert functor's representing
equivalence sends this morphism to the family of divisors cut out by tautological evaluation.
The universal ideal pulls back to the zero ideal of that evaluation.

## References

* S. L. Kleiman, *The Picard scheme*, proof of Theorem 3.13 and Exercise 3.14.
* A. Delaval, J. Xu and S. Xu, [Jacobian Challenge: Hilbert charts][HilbertChart].

[HilbertChart]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Picard/HilbertChart.lean
-/

public noncomputable section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open Scheme.Modules FiniteLocallyFreeSheaf ProjectiveBundles

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
local notation "S" => Spec (CommRingCat.of k)

local notation "f" => X ↘ Spec (CommRingCat.of k)

namespace InvertibleSheaf

variable [IsProper (X ↘ Spec (.of k))] (L : InvertibleSheaf X)
variable (d : ℕ) (hdeg : L.eulerDegree k = (d : ℤ))

local notation "E" => sectionBundle (k := k) L
local notation "Eᵛ" => ObjectProperty.FullSubcategory.obj (FiniteLocallyFreeSheaf.dual E)
local notation "π" => projectiveBundle.projection S Eᵛ
local notation "e₀" => eqToIso (L.sectionBundle_obj (k := k))

variable [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
variable [GeometricallyConnected (X ↘ Spec (.of k))]

local instance (d : ℕ) : (hilbertFunctor f d).IsRepresentable :=
  Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper f d

local notation "H₀" => Functor.reprX (hilbertFunctor f d)
local notation "R" => relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f d

/-- An invertible sheaf of degree `d` on a proper smooth geometrically connected curve gives a
morphism from the lines of its section bundle to the Hilbert scheme of degree-`d` divisors. -/
def completeLinearSystemHilbertHom (hdeg : L.eulerDegree k = (d : ℤ)) : Over.mk π ⟶ H₀ :=
  completeLinearSystemDivisorClassifyingHom E f L e₀ d (H := H₀) R
    (fun _ ↦ inferInstance) (L.completeLinearSystemSectionMap_ne_zero_of_field f E e₀)
    (fun s ↦ (L.eulerDegree_fiber_eq_of_field (π s)).trans hdeg)

/-- Under the Hilbert functor's representing equivalence, the Hilbert morphism classifies the
family associated with the divisor cut out by the complete linear system. -/
@[simp↓]
theorem homEquiv_completeLinearSystemHilbertHom :
    (hilbertFunctor f d).representableBy.homEquiv (completeLinearSystemHilbertHom L d hdeg) =
      (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d).inv.app _
        (relativeEffectiveCartierDegreeOfCompleteLinearSystem E f L e₀ d
          (fun _ ↦ inferInstance)
          (L.completeLinearSystemSectionMap_ne_zero_of_field f E e₀)
          (fun s ↦ (L.eulerDegree_fiber_eq_of_field (π s)).trans hdeg)) := by
  rw [← homEquiv_completeLinearSystemDivisorClassifyingHom E f L e₀ d (H := H₀) R,
    relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert_homEquiv,
    Iso.hom_inv_id_app_apply, completeLinearSystemHilbertHom]

/-- The family classified by the complete linear system has ideal equal to the tautological
evaluation ideal, in the factor order of the Hilbert functor. -/
theorem universalIdeal_comap_completeLinearSystemHilbertHom :
    ((R).universalIdeal (relativeEffectiveCartierDegreeIdealInclusion f d)).comap
      ((Over.pullback f).map (completeLinearSystemHilbertHom L d hdeg)).left =
      (completeLinearSystemZeroIdealSheaf E f L e₀).comap (Iso.hom (pullbackSymmetry π f)) := by
  rw [completeLinearSystemHilbertHom]
  exact universalIdeal_comap_completeLinearSystemDivisorClassifyingHom E f L e₀ d
    (H := H₀) R _ _ _

end InvertibleSheaf

end TauCeti.AlgebraicGeometry
