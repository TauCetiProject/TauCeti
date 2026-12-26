/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Family
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.ResidueFiber
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Restriction

/-!
# Prescribing line bundle sections along relative effective Cartier divisors

On a smooth proper geometrically connected family of curves over a Noetherian affine base,
sections of a line bundle lift prescribed sections along a relative effective Cartier divisor
if the remaining degree exceeds `2g - 2` on every closed fibre, using that fibre's genus `g`.
Restriction remains surjective after arbitrary affine base change, including base change to a
non-Noetherian ring. On a constant family, genus invariance gives the fixed-curve form.

## References

* R. Hartshorne, *Algebraic Geometry*, IV, Corollary 3.2 and its proof.
* The field case is formalized as `InvertibleSheaf.surjective_tensorRestriction_of_high_degree`
  in `TauCeti.AlgebraicGeometry.LineBundle.Restriction`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open Module (finrank)

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

section SmoothFamily

variable [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
  [GeometricallyConnected (X ↘ Spec (.of R))]

private theorem subsingleton_cohomology_one_residueFiber_cartier_twist
    (L : InvertibleSheaf X) (I : X.IdealSheafData)
    (hI : I.IsRelativeEffectiveCartier (X ↘ Spec (.of R)))
    (p : PrimeSpectrum R)
    (hL : 2 * (finrank p.asIdeal.ResidueField (Cohomology (trivial
      (Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R p.asIdeal.ResidueField))).obj 1) : ℤ) -
      2 < (L.residueFiber p).eulerDegree p.asIdeal.ResidueField -
        (I.subschemeι ≫ X ↘ Spec (.of R)).finrank p) :
    Subsingleton (Cohomology
      ((L.tensorProduct hI.isEffectiveCartier.toInvertibleSheaf).residueFiber p).obj 1) := by
  have := hI.isFinite
  apply subsingleton_cohomology_one_residueFiber_of_high_degree
  rwa [L.eulerDegree_residueFiber_tensorProduct_toInvertibleSheaf I hI p]

variable [IsNoetherianRing R]

/-- Sections lift along a relative Cartier divisor when the remaining degree exceeds the
canonical degree on every closed fibre of a smooth proper family of curves. -/
theorem surjective_pullbackSectionsLE_of_high_degree_on_closedFibers_of_smooth
    (L : InvertibleSheaf X) (I : X.IdealSheafData)
    (hI : I.IsRelativeEffectiveCartier (X ↘ Spec (.of R)))
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank p.asIdeal.ResidueField (Cohomology (trivial
        (Limits.pullback (X ↘ Spec (.of R))
          (Spec.algebraMap R p.asIdeal.ResidueField))).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField -
          (I.subschemeι ≫ X ↘ Spec (.of R)).finrank p) :
    Function.Surjective
      (I.subschemeι.pullbackSectionsLE L.obj ⊤ ⊤ I.subschemeι.preimage_top.ge) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  exact L.surjective_pullbackSectionsLE_of_vanishing_closedFibers I hI.isEffectiveCartier fun p hp ↦
    L.subsingleton_cohomology_one_residueFiber_cartier_twist I hI p (hL p hp)

/-- Under the closed-fibre degree bound on the original family, sections lift along the
pulled-back divisor after every affine base change. The target ring need not be Noetherian
or flat over the original ring. -/
theorem surjective_pullbackSectionsLE_comap_of_high_degree_on_closedFibers_of_smooth
    (L : InvertibleSheaf X) (I : X.IdealSheafData)
    (hI : I.IsRelativeEffectiveCartier (X ↘ Spec (.of R)))
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank p.asIdeal.ResidueField (Cohomology (trivial
        (Limits.pullback (X ↘ Spec (.of R))
          (Spec.algebraMap R p.asIdeal.ResidueField))).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField -
          (I.subschemeι ≫ X ↘ Spec (.of R)).finrank p)
    {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
    {j : Y ⟶ X} (hY : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)) :
    Function.Surjective ((I.comap j).subschemeι.pullbackSectionsLE ((pullback j).obj L).obj
      ⊤ ⊤ (I.comap j).subschemeι.preimage_top.ge) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  exact L.surjective_pullbackSectionsLE_comap_of_vanishing_closedFibers I hI
    (fun p hp ↦ L.subsingleton_cohomology_one_residueFiber_cartier_twist I hI p (hL p hp)) hY

end SmoothFamily

section FixedCurve

variable {k : Type u} [Field k] [Algebra k R] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))] {g : X ⟶ C}

private theorem subsingleton_cohomology_one_residueFiber_cartier_twist_of_curve_baseChange
    (L : InvertibleSheaf X) (I : X.IdealSheafData)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (hI : I.IsRelativeEffectiveCartier (X ↘ Spec (.of R)))
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField -
          (I.subschemeι ≫ X ↘ Spec (.of R)).finrank p) (p : PrimeSpectrum R)
    (hp : p.asIdeal.IsMaximal) :
    Subsingleton (Cohomology
      ((L.tensorProduct hI.isEffectiveCartier.toInvertibleSheaf).residueFiber p).obj 1) := by
  have : IsProper (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of R)) :=
    MorphismProperty.of_isPullback hX inferInstance
  have : GeometricallyConnected (X ↘ Spec (.of R)) :=
    MorphismProperty.of_isPullback hX inferInstance
  apply L.subsingleton_cohomology_one_residueFiber_cartier_twist I hI p
  rw [finrank_cohomology_trivial_residueFiber_eq hX p 1]
  exact hL p hp

variable [IsNoetherianRing R]

/-- On a family obtained by base change from a fixed curve, the interpolation bound can
be written in terms of the fixed curve's genus. -/
theorem surjective_pullbackSectionsLE_of_high_degree_on_closedFibers
    (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (I : X.IdealSheafData) (hI : I.IsRelativeEffectiveCartier (X ↘ Spec (.of R)))
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField -
          (I.subschemeι ≫ X ↘ Spec (.of R)).finrank p) :
    Function.Surjective
      (I.subschemeι.pullbackSectionsLE L.obj ⊤ ⊤ I.subschemeι.preimage_top.ge) := by
  have : IsProper (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : Flat (C ↘ Spec (.of k)) := inferInstance
  have : Flat (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  exact L.surjective_pullbackSectionsLE_of_vanishing_closedFibers I hI.isEffectiveCartier
    (L.subsingleton_cohomology_one_residueFiber_cartier_twist_of_curve_baseChange I hX hI hL)

/-- Interpolation on the base change of a fixed curve remains surjective after each
further affine base change from the original Noetherian ring. -/
theorem surjective_pullbackSectionsLE_comap_of_high_degree_on_closedFibers
    (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (I : X.IdealSheafData) (hI : I.IsRelativeEffectiveCartier (X ↘ Spec (.of R)))
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField -
          (I.subschemeι ≫ X ↘ Spec (.of R)).finrank p)
    {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
    {j : Y ⟶ X} (hY : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)) :
    Function.Surjective ((I.comap j).subschemeι.pullbackSectionsLE ((pullback j).obj L).obj
      ⊤ ⊤ (I.comap j).subschemeι.preimage_top.ge) := by
  have : IsProper (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : Flat (C ↘ Spec (.of k)) := inferInstance
  have : Flat (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  exact L.surjective_pullbackSectionsLE_comap_of_vanishing_closedFibers I hI
    (L.subsingleton_cohomology_one_residueFiber_cartier_twist_of_curve_baseChange I hX hI hL) hY

end FixedCurve

end TauCeti.AlgebraicGeometry.InvertibleSheaf
