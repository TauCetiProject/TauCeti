/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Vanishing
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Cohomology
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-!
# Lifting sections from a relative effective Cartier divisor

A section of a line bundle along a Cartier divisor in a proper flat family lifts when
the twist by the ideal of the divisor has vanishing first cohomology on all closed fibres.
For a relative Cartier divisor the same criterion gives lifting after arbitrary affine
base change.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
  TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]

/-- If the first cohomology of `L(-D)` vanishes on every closed fibre, every section of `L`
on the effective Cartier divisor `D` lifts to a global section of `L`. -/
theorem surjective_pullbackSectionsLE_of_vanishing_closedFibers
    (L : InvertibleSheaf X) (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal → Subsingleton (Cohomology
      ((L.tensorProduct hI.toInvertibleSheaf).residueFiber p).obj 1)) :
    Function.Surjective
      (I.subschemeι.pullbackSectionsLE L.obj ⊤ ⊤ I.subschemeι.preimage_top.ge) := by
  have h := ((L.tensorProduct hI.toInvertibleSheaf).cohomology_of_vanishing_closedFibers hL).1
  exact I.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
    ((toFiniteLocallyFree X).obj L) ((hI.subsingleton_cohomology_tensor_sheaf_iff L 1).mp h)

/-- If the first cohomology of `L(-D)` vanishes on every closed fibre and `D` is relative
effective Cartier, every section of the restriction to the pulled-back divisor lifts after
arbitrary affine base change. -/
theorem surjective_pullbackSectionsLE_comap_of_vanishing_closedFibers
    (L : InvertibleSheaf X) (I : X.IdealSheafData)
    (hI : I.IsRelativeEffectiveCartier (X ↘ Spec (.of R)))
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal → Subsingleton (Cohomology
      ((L.tensorProduct hI.isEffectiveCartier.toInvertibleSheaf).residueFiber p).obj 1))
    {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
    {j : Y ⟶ X} (hY : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)) :
    Function.Surjective ((I.comap j).subschemeι.pullbackSectionsLE ((pullback j).obj L).obj
      ⊤ ⊤ (I.comap j).subschemeι.preimage_top.ge) := by
  let M := L.tensorProduct hI.isEffectiveCartier.toInvertibleSheaf
  have h := ((M.cohomology_of_vanishing_closedFibers hL).2.2.2 A Y hY).2
  let hJ := (hI.comap_of_isPullback hY).isEffectiveCartier
  let N := (pullback j).obj L
  let e := pullbackTensorProductIso j L hI.isEffectiveCartier.toInvertibleSheaf ≪≫
    tensorProductCongrRight (L := N) (hI.isEffectiveCartier.pullbackToInvertibleSheafIso hJ)
  let e' := eqToIso (pullback_obj_obj j M).symm ≪≫ (SheafOfModules.isInvertible Y).ι.mapIso e
  have hv := (subsingleton_cohomology_congr e' 1).mp h
  exact (I.comap j).surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
    ((toFiniteLocallyFree Y).obj N) ((hJ.subsingleton_cohomology_tensor_sheaf_iff N 1).mp hv)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
