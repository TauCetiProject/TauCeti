/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Detecting cocharacter weights on points

The weight-m space of a cocharacter is a simultaneous eigenspace for
the action of all units, over a domain with infinitely many units and
on a torsion-free module. No single unit of infinite order is needed.
For example the result applies over an algebraic closure of a finite field.

A faithful action on points therefore allows a test of cocharacters by
their individual weight spaces, as in the labelled Hodge–Tate comparison
of GaloisParametersForLAlgebraicRepresentations §5.2.
-/

public section

open TauCeti TauCeti.Cocharacter

/-- A cocharacter is determined by its points over an extension domain with
infinitely many units. -/
theorem TauCeti.Cocharacter.pointsHom_injective {R H A : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [CommRing A] [IsDomain A] [Infinite Aˣ] [Algebra R A]
    (hA : Function.Injective (algebraMap R A)) :
    Function.Injective (pointsHom (H := H) A (R := R)) := by
  intro l l' h
  ext x : 1
  refine RingHom.laurent_eval₂_family_injective (algebraMap R A) hA id
    (Set.infinite_range_of_injective Function.injective_id) (funext fun u ↦ ?_)
  simpa [pointsHom_apply, BialgHom.mapDomain_apply, laurentEval_eq_eval₂] using
    DFunLike.congr_fun (congrArg WithConv.ofConv (DFunLike.congr_fun h u)) x

namespace BialgHom

open TauCeti.Comodule

variable {R H : Type*} [CommRing R] [Semiring H] [HopfAlgebra R H]
  (V : Type*) [AddCommGroup V] [Module R V] [Comodule R H V]

private theorem unitPowers_injective (R : Type*) [CommRing R] [IsDomain R] [Infinite Rˣ] :
    Function.Injective (fun n : ℤ ↦ fun t : Rˣ ↦ ((t ^ n : Rˣ) : R)) := by
  intro m n h
  have he : (LaurentPolynomial.T m : LaurentPolynomial R) = LaurentPolynomial.T n := by
    apply RingHom.laurent_eval₂_family_injective (RingHom.id R) Function.injective_id id
      (Set.infinite_range_of_injective Function.injective_id)
    simpa only [LaurentPolynomial.eval₂_T, id_eq] using h
  by_contra hne
  have hm := congrArg (fun p : LaurentPolynomial R ↦ p.coeff m) he
  simp [hne] at hm

/-- Joint eigenvectors with eigenvalues t^m on all base points are exactly the
algebraic weight-m vectors. The converse to the pointwise action formula
needs enough units to separate integer exponents. -/
theorem cocharacterWeightSpace_eq_iInf_eigenspace [IsDomain R] [Infinite Rˣ]
    [Module.IsTorsionFree R V] (l : H →ₐc[R] LaurentPolynomial R) (m : ℤ) :
    l.cocharacterWeightSpace V m = ⨅ t : Rˣ,
      (basePointsRepresentation (H := H) V (pointsHom R l t)).eigenspace ((t ^ m : Rˣ) : R) := by
  symm
  refine iInf_eigenspace_eq_of_iSup_eq_top
    (fun t ↦ basePointsRepresentation (H := H) V (pointsHom R l t)) ?_
    (l.iSup_cocharacterWeightSpace_eq_top V) (unitPowers_injective R) m
  exact fun _ ↦ le_iInf fun t x hx ↦ Module.End.mem_eigenspace_iff.mpr
    (l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace t hx)

/-- Containment at each weight is enough to give equality on base points if
the comodule action on those points is faithful. -/
theorem pointsHom_eq_of_cocharacterWeightSpace_le {R H : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]
    (hV : Function.Injective (basePointsRepresentation (R := R) (H := H) V))
    {l l' : H →ₐc[R] LaurentPolynomial R}
    (h : l.cocharacterWeightSpace V ≤ l'.cocharacterWeightSpace V) :
    pointsHom R l = pointsHom R l' := by
  refine MonoidHom.ext fun t ↦ hV ?_
  refine Submodule.hom_ext_of_iSup_eq_top (l.iSup_cocharacterWeightSpace_eq_top V) fun m x hx ↦ ?_
  rw [l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace t hx,
    l'.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace t (h m hx)]

/-- A cocharacter is determined by its weight spaces in a single representation
faithful on base points, over a domain with infinitely many units. -/
theorem eq_of_cocharacterWeightSpace_le [IsDomain R] [Infinite Rˣ]
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]
    (hV : Function.Injective (basePointsRepresentation (R := R) (H := H) V))
    {l l' : H →ₐc[R] LaurentPolynomial R}
    (h : l.cocharacterWeightSpace V ≤ l'.cocharacterWeightSpace V) : l = l' :=
  Cocharacter.pointsHom_injective (A := R) Function.injective_id
    (pointsHom_eq_of_cocharacterWeightSpace_le V hV h)

end BialgHom
