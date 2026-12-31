/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Detecting cocharacter weights on points

The weight-m space of a cocharacter is a simultaneous eigenspace for
the action of all units, over a domain with infinitely many units and
on a torsion-free module. No single unit of infinite order is needed.
For example the result applies over an algebraic closure of a finite field.

For uniqueness, containment at each weight already implies equality of the actions
over any coefficient algebra. Faithfulness over one extension domain with infinitely
many units then gives equality of cocharacters, even over a finite base field.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

open TauCeti.Comodule

variable {R H : Type*} [CommRing R] [Semiring H] [HopfAlgebra R H]
  (V : Type*) [AddCommGroup V] [Module R V] [Comodule R H V]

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
    (l.iSup_cocharacterWeightSpace_eq_top V) (Units.val_zpow_injective_of_infinite R) m
  exact fun _ ↦ le_iInf fun t x hx ↦ Module.End.mem_eigenspace_iff.mpr
    (l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace t hx)

section ScalarExtension

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]
  {l l' : H →ₐc[R] LaurentPolynomial R}

/-- Containment at every weight implies equality on algebra-valued points
when their action on the scalar extension of the comodule is faithful. -/
theorem pointsHom_eq_of_injective_pointsRepresentation_of_cocharacterWeightSpace_le
    {A : Type*} [CommSemiring A] [Algebra R A]
    (hV : Function.Injective (pointsRepresentation (R := R) (H := H) (A := A) V))
    (h : l.cocharacterWeightSpace V ≤ l'.cocharacterWeightSpace V) :
    pointsHom A l = pointsHom A l' := by
  refine MonoidHom.ext fun u ↦ hV ?_
  rw [pointsRepresentation_apply, pointsRepresentation_apply]
  exact endOfPoint_pointsHom_eq_of_cocharacterWeightSpace_le h u

/-- A cocharacter is determined by its weight spaces if points over an extension
domain with infinitely many units act faithfully. The base field can be finite. -/
theorem eq_of_injective_pointsRepresentation_of_cocharacterWeightSpace_le
    {A : Type*} [CommRing A] [IsDomain A] [Infinite Aˣ]
    [Algebra R A] (hA : Function.Injective (algebraMap R A))
    (hV : Function.Injective (pointsRepresentation (R := R) (H := H) (A := A) V))
    (h : l.cocharacterWeightSpace V ≤ l'.cocharacterWeightSpace V) : l = l' :=
  Cocharacter.pointsHom_injective hA
    (pointsHom_eq_of_injective_pointsRepresentation_of_cocharacterWeightSpace_le V hV h)

end ScalarExtension

/-- Over a domain with infinitely many units it suffices that the base-valued points
act faithfully on the original comodule. -/
theorem eq_of_injective_basePointsRepresentation_of_cocharacterWeightSpace_le
    [IsDomain R] [Infinite Rˣ]
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]
    (hV : Function.Injective (basePointsRepresentation (R := R) (H := H) V))
    {l l' : H →ₐc[R] LaurentPolynomial R}
    (h : l.cocharacterWeightSpace V ≤ l'.cocharacterWeightSpace V) : l = l' := by
  refine eq_of_injective_pointsRepresentation_of_cocharacterWeightSpace_le
    (A := R) V Function.injective_id ?_ h
  intro x y e
  apply hV
  refine LinearMap.ext fun v ↦ ?_
  rw [basePointsRepresentation_apply, basePointsRepresentation_apply,
    ← pointsRepresentation_apply, ← pointsRepresentation_apply, e]

end BialgHom
