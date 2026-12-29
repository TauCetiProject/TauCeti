/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.AlgebraicGeometry.Stack.PointSet.FiniteType

import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic

/-!
# Finite type points: examples

* For a scheme locally of finite type over a field, the finite type points are the closed points.
* The generic point of the spectrum of a discrete valuation ring, for instance of `ℤ_(p)`, is a
  finite type point which is not closed.
* The generic point of the affine line over a field is not a finite type point.
* Being a finite type point is a property of the point and not of each of its representatives. The
  point of `Spec ℚ` is a finite type point, but its representative over an algebraic closure of `ℚ`
  is not locally of finite type. Every morphism `Spec K ⟶ X` to a scheme becomes a representative
  of the same point which is not locally of finite type after composition with
  `Spec K(t) ⟶ Spec K`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.FiniteTypePointExample

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry StackInGroupoids SchPseudofunctor

/-! ### Schemes locally of finite type over a field -/

/-- The finite type points of a scheme locally of finite type over a field are its closed points. -/
theorem isFiniteTypePoint_iff_isClosed_of_locallyOfFiniteType {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {x : X} :
    IsFiniteTypePoint (schemeEquivPointSet X x) ↔ IsClosed {x} :=
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  isFiniteTypePoint_schemeEquivPointSet_iff_isClosed

/-! ### The generic point of a discrete valuation ring -/

/-- The generic point of the spectrum of a domain which is not a field is not closed. -/
theorem not_isClosed_singleton_genericPoint_Spec (R : Type u) [CommRing R] [IsDomain R]
    (hR : ¬ IsField R) : ¬ IsClosed {genericPoint (Spec (.of R))} := by
  rw [genericPoint_eq_bot_of_affine]
  exact fun h ↦ Ring.ne_bot_of_isMaximal_of_not_isField
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 h) hR PrimeSpectrum.asIdeal_bot

section DiscreteValuationRing

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The generic point of the spectrum of a discrete valuation ring is a finite type point. -/
theorem isFiniteTypePoint_genericPoint_of_isDiscreteValuationRing :
    IsFiniteTypePoint (schemeEquivPointSet _ (genericPoint (Spec (.of R)))) := by
  -- The generic point is the complement of the closed point.
  have h : ({⊥} : Set (PrimeSpectrum R)) = {IsLocalRing.closedPoint R}ᶜ := by
    ext q
    refine ⟨?_, fun hq ↦ by_contra fun h ↦ hq (PrimeSpectrum.ext ?_)⟩
    · rintro rfl h
      exact IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal h).symm
    · exact IsLocalRing.eq_maximalIdeal
        (q.isPrime.isMaximal fun h' ↦ h (PrimeSpectrum.ext h'))
  rw [isFiniteTypePoint_schemeEquivPointSet_iff, genericPoint_eq_bot_of_affine]
  exact (h ▸ (IsLocalRing.isClosed_singleton_closedPoint R).isOpen_compl :
    IsOpen ({⊥} : Set (PrimeSpectrum R))).isLocallyClosed

/-- The generic point of the spectrum of a discrete valuation ring is not closed. -/
theorem not_isClosed_genericPoint_of_isDiscreteValuationRing :
    ¬ IsClosed {schemeEquivPointSet _ (genericPoint (Spec (.of R)))} := by
  rw [← coe_schemeHomeomorphPointSet, ← Set.image_singleton, Homeomorph.isClosed_image]
  exact not_isClosed_singleton_genericPoint_Spec R (IsDiscreteValuationRing.not_isField R)

end DiscreteValuationRing

/-- The generic point of `Spec ℤ_(p)` is a finite type point which is not closed. -/
example (p : Ideal ℤ) [p.IsPrime] (hp : p ≠ ⊥) :
    let η := schemeEquivPointSet _ (genericPoint (Spec (.of (Localization.AtPrime p))))
    IsFiniteTypePoint η ∧ ¬ IsClosed {η} :=
  have : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hp _
  ⟨isFiniteTypePoint_genericPoint_of_isDiscreteValuationRing _,
    not_isClosed_genericPoint_of_isDiscreteValuationRing _⟩

/-! ### The generic point of a Jacobson domain -/

/-- The generic point of the spectrum of a Jacobson domain which is not a field is not a finite type
point. -/
theorem not_isFiniteTypePoint_genericPoint_of_isJacobsonRing (R : Type u) [CommRing R] [IsDomain R]
    [IsJacobsonRing R] (hR : ¬ IsField R) :
    ¬ IsFiniteTypePoint (schemeEquivPointSet _ (genericPoint (Spec (.of R)))) := by
  rw [isFiniteTypePoint_schemeEquivPointSet_iff_isClosed]
  exact not_isClosed_singleton_genericPoint_Spec R hR

/-- **The generic point of the affine line over a field is not a finite type point.** -/
theorem not_isFiniteTypePoint_genericPoint_affineLine (k : Type u) [Field k] :
    ¬ IsFiniteTypePoint
      (schemeEquivPointSet _ (genericPoint (Spec (.of (Polynomial k))))) :=
  not_isFiniteTypePoint_genericPoint_of_isJacobsonRing _ (Polynomial.not_isField k)

/-! ### Representatives which are not locally of finite type -/

/-- The point of the spectrum of a field is a finite type point. -/
theorem isFiniteTypePoint_Spec_field {k : Type u} [Field k] (x : Spec (.of k)) :
    IsFiniteTypePoint (schemeEquivPointSet (Spec (.of k)) x) :=
  (isFiniteTypePoint_iff_isClosed_of_locallyOfFiniteType (𝟙 _)).2 (isClosed_discrete _)

/-- An algebraic closure of `ℚ` is not finite over `ℚ`: it contains roots of unity of arbitrarily
large degree. -/
private theorem not_moduleFinite_algebraicClosure_rat :
    ¬ Module.Finite ℚ (AlgebraicClosure ℚ) := by
  intro _
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (Module.finrank ℚ (AlgebraicClosure ℚ) + 2)
  have : NeZero p := ⟨hprime.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) p
  have h := minpoly.natDegree_le (A := ℚ) ζ
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hprime.pos, Polynomial.natDegree_cyclotomic,
    Nat.totient_prime hprime] at h
  omega

/-- **The representative of the point of `Spec ℚ` over an algebraic closure is not locally of finite
type**, although the point is a finite type point by `isFiniteTypePoint_Spec_field`. -/
theorem not_locallyOfFiniteType_Spec_algebraicClosure_rat :
    ¬ LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (AlgebraicClosure ℚ)))) := by
  rw [LocallyOfFiniteType.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap]
  exact fun _ ↦ not_moduleFinite_algebraicClosure_rat (finite_of_finite_type_of_isJacobsonRing _ _)

/-- No representative `Spec K ⟶ X` of a point of a scheme `X` stays locally of finite type after
composition with `Spec K(t) ⟶ Spec K`. So a point all of whose representatives are locally of
finite type does not exist. -/
theorem not_locallyOfFiniteType_Spec_ratFunc_comp {X : Scheme.{u}} {K : Type u} [Field K]
    (f : Spec (.of K) ⟶ X) :
    ¬ LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (RatFunc K))) ≫ f) := by
  intro _
  have h := locallyOfFiniteType_of_comp
    (Spec.map (CommRingCat.ofHom (algebraMap K (RatFunc K)))) f
  rw [LocallyOfFiniteType.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap] at h
  have : Module.Finite K (RatFunc K) := finite_of_finite_type_of_isJacobsonRing _ _
  exact RatFunc.transcendental_X (K := K) (Algebra.IsAlgebraic.isAlgebraic _)

end TauCeti.FiniteTypePointExample
