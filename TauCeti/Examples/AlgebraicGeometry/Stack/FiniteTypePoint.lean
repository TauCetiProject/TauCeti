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

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.FieldTheory.IsAlgClosed.InfiniteDegree
import TauCeti.RingTheory.Spectrum.Prime.Finite

/-!
# Finite type points: examples

* The generic point of `Spec ℤ_(p)` is a finite type point which is not closed.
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

/-! ### The generic point of a discrete valuation ring -/

/-- The generic point of `Spec ℤ_(p)` is a finite type point which is not closed. -/
example (p : Ideal ℤ) [p.IsPrime] (hp : p ≠ ⊥) :
    let η := schemeEquivPointSet _ (genericPoint (Spec (.of (Localization.AtPrime p))))
    IsFiniteTypePoint η ∧ ¬ IsClosed {η} :=
  have : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hp _
  ⟨isFiniteTypePoint_schemeEquivPointSet_genericPoint_of_finite_primeSpectrum _,
    not_isClosed_singleton_schemeEquivPointSet_genericPoint (IsDiscreteValuationRing.not_isField _)⟩

/-! ### The generic point of the affine line -/

/-- **The generic point of the affine line over a field is not a finite type point.** -/
theorem not_isFiniteTypePoint_genericPoint_affineLine (k : Type u) [Field k] :
    ¬ IsFiniteTypePoint
      (schemeEquivPointSet _ (genericPoint (Spec (.of (Polynomial k))))) :=
  not_isFiniteTypePoint_schemeEquivPointSet_genericPoint_of_isJacobsonRing
    (Polynomial.not_isField k)

/-! ### Representatives which are not locally of finite type -/

/-- The point of the spectrum of a field is a finite type point. -/
theorem isFiniteTypePoint_Spec_field {k : Type u} [Field k] (x : Spec (.of k)) :
    IsFiniteTypePoint (schemeEquivPointSet (Spec (.of k)) x) :=
  (isFiniteTypePoint_schemeEquivPointSet_iff_isClosed_of_locallyOfFiniteType (𝟙 _)).2
    (isClosed_discrete _)

/-- **The representative of the point of `Spec ℚ` over an algebraic closure is not locally of finite
type**, although the point is a finite type point by `isFiniteTypePoint_Spec_field`. -/
theorem not_locallyOfFiniteType_Spec_algebraicClosure_rat :
    ¬ LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (AlgebraicClosure ℚ)))) := by
  rw [LocallyOfFiniteType.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap]
  intro _
  -- The `2`-adic valuation of `2` is neither `0` nor `1`.
  have h : Rat.padicValuation 2 2 = WithZero.exp (-1) := Rat.padicValuation_self 2
  exact (Rat.padicValuation 2).not_finite_of_isAlgClosed (K := AlgebraicClosure ℚ) (x := 2)
    (by simp) (by simp [h, ← WithZero.exp_zero])
    (finite_of_finite_type_of_isJacobsonRing _ _)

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
