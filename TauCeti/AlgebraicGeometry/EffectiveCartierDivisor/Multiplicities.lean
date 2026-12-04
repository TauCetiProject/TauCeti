/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint

/-!
# Ideal sheaves from point multiplicities

The ideal attached to a finite family of codimension-one multiplicities is the
product of the corresponding powers of the reduced point-closure ideals.
-/

public section

universe u

namespace TauCeti.AlgebraicGeometry.EffectiveCartierDivisor

open _root_.AlgebraicGeometry Scheme.IdealSheafData _root_.IsLocalRing

variable {X : Scheme.{u}}

/-- The product of the prescribed powers of the reduced ideals of the point closures. -/
noncomputable def idealSheafOfMultiplicities (D : CodimensionOnePoint X →₀ ℕ) : X.IdealSheafData :=
  D.prod fun x n ↦ vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩ ^ n

/-- The multiplicity ideal is the product of the powers of the reduced point-closure ideals. -/
theorem idealSheafOfMultiplicities_def (D : CodimensionOnePoint X →₀ ℕ) :
    idealSheafOfMultiplicities D =
      D.prod fun x n ↦ vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩ ^ n :=
  (rfl)

/-- A multiplicity supported at one point gives the corresponding power of its ideal. -/
@[simp]
theorem idealSheafOfMultiplicities_single (x : CodimensionOnePoint X) (n : ℕ) :
    idealSheafOfMultiplicities (Finsupp.single x n) =
      vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩ ^ n := by
  rw [idealSheafOfMultiplicities_def]
  exact Finsupp.prod_single_index (pow_zero _)

/-- The zero multiplicity function gives the unit ideal. -/
@[simp]
theorem idealSheafOfMultiplicities_zero :
    idealSheafOfMultiplicities (0 : CodimensionOnePoint X →₀ ℕ) = ⊤ := by
  simp [idealSheafOfMultiplicities]

/-- Adding multiplicity functions multiplies the corresponding products of point ideal powers. -/
@[simp]
theorem idealSheafOfMultiplicities_add (D E : CodimensionOnePoint X →₀ ℕ) :
    idealSheafOfMultiplicities (D + E) =
      idealSheafOfMultiplicities D * idealSheafOfMultiplicities E :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- The stalk of the multiplicity ideal is the product of the corresponding stalk powers. -/
theorem stalkIdeal_idealSheafOfMultiplicities (D : CodimensionOnePoint X →₀ ℕ)
    (x : X) :
    (idealSheafOfMultiplicities D).stalkIdeal x =
      ∏ y ∈ D.support,
        (vanishingIdeal ⟨closure {(y : X)}, isClosed_closure⟩).stalkIdeal x ^ D y := by
  classical
  rw [idealSheafOfMultiplicities, Finsupp.prod]
  induction D.support using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    rw [Finset.prod_insert hy, Finset.prod_insert hy,
      Scheme.IdealSheafData.stalkIdeal_mul, Scheme.IdealSheafData.stalkIdeal_pow, ih]

/-- At a codimension-one point, the constructed ideal is the power of the maximal ideal
given by the prescribed multiplicity. -/
@[simp]
theorem stalkIdeal_idealSheafOfMultiplicities_apply (D : CodimensionOnePoint X →₀ ℕ)
    (x : CodimensionOnePoint X) :
    (idealSheafOfMultiplicities D).stalkIdeal x =
      maximalIdeal (X.presheaf.stalk (x : X)) ^ D x := by
  classical
  rw [stalkIdeal_idealSheafOfMultiplicities]
  calc
    _ = ∏ y ∈ D.support, if y = x then maximalIdeal (X.presheaf.stalk (x : X)) ^ D x
          else 1 := by
      apply Finset.prod_congr rfl
      intro y hy
      by_cases h : y = x
      · subst y
        rw [ite_eq_left rfl, stalkIdeal_vanishingIdeal_closure_singleton_self]
      · rw [ite_eq_right h, stalkIdeal_vanishingIdeal_closure_singleton_of_not_specializes
          (mt CodimensionOnePoint.eq_of_specializes h), Ideal.top_pow,
          Ideal.one_eq_top]
    _ = _ := by
      rw [Finset.prod_ite_eq']
      by_cases hx : x ∈ D.support
      · rw [ite_eq_left hx]
      · rw [ite_eq_right hx, Finsupp.notMem_support_iff.mp hx, pow_zero]

end TauCeti.AlgebraicGeometry.EffectiveCartierDivisor
