/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint

/-!
# Ideal sheaves from point multiplicities

The ideal attached to codimension-one multiplicities is the finite product of the
corresponding powers of the reduced point-closure ideals. This product also defines
the divisorial part of an ideal, with exponents given by the local colengths.
-/

public section

universe u

namespace TauCeti.AlgebraicGeometry.EffectiveCartierDivisor

open _root_.AlgebraicGeometry Scheme.IdealSheafData _root_.IsLocalRing

variable {X : Scheme.{u}}

/-- The product of the prescribed powers of the reduced ideals of the point closures.
As with any finite product over a type, it is the unit ideal when infinitely many factors
differ from one. -/
noncomputable def idealSheafOfMultiplicities (n : CodimensionOnePoint X → ℕ) : X.IdealSheafData :=
  ∏ᶠ x : CodimensionOnePoint X, vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩ ^ n x

/-- The ideal product can be computed over any finite set containing the nonzero coefficients. -/
theorem idealSheafOfMultiplicities_eq_prod (n : CodimensionOnePoint X → ℕ)
    {s : Finset (CodimensionOnePoint X)} (hn : Function.support n ⊆ s) :
    idealSheafOfMultiplicities n =
      ∏ x ∈ s, vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩ ^ n x := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun x hx ↦ hn ?_
  exact fun hzero ↦ hx (by simp [hzero])

/-- The multiplicity ideal is the product of the powers of the reduced point-closure ideals. -/
theorem idealSheafOfMultiplicities_def (D : CodimensionOnePoint X →₀ ℕ) :
    idealSheafOfMultiplicities D =
      D.prod fun x n ↦ vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩ ^ n :=
  idealSheafOfMultiplicities_eq_prod D fun _ hx ↦ Finsupp.mem_support_iff.mpr hx

/-- A multiplicity supported at one point gives the corresponding power of its ideal. -/
@[simp]
theorem idealSheafOfMultiplicities_single (x : CodimensionOnePoint X) (n : ℕ) :
    idealSheafOfMultiplicities (Finsupp.single x n) =
      vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩ ^ n := by
  rw [idealSheafOfMultiplicities_def]
  exact Finsupp.prod_single_index (pow_zero _)

/-- The product is the unit ideal when all exponents vanish. -/
theorem idealSheafOfMultiplicities_eq_top (n : CodimensionOnePoint X → ℕ)
    (hn : ∀ x, n x = 0) : idealSheafOfMultiplicities n = ⊤ :=
  (finprod_eq_one_of_forall_eq_one fun x ↦ by rw [hn x, pow_zero]).trans one_eq_top

/-- The zero multiplicity function gives the unit ideal. -/
@[simp]
theorem idealSheafOfMultiplicities_zero :
    idealSheafOfMultiplicities (0 : CodimensionOnePoint X → ℕ) = ⊤ :=
  idealSheafOfMultiplicities_eq_top _ fun _ ↦ rfl

/-- Adding multiplicity functions multiplies the corresponding products of point ideal powers. -/
@[simp]
theorem idealSheafOfMultiplicities_add (D E : CodimensionOnePoint X →₀ ℕ) :
    idealSheafOfMultiplicities ((D : CodimensionOnePoint X → ℕ) + (E : CodimensionOnePoint X → ℕ)) =
      idealSheafOfMultiplicities D * idealSheafOfMultiplicities E := by
  rw [← Finsupp.coe_add]
  simp only [idealSheafOfMultiplicities_def]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- The stalk of the multiplicity ideal is the product of the corresponding stalk powers. -/
theorem stalkIdeal_idealSheafOfMultiplicities (D : CodimensionOnePoint X →₀ ℕ)
    (x : X) :
    (idealSheafOfMultiplicities D).stalkIdeal x =
      ∏ y ∈ D.support,
        (vanishingIdeal ⟨closure {(y : X)}, isClosed_closure⟩).stalkIdeal x ^ D y := by
  rw [idealSheafOfMultiplicities_def, Finsupp.prod, stalkIdeal_prod]
  simp only [stalkIdeal_pow]

/-- The multiplicity ideal has unit stalk at a point with no supported generization. -/
theorem stalkIdeal_idealSheafOfMultiplicities_eq_top (D : CodimensionOnePoint X →₀ ℕ)
    {x : X} (hx : ∀ y ∈ D.support, ¬ (y : X) ⤳ x) :
    (idealSheafOfMultiplicities D).stalkIdeal x = ⊤ := by
  rw [stalkIdeal_idealSheafOfMultiplicities, ← Ideal.one_eq_top]
  apply Finset.prod_eq_one
  intro y hy
  rw [stalkIdeal_vanishingIdeal_closure_singleton_of_not_specializes (hx y hy),
    Ideal.top_pow, Ideal.one_eq_top]

/-- At a codimension-one point, the constructed ideal is the power of the maximal ideal
given by the prescribed multiplicity. -/
theorem stalkIdeal_idealSheafOfMultiplicities_apply (n : CodimensionOnePoint X → ℕ)
    (hn : (Function.support n).Finite)
    (x : CodimensionOnePoint X) :
    (idealSheafOfMultiplicities n).stalkIdeal x =
      maximalIdeal (X.presheaf.stalk (x : X)) ^ n x := by
  classical
  rw [idealSheafOfMultiplicities_eq_prod n (s := insert x hn.toFinset)
      (fun y hy ↦ Finset.mem_insert_of_mem (hn.mem_toFinset.mpr hy)),
    stalkIdeal_prod, Finset.prod_eq_single_of_mem x (Finset.mem_insert_self _ _),
    stalkIdeal_pow, stalkIdeal_vanishingIdeal_closure_singleton_self]
  intro y _ hy
  rw [stalkIdeal_pow, stalkIdeal_vanishingIdeal_closure_singleton_of_not_specializes
    (mt CodimensionOnePoint.eq_of_specializes hy), Ideal.top_pow, Ideal.one_eq_top]

/-- The ideal product is effective Cartier when the point-closure ideals at the nonzero
coefficients are effective Cartier. -/
theorem isEffectiveCartier_idealSheafOfMultiplicities (n : CodimensionOnePoint X → ℕ)
    (hn : ∀ x ∈ Function.support n,
      (vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩).IsEffectiveCartier) :
    (idealSheafOfMultiplicities n).IsEffectiveCartier := by
  refine finprod_induction _ (by simp) (fun _ _ ↦ isEffectiveCartier_mul) fun x ↦ ?_
  by_cases hx : n x = 0
  · simp [hx]
  · exact isEffectiveCartier_pow (hn x hx) (n x)

end TauCeti.AlgebraicGeometry.EffectiveCartierDivisor
