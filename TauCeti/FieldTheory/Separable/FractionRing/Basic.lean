/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Separability over fraction fields

Separability of an extension of fraction fields can be transported to the canonical fraction
rings. This lets results stated for the canonical fraction rings be applied with other models
of the fraction fields. Clearing denominators also realizes any separable element over a
fraction field as a simple root of a polynomial over the original ring.
-/

public section

open Polynomial

/-- Clearing denominators in the minimal polynomial of an element separable over the fraction
field of `B` gives a polynomial over `B` with that element as a simple root. -/
theorem IsSeparable.exists_aeval_eq_zero_aeval_derivative_ne_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L] {y : L} (hy : IsSeparable K y)
    (B : Type*) [CommRing B] [Algebra B K] [IsFractionRing B K] [Algebra B L]
    [IsScalarTower B K L] : ∃ p : B[X], aeval y p = 0 ∧ aeval y p.derivative ≠ 0 := by
  have := (algebraMap B K).domain_nontrivial
  obtain ⟨b, hb, hq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors B) (minpoly K y)
  rw [← algebraMap_smul K b, smul_eq_C_mul] at hq
  have hbL : algebraMap K L (algebraMap B K b) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors B) (minpoly K y),
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval _ _), ?_⟩
  rw [← aeval_map_algebraMap K, ← derivative_map, hq]
  simp [hbL, hy.aeval_derivative_ne_zero (minpoly.aeval K y)]

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace TauCeti

/-- If `L / K` is separable for fraction fields `K` of `A` and `L` of `B`, then the extension
of canonical fraction fields is separable. -/
theorem isSeparable_fractionRing_of_isFractionRing (A B K L : Type*)
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field K] [Field L]
    [Algebra A B] [FaithfulSMul A B] [Algebra A K] [Algebra B L] [Algebra K L] [Algebra A L]
    [IsFractionRing A K] [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]
    [Algebra.IsSeparable K L] : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
  Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv A K).symm.toRingEquiv
    (FractionRing.algEquiv B L).symm.toRingEquiv
    (RingHom.ext fun x ↦ IsFractionRing.algEquiv_commutes (FractionRing.algEquiv A K).symm
      (FractionRing.algEquiv B L).symm x)

end TauCeti
