/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.QuadraticAlgebra.Basic
import TauCeti.Examples.RingTheory.IntegralOrder.Star
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.FractionalIdeal.Reduction
import TauCeti.RingTheory.Polynomial.Pinch.Normalization
import TauCeti.RingTheory.PruferDomain.Localization
import TauCeti.RingTheory.Subsemiring.SpanSingleton

/-!
# Noninvertible ideals in the cusp and a Gaussian order

In the cusp ring `k[X², X³]` the quotient `X³ / X²` is missing, and in `ℤ[2i]` the quotient
`2i / 2` is missing. Both squares belong to the respective rings. Thus neither domain is
integrally closed, so neither is Prüfer. In each case the numerator and denominator generate
an explicit noninvertible ideal, by `Ideal.not_isUnit_coeIdeal_span_pair_of_pow_dvd_pow`.
-/

namespace TauCeti

section Cusp

open Polynomial

/-- Over any domain `k`, the cusp ring is neither integrally closed nor Prüfer,
and its ideal `(X², X³) = X² k[X]` is not invertible. -/
example (k : Type*) [CommRing k] [IsDomain k] :
    let A := Algebra.adjoin k {(X : k[X]) ^ 2, X ^ 3}
    let a : A := ⟨X ^ 2, Algebra.subset_adjoin (by simp)⟩
    let b : A := ⟨X ^ 3, Algebra.subset_adjoin (by simp)⟩
    let I := Ideal.span {a, b}
    A.val '' (I : Set A) = (Ideal.span {X ^ 2} : Ideal k[X]) ∧
      ¬ IsIntegrallyClosed A ∧ ¬ IsPruferDomain A ∧
      ∀ (S : Submonoid A) (K : Type*) [CommRing K] [Algebra A K] [FaithfulSMul A K],
        ¬ IsUnit (I : FractionalIdeal S K) := by
  intro A a b I
  have hq := isMonicOfDegree_X_pow k 2
  have hpinch : pinch ((X : k[X]) ^ 2) = A := by
    rw [pinch_eq_adjoin hq, ← pow_succ' X 2]
  have hA : ¬ IsIntegrallyClosed A := by
    rw [← hpinch]
    exact not_isIntegrallyClosed_pinch hq.monic (by simp)
  refine ⟨?_, hA, fun _ ↦ hA inferInstance, fun _ _ _ _ _ ↦ ?_⟩
  · -- Every polynomial is a linear combination of 1 and X over the cusp ring.
    have htop : Submodule.span A ({1, X} : Set k[X]) = ⊤ := by
      rw [← hpinch]
      exact span_pinch_pair_one_X_eq_top hq
    -- The image under A.val is the carrier of coeSubmodule, defined by this same map.
    change (IsLocalization.coeSubmodule k[X] (Ideal.span {a, b}) : Set k[X]) = _
    simp only [IsLocalization.coeSubmodule_span, Set.image_pair, Subalgebra.algebraMap_apply, a, b]
    rw [pow_succ X 2, Set.pair_comm, Submodule.span_mul_pair_eq_smul, htop,
      ← Submodule.smul_top_eq_span_singleton]
    simp only [Submodule.coe_pointwise_smul, Submodule.top_coe]
  have hdvd : a ^ 2 ∣ b ^ 2 := by
    refine ⟨a, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, a, b]
    ring
  have h : ¬ a ∣ b := by
    rw [← SubsemiringClass.coe_mem_smul_iff_dvd A]
    simp only [a, b, ← Set.image_smul, smul_eq_mul]
    rw [pow_succ X 2, (mul_right_injective₀ (pow_ne_zero 2 X_ne_zero)).mem_set_image, ← hpinch]
    exact X_notMem_pinch hq.monic (by simp)
  exact Ideal.not_isUnit_coeIdeal_span_pair_of_pow_dvd_pow two_ne_zero hdvd h

end Cusp

section GaussianOrder

open _root_.QuadraticAlgebra IntegralOrder.StarOrderExample

/-- The order `ℤ[2i]` in `ℚ(i)` is neither integrally closed nor Prüfer,
and its ideal `(2, 2i) = 2 ℤ[i]` is not invertible. -/
example :
    let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_of_neg (by norm_num)⟩
    let A := Algebra.adjoin ℤ {(2 * ω : QuadraticAlgebra ℚ (-1) 0)}
    let b : A := ⟨2 * ω, Algebra.subset_adjoin rfl⟩
    let I := Ideal.span {(2 : A), b}
    A.val '' (I : Set A) =
      (2 * ·) '' ↑(Algebra.adjoin ℤ {(ω : QuadraticAlgebra ℚ (-1) 0)}) ∧
      ¬ IsIntegrallyClosed A ∧ ¬ IsPruferDomain A ∧
      ∀ (S : Submonoid A) (K : Type*) [CommRing K] [Algebra A K] [FaithfulSMul A K],
        ¬ IsUnit (I : FractionalIdeal S K) := by
  intro hfield A b I
  have htwo : ((2 : A) : QuadraticAlgebra ℚ (-1) 0) = 2 := by
    rw [← Subalgebra.val_apply, map_ofNat]
  constructor
  · -- Adjoining ω to the order gives the Gaussian integers.
    have hsq : (ω : QuadraticAlgebra ℚ (-1) 0) ^ 2 ∈ Submodule.span A {1, ω} := by
      rw [omega_sq_eq_neg_one_neg_one_zero]
      exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    -- The image under A.val is the carrier of coeSubmodule, defined by this same map.
    change (IsLocalization.coeSubmodule (QuadraticAlgebra ℚ (-1) 0)
      (Ideal.span {(2 : A), b}) : Set (QuadraticAlgebra ℚ (-1) 0)) = _
    simp only [IsLocalization.coeSubmodule_span, Set.image_pair, Subalgebra.algebraMap_apply,
      htwo, b]
    rw [Set.pair_comm, Submodule.span_mul_pair_eq_smul, Submodule.coe_pointwise_smul,
      ← Algebra.toSubmodule_adjoin_singleton_eq_span_one_pair hsq]
    rw [Subalgebra.coe_toSubmodule, ← Subalgebra.coe_restrictScalars ℤ, ← Set.image_smul]
    rw [Algebra.restrictScalars_adjoin, Algebra.adjoin_union, Algebra.adjoin_eq,
      sup_eq_right.mpr adjoin_two_omega_le_adjoin_omega]
    simp only [smul_eq_mul]
  have hdvd : (2 : A) ^ 2 ∣ b ^ 2 := by
    refine ⟨-1, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, b, mul_pow,
      omega_sq_eq_neg_one_neg_one_zero, htwo]
    simp
  have h : ¬ (2 : A) ∣ b := by
    rw [← SubsemiringClass.coe_mem_smul_iff_dvd A, htwo]
    simp only [b, ← Set.image_smul, smul_eq_mul]
    rw [(mul_right_injective₀ two_ne_zero).mem_set_image]
    intro hω
    apply Int.not_even_one
    apply (mk_mem_adjoin_two_omega_iff (m := 0)).mp
    have he : (⟨((0 : ℤ) : ℚ), ((1 : ℤ) : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) = ω := by
      ext <;> simp
    rw [he]
    exact hω
  have hA : ¬ IsIntegrallyClosed A := fun _ ↦
    h ((IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).mp hdvd)
  exact ⟨hA, fun _ ↦ hA inferInstance,
    fun _ _ _ _ _ ↦ Ideal.not_isUnit_coeIdeal_span_pair_of_pow_dvd_pow two_ne_zero hdvd h⟩

end GaussianOrder

end TauCeti
