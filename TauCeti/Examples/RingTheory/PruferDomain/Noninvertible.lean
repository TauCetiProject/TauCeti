/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.RingTheory.IntegralOrder.Star
import TauCeti.RingTheory.FractionalIdeal.Reduction
import TauCeti.RingTheory.Polynomial.Pinch.Normalization
import TauCeti.RingTheory.PruferDomain.Localization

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
    ext z
    rw [Set.mem_image, SetLike.mem_coe, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hp
      refine ⟨(u : k[X]) + (v : k[X]) * X, ?_⟩
      simp only [Subalgebra.val_apply, Subalgebra.coe_add, Subalgebra.coe_mul, a, b]
      ring
    · rintro ⟨p, rfl⟩
      have htop : Submodule.span A ({1, X} : Set k[X]) = ⊤ := by
        rw [← hpinch]
        exact span_pinch_pair_one_X_eq_top hq
      obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp (htop.ge (Submodule.mem_top (x := p)))
      refine ⟨u * a + v * b, Ideal.mem_span_pair.mpr ⟨u, v, rfl⟩, ?_⟩
      rw [← huv]
      simp only [Subalgebra.smul_def, Subalgebra.val_apply, Subalgebra.coe_add,
        Subalgebra.coe_mul, a, b]
      ring
  have hdvd : a ^ 2 ∣ b ^ 2 := by
    refine ⟨a, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, a, b]
    ring
  have h : ¬ a ∣ b := by
    rintro ⟨p, hp⟩
    have heq : (X : k[X]) ^ 2 * X = X ^ 2 * (p : k[X]) := by
      simpa only [Subalgebra.coe_mul, a, b, pow_succ X 2] using congrArg Subtype.val hp
    have hX := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) heq
    apply X_notMem_pinch (monic_X_pow 2) (by simp : 1 < ((X : k[X]) ^ 2).natDegree)
    rw [hpinch, hX]
    exact p.property
  exact Ideal.not_isUnit_coeIdeal_span_pair_of_pow_dvd_pow two_ne_zero hdvd h

end Cusp

section GaussianOrder

open QuadraticAlgebra IntegralOrder.StarOrderExample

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
  · -- In the reverse inclusion, integer coefficients already suffice.
    apply Set.Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hp
      refine ⟨(u : QuadraticAlgebra ℚ (-1) 0) + (v : QuadraticAlgebra ℚ (-1) 0) * ω,
        add_mem (adjoin_two_omega_le_adjoin_omega u.property)
          (mul_mem (adjoin_two_omega_le_adjoin_omega v.property) (Algebra.subset_adjoin rfl)), ?_⟩
      simp only [Subalgebra.val_apply, Subalgebra.coe_add, Subalgebra.coe_mul, htwo, b]
      ring
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨m, k, rfl⟩ := mem_adjoin_omega.mp hz
      refine ⟨m * (2 : A) + k * b, Ideal.mem_span_pair.mpr ⟨m, k, rfl⟩, ?_⟩
      simp only [map_add, map_mul, map_intCast, map_ofNat, Subalgebra.val_apply]
      ext <;> simp [b] <;> ring
  have hdvd : (2 : A) ^ 2 ∣ b ^ 2 := by
    refine ⟨-1, Subtype.ext ?_⟩
    have hi : (ω : QuadraticAlgebra ℚ (-1) 0) ^ 2 = -1 := by
      simp [omega_pow_two_eq_add]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, b, mul_pow, hi, htwo]
    simp
  have h : ¬ (2 : A) ∣ b := by
    rintro ⟨p, hp⟩
    have heq : 2 * ω = 2 * (p : QuadraticAlgebra ℚ (-1) 0) := by
      simpa only [b, Subalgebra.coe_mul, htwo] using congrArg Subtype.val hp
    have hi := mul_left_cancel₀ two_ne_zero heq
    apply Int.not_even_one
    apply (mk_mem_adjoin_two_omega_iff (m := 0)).mp
    have he : (⟨((0 : ℤ) : ℚ), ((1 : ℤ) : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) = ω := by
      ext <;> simp
    rw [he]
    have hpA := p.property
    rwa [← hi] at hpA
  have hA : ¬ IsIntegrallyClosed A := fun _ ↦
    h ((IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).mp hdvd)
  exact ⟨hA, fun _ ↦ hA inferInstance,
    fun _ _ _ _ _ ↦ Ideal.not_isUnit_coeIdeal_span_pair_of_pow_dvd_pow two_ne_zero hdvd h⟩

end GaussianOrder

end TauCeti
