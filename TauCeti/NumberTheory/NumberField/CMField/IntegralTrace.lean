/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# Integral squared lengths from the relative codifferent

Over an imaginary quadratic base, a sum of squared absolute values over the relative embeddings
is a nonnegative relative trace. For a vector in the codifferent, multiplying this sum by a
natural number in the different makes the trace a rational integer.
-/

public section

open NumberField

namespace NumberField.IsCMField

/-- If a CM field has degree two, each integral element fixed by complex conjugation is
an integer. -/
theorem exists_intCast_eq_of_isIntegral_of_complexConj_eq_self {K : Type*}
    [Field K] [NumberField K] [IsCMField K] {x : K}
    (hK : Module.finrank ℚ K = 2) (hx : IsIntegral ℤ x) (hc : complexConj K x = x) :
    ∃ a : ℤ, (a : K) = x := by
  have hdeg := Module.finrank_mul_finrank ℚ (maximalRealSubfield K) K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K, hK] at hdeg
  have hdeg₁ : Module.finrank ℚ (maximalRealSubfield K) = 1 := by omega
  have hsurj := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdeg₁).2
  obtain ⟨r, hr⟩ := hsurj ⟨x, (complexConj_eq_self_iff K x).mp hc⟩
  have hrx : algebraMap ℚ K r = x := by
    rw [IsScalarTower.algebraMap_apply ℚ (maximalRealSubfield K) K, hr]
    rfl
  subst x
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ)).mp
    ((isIntegral_algebraMap_iff (R := ℤ)).mp hx)
  exact ⟨a, by rw [← ha, ← IsScalarTower.algebraMap_apply ℤ ℚ K]; simp⟩

/-- Multiplying the sum of squared absolute values of a codifferent vector over the embeddings
extending `K → ℂ` by a natural number in the different gives a natural number when `K` is
imaginary quadratic. -/
theorem exists_natCast_eq_mul_sum_norm_sq_of_mem_codifferent {K E : Type*}
    [Field K] [NumberField K] [IsCMField K] [Field E] [NumberField E] [IsCMField E]
    [Algebra K E] [Algebra K ℂ] (hK : Module.finrank ℚ K = 2) {x : E} {N : ℕ}
    (hN : (N : 𝓞 E) ∈ differentIdeal (𝓞 K) (𝓞 E))
    (hx : x ∈ Submodule.traceDual (𝓞 K) K (1 : Submodule (𝓞 E) E)) :
    ∃ a : ℕ, (a : ℝ) = N * ∑ σ : E →ₐ[K] ℂ, ‖σ x‖ ^ 2 := by
  classical
  obtain ⟨y, hy⟩ := Submodule.mem_one.mp
    ((TauCeti.mem_differentIdeal_iff_forall_mem_traceDual (K := K)).mp hN x hx)
  have hy' : algebraMap (𝓞 E) E (ringOfIntegersComplexConj E y) = (N : E) * complexConj E x := by
    simpa [mul_comm] using congrArg (complexConj E) hy
  let z := Algebra.trace K E (x * ((N : E) * complexConj E x))
  have hz : IsIntegral ℤ z := isIntegral_trans z
    (Submodule.mem_traceDual_iff_isIntegral.mp hx _ (Submodule.mem_one.mpr ⟨_, hy'⟩))
  have hσ (σ : E →ₐ[K] ℂ) : σ (x * ((N : E) * complexConj E x)) =
      ((N * ‖σ x‖ ^ 2 : ℝ) : ℂ) := by
    have hc := complexEmbedding_complexConj E σ.toRingHom x
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hc
    simp only [map_mul, map_natCast, hc, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.sq_norm, ← Complex.mul_conj]
    ring
  have hzℂ : algebraMap K ℂ z = ((N * ∑ σ : E →ₐ[K] ℂ, ‖σ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [trace_eq_sum_embeddings, Finset.mul_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ hσ σ
  have hcz : complexConj K z = z := (algebraMap K ℂ).injective (by
    rw [complexEmbedding_complexConj, hzℂ, Complex.conj_ofReal])
  obtain ⟨a, ha⟩ := exists_intCast_eq_of_isIntegral_of_complexConj_eq_self hK hz hcz
  have haℝ := congrArg Complex.re (hzℂ ▸ congrArg (algebraMap K ℂ) ha)
  simp only [map_intCast, Complex.intCast_re, Complex.ofReal_re] at haℝ
  have ha₀ : 0 ≤ a := by
    exact_mod_cast (haℝ.ge.trans' (by positivity : 0 ≤ N * ∑ σ : E →ₐ[K] ℂ, ‖σ x‖ ^ 2))
  have hcast : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha₀
  exact ⟨a.toNat, hcast.trans haℝ⟩

end NumberField.IsCMField
