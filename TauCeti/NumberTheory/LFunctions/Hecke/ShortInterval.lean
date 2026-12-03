/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.ShortInterval
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta.Basic

/-!
# Degree-one primes in a ray class

A lower bound for a smoothed von Mangoldt sum over a ray class gives a lower bound for the
number of its degree-one primes in the same interval. The error for discarding higher powers
and higher residue degrees is independent of the ray class and the modulus.
-/

public section

open IsDedekindDomain
open scoped NumberField nonZeroDivisors

namespace TauCeti.LFunctions

open GlobalNumberFields

/-- Extract degree-one primes in `(x, y]` in the ray class `c` from its smoothed von Mangoldt sum.
The weight is bounded by one in absolute value and vanishes at norms at most `x`; the sum includes
norms equal to `y`. For `y > 1`, the discarded weight is at most `2 [K : ℚ] √y log y`. -/
theorem re_idealSummatory_rayClassCoeff_div_log_sub_le_primeCount {K : Type*} [Field K]
    [NumberField K] {𝔪 : Modulus K} (c : RayClassGroup 𝔪) {w : ℝ → ℝ} {x y : ℝ}
    (hw : ∀ n : ℕ, |w n| ≤ 1) (hx : ∀ n : ℕ, (n : ℝ) ≤ x → w n = 0) :
    (idealSummatory K (fun I ↦ (rayClassCoeff 𝔪 c).vonMangoldtTransform I *
      (w (Ideal.absNorm (I : Ideal (𝓞 K))) : ℂ)) y).re / Real.log y -
      2 * (Module.finrank ℚ K : ℝ) * √y ≤
      primeCount K {v | x < (Ideal.absNorm v.asIdeal : ℝ) ∧ v ∉ higherDegreePrimes K ∧
        ∃ hv : 𝔪.IsCoprimeTo v.asIdeal,
          idealClass 𝔪 ⟨v.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr hv⟩ = c} y := by
  rcases lt_trichotomy y 1 with hy | rfl | hy
  · simp only [idealSummatory_apply, idealsLE_eq_empty_of_lt_one hy, Finset.sum_empty,
      Complex.zero_re, zero_div, zero_sub]
    exact (neg_nonpos.mpr (by positivity)).trans (primeCount_nonneg _ _)
  · simp only [Real.log_one, div_zero, zero_sub]
    exact (neg_nonpos.mpr (by positivity)).trans (primeCount_nonneg _ _)
  let s : Set ((Ideal (𝓞 K))⁰) := {I | ∃ hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K)),
    idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI⟩ = c}
  have hs : s.indicator (fun _ ↦ (1 : ℂ)) = rayClassCoeff 𝔪 c := by
    funext I
    classical
    simp [rayClassCoeff_apply, s, Set.indicator_apply]
  have h := re_idealSummatory_indicator_vonMangoldtTransform_mul_le s (y := y) hw hx
  rw [hs] at h
  have hset : {v : HeightOneSpectrum (𝓞 K) |
      ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ∈ s ∧
        x < (Ideal.absNorm v.asIdeal : ℝ) ∧ v ∉ higherDegreePrimes K} =
      {v | x < (Ideal.absNorm v.asIdeal : ℝ) ∧ v ∉ higherDegreePrimes K ∧
        ∃ hv : 𝔪.IsCoprimeTo v.asIdeal,
          idealClass 𝔪 ⟨v.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr hv⟩ = c} := by
    ext v
    simp only [Set.mem_ofPred_eq, s]
    tauto
  rw [hset] at h
  rw [sub_le_iff_le_add, div_le_iff₀ (Real.log_pos hy)]
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Chebyshev.psi_sub_theta_le hy.le) (Nat.cast_nonneg _))).trans_eq ?_)
  ring

end TauCeti.LFunctions
