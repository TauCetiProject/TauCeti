/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.NormCoeff
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Removing composite norms from smoothed prime-power sums

Grouping by rational norm removes both higher ideal powers and primes of higher residue degree
in a single step. Their total contribution to a bounded weighted sum is at most the field degree
times the rational Chebyshev difference `ψ - θ`. What remains is supported on residue-degree-one
primes, and each retained term costs at most the logarithm of the upper endpoint. This transfers
a lower bound for a smoothed sum to a count of primes in its support interval.
-/

public section

open ArithmeticFunction IsDedekindDomain
open scoped Chebyshev nonZeroDivisors NumberField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- The composite-norm part of a bounded weighted ideal von Mangoldt sum is dominated by the
rational higher-prime-power sum times the field degree. -/
theorem IdealArithmeticFunction.norm_idealSummatory_vonMangoldtTransform_mul_of_not_prime_le
    (f : IdealArithmeticFunction K) {w : ℝ → ℝ}
    (hf : ∀ I : (Ideal (𝓞 K))⁰, IsPrimePow (I : Ideal (𝓞 K)) → ‖f I‖ ≤ 1)
    (hw : ∀ n : ℕ, ¬ n.Prime → |w n| ≤ 1) (y : ℝ) :
    ‖idealSummatory K (fun I ↦ f.vonMangoldtTransform I *
      (if (Ideal.absNorm (I : Ideal (𝓞 K))).Prime then 0 else (w (Ideal.absNorm I.val) : ℂ))) y‖ ≤
      (Module.finrank ℚ K : ℝ) * (ψ y - θ y) := by
  rw [idealSummatory_eq_sum_Icc_normCoeff, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    ← Finset.Icc_add_one_left_eq_Ioc, zero_add, Finset.mul_sum, Finset.sum_filter]
  simp only [normCoeff_fun_mul_comp_absNorm K f.vonMangoldtTransform
    (fun n ↦ if n.Prime then 0 else (w n : ℂ))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  by_cases hn : n.Prime
  · simp [hn]
  · simp only [hn, ite_false, not_false_eq_true, ite_true, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw n hn)).trans
      (f.norm_normCoeff_vonMangoldtTransform_le hf n)

/-- Bound the prime-norm part of the smoothed sum by the count of its supporting degree-one
primes times the log of the upper endpoint. -/
private theorem re_primeNormSum_le_log_mul_primeCount (s : Set ((Ideal (𝓞 K))⁰))
    {w : ℝ → ℝ} {x y : ℝ} (hw : ∀ n : ℕ, |w n| ≤ 1) (hx : ∀ n : ℕ, (n : ℝ) ≤ x → w n = 0) :
    (idealSummatory K (fun I ↦ IdealArithmeticFunction.vonMangoldtTransform
      (s.indicator fun _ ↦ 1) I *
      (if (Ideal.absNorm (I : Ideal (𝓞 K))).Prime then (w (Ideal.absNorm I.val) : ℂ) else 0))
        y).re ≤
      Real.log y * primeCount K {v | ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ∈ s ∧
        x < (Ideal.absNorm v.asIdeal : ℝ) ∧ v ∉ higherDegreePrimes K} y := by
  classical
  let g : IdealArithmeticFunction K := fun I ↦
    IdealArithmeticFunction.vonMangoldtTransform (s.indicator fun _ ↦ 1) I *
      (if (Ideal.absNorm (I : Ideal (𝓞 K))).Prime then (w (Ideal.absNorm I.val) : ℂ) else 0)
  have hg (I : (Ideal (𝓞 K))⁰) (hI : ¬ IsPrimePow (I : Ideal (𝓞 K))) : g I = 0 := by
    simp [g, IdealArithmeticFunction.vonMangoldtTransform_apply,
      IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hI]
  have hg' (A : IdealPrimePower K) (hA : ¬ Prime (A : Ideal (𝓞 K))) : g A.val = 0 := by
    have hn : ¬ (Ideal.absNorm (A : Ideal (𝓞 K))).Prime := fun hn ↦ hA
      (Ideal.prime_of_isPrime (nonZeroDivisors.coe_ne_zero A.val)
        (Ideal.isPrime_of_irreducible_absNorm ((Nat.prime_iff.mp hn).irreducible)))
    simp [g, hn]
  rw [idealSummatory_eq_primePowerSummatory K g (fun A ↦ g A.val) (fun _ ↦ rfl) hg,
    primePowerSummatory_eq_primeSummatory K _ hg', primeSummatory_apply,
    Complex.re_sum]
  refine le_trans ?_ ((primeTheta_le_primeCount_mul_log _ _).trans_eq (mul_comm _ _))
  rw [primeTheta_apply]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  let I : (Ideal (𝓞 K))⁰ := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have hI : Prime (I : Ideal (𝓞 K)) := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  rw [show (IdealPrimePower.ofPrime v).val = I from Subtype.ext (IdealPrimePower.coe_ofPrime v)]
  have hN := two_le_absNorm_asIdeal_real v
  rw [Set.indicator_apply]
  split_ifs with hs
  · obtain ⟨hIs, _, hdeg⟩ := hs
    have hnorm : (Ideal.absNorm I.val).Prime := notMem_higherDegreePrimes_iff_prime_absNorm.mp hdeg
    rw [show g I = (Real.log (Ideal.absNorm I.val) * w (Ideal.absNorm I.val) : ℝ) from by
      dsimp only [g]
      rw [IdealArithmeticFunction.vonMangoldtTransform_apply,
        IdealArithmeticFunction.vonMangoldt_apply_prime hI, ite_eq_left hnorm,
        Set.indicator_of_mem (show I ∈ s from hIs), one_mul, Complex.ofReal_mul],
      Complex.ofReal_re]
    exact mul_le_of_le_one_right (Real.log_nonneg (by linarith)) ((le_abs_self _).trans (hw _))
  · have hgI : g I = 0 := by
      by_cases hIs : I ∈ s
      · by_cases hxy : x < (Ideal.absNorm I.val : ℝ)
        · have hdeg : v ∈ higherDegreePrimes K := not_not.mp fun h ↦ hs ⟨hIs, hxy, h⟩
          exact mul_eq_zero_of_right _
            (ite_eq_right (mem_higherDegreePrimes_iff_not_prime_absNorm.mp hdeg))
        · simp [g, hx _ (le_of_not_gt hxy)]
      · simp [g, IdealArithmeticFunction.vonMangoldtTransform_apply, hIs]
    simp [hgI]

/-- A smoothed ideal von Mangoldt sum over a set of ideals gives a lower bound for the count of
its degree-one primes in `(x, y]`: the sum is at most `log y` times that count plus the
composite-norm error `[K : ℚ] (ψ(y) - θ(y))`. The weight may be signed. -/
theorem re_idealSummatory_indicator_vonMangoldtTransform_mul_le
    (s : Set ((Ideal (𝓞 K))⁰)) {w : ℝ → ℝ} {x y : ℝ}
    (hw : ∀ n : ℕ, |w n| ≤ 1) (hx : ∀ n : ℕ, (n : ℝ) ≤ x → w n = 0) :
    (idealSummatory K (fun I ↦ IdealArithmeticFunction.vonMangoldtTransform
      (s.indicator fun _ ↦ 1) I * (w (Ideal.absNorm (I : Ideal (𝓞 K))) : ℂ)) y).re ≤
      Real.log y * primeCount K {v | ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ∈ s ∧
        x < (Ideal.absNorm v.asIdeal : ℝ) ∧ v ∉ higherDegreePrimes K} y +
      (Module.finrank ℚ K : ℝ) * (ψ y - θ y) := by
  let f : IdealArithmeticFunction K := s.indicator fun _ ↦ 1
  have hf (I : (Ideal (𝓞 K))⁰) : ‖f I‖ ≤ 1 := by
    classical
    by_cases hI : I ∈ s <;> simp [f, hI]
  have herror := f.norm_idealSummatory_vonMangoldtTransform_mul_of_not_prime_le
    (fun I _ ↦ hf I) (fun n _ ↦ hw n) y
  have hprime := re_primeNormSum_le_log_mul_primeCount s (y := y) hw hx
  refine le_trans (b := _ + _) ?_ (add_le_add hprime ((Complex.re_le_norm _).trans herror))
  simp only [idealSummatory_apply, Complex.re_sum, ← Finset.sum_add_distrib, ← Complex.add_re]
  exact le_of_eq (Finset.sum_congr rfl fun I _ ↦ by split <;> simp_all [f])

end TauCeti
