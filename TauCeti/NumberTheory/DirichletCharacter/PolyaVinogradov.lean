/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.RingTheory.Radical.NatInt
public import TauCeti.NumberTheory.DirichletCharacter.IntervalSum

import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant.Basic
import TauCeti.NumberTheory.ArithmeticFunction.Zeta
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.InducedSum
import TauCeti.NumberTheory.DirichletCharacter.PartialSum

/-!
# The Pólya–Vinogradov inequality

Primitive nonprincipal complex Dirichlet characters have interval sums bounded uniformly in the
length of the interval. The same estimate holds on progressions with invertible step.

We use discrete Fourier inversion and the primitive-character Gauss-sum formula from Mathlib,
then bound the resulting geometric sums by the chord inequality and a harmonic sum. This is the
classical Fourier proof; see Montgomery and Vaughan, *Multiplicative Number Theory I: Classical
Theory*, Chapter 9, Theorem 9.18.

Imprimitive characters are handled by sieving the partial sums to the integers prime to a fixed
`m`, at the cost of a factor `2 ^ ω m`
(`DirichletCharacter.norm_sum_Icc_filter_coprime_le_two_pow_mul`). A character induced from a
primitive nonprincipal character `χ` modulo `N` to the level `M` agrees with `χ` on the `n` prime
to `M / N` and vanishes elsewhere, so its partial sums are at most
`2 ^ ω (M / N) * √N * (1 + log N)` (`DirichletCharacter.norm_sum_Icc_changeLevel_le`).
Every character is induced from its primitive character, and `2 ^ ω m ≤ 2 * √m`, so the partial
sums of an arbitrary nonprincipal complex Dirichlet character modulo `N` are at most
`2 * √N * (1 + log N)` (`DirichletCharacter.norm_sum_Icc_le_of_ne_one`).

The same Fourier expansion, with each geometric sum of length `H` at the frequency `b` bounded by
`min (H, 1 / sin (π b / N))` instead, gives the classical explicit form for the interval sums
`S_χ(M, H) = ∑_{M < n ≤ M + H} χ n` of `DirichletCharacter.intervalSum`
(`DirichletCharacter.norm_intervalSum_le_inv_sqrt_mul_sum_min`). Bounding the cosecant sum by
comparison with `∫ 1 / sin` (`Real.sum_inv_sin_pi_mul_div_lt`) yields
`‖S_χ(M, H)‖ < (2 / π) √N log (4N / π)` for primitive nonprincipal `χ`
(`DirichletCharacter.norm_intervalSum_lt_two_div_pi_mul_sqrt_mul_log`), hence
`‖S_χ(M, H)‖ < √N log N` (`DirichletCharacter.norm_intervalSum_lt_sqrt_mul_log`), and,
through the reduction to the conductor, a bound for the maximal interval sum of every nonprincipal
character (`DirichletCharacter.maxIntervalSum_lt_pow_mul`). This follows C. Pomerance, *Remarks on
the Pólya–Vinogradov inequality*, Integers 11 (2011), displays (4)–(10).
-/

public section

open Finset ZMod UniqueFactorizationMonoid
open scoped Real

namespace DirichletCharacter

open scoped ArithmeticFunction.omega

variable {N : ℕ} [NeZero N]

private lemma norm_interval_sum_le_fourier (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hχ₀ : χ ≠ 1) (a : ZMod N) (H : ℕ) :
    ‖∑ j ∈ range H, χ (a + (j : ZMod N))‖ ≤
      (Real.sqrt N / N) * ∑ k ∈ univ.erase (0 : ZMod N),
        ‖∑ j ∈ range H, stdAddChar (k * (a + (j : ZMod N)))‖ := by
  have hz : 𝓕 (χ : ZMod N → ℂ) 0 = 0 := by
    rw [dft_apply_zero]
    exact MulChar.sum_eq_zero_of_ne_one hχ₀
  have hi (x : ZMod N) : χ x = (N : ℂ)⁻¹ *
      ∑ k ∈ univ.erase (0 : ZMod N), stdAddChar (k * x) * 𝓕 χ k := by
    have h := congr_fun ((dft (N := N) (E := ℂ)).symm_apply_apply χ) x
    rw [invDFT_apply] at h
    rw [← h, smul_eq_mul, ← sum_erase_add _ _ (mem_univ (0 : ZMod N))]
    simp only [hz, mul_zero, add_zero, smul_eq_mul]
  have heq : ∑ j ∈ range H, χ (a + (j : ZMod N)) = (N : ℂ)⁻¹ *
      ∑ k ∈ univ.erase (0 : ZMod N),
        (∑ j ∈ range H, stdAddChar (k * (a + (j : ZMod N)))) * 𝓕 χ k := by
    simp_rw [hi, ← mul_sum]
    rw [sum_comm]
    simp_rw [sum_mul]
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ k ∈ univ.erase (0 : ZMod N),
        (∑ j ∈ range H, stdAddChar (k * (a + (j : ZMod N)))) * 𝓕 χ k‖
      ≤ (N : ℝ)⁻¹ * ∑ k ∈ univ.erase (0 : ZMod N),
          ‖∑ j ∈ range H, stdAddChar (k * (a + (j : ZMod N)))‖ * Real.sqrt N := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul, hχ.fourierTransform_eq_inv_mul_gaussSum, norm_mul,
          χ.norm_gaussSum_stdAddChar hχ]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (Real.sqrt_nonneg _) (χ⁻¹.norm_le_one (-k)))
          (norm_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

/-- **Pólya–Vinogradov inequality** for intervals of arbitrary length and starting residue.
The character may be any primitive nonprincipal complex Dirichlet character. -/
theorem norm_sum_range_add_le (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (hχ₀ : χ ≠ 1) (a : ZMod N) (H : ℕ) :
    ‖∑ j ∈ range H, χ (a + (j : ZMod N))‖ ≤ Real.sqrt N * (1 + Real.log N) := by
  calc
    _ ≤ (Real.sqrt N / N) * ∑ k ∈ univ.erase (0 : ZMod N),
        ‖∑ j ∈ range H, stdAddChar (k * (a + (j : ZMod N)))‖ :=
      norm_interval_sum_le_fourier χ hχ hχ₀ a H
    _ ≤ (Real.sqrt N / N) * (N * (1 + Real.log N)) := by
      exact mul_le_mul_of_nonneg_left
        (ZMod.sum_norm_sum_range_stdAddChar_mul_add_le a H) (by positivity)
    _ = _ := by field_simp [NeZero.ne (N : ℝ)]

/-- **Pólya–Vinogradov inequality** for progressions with unit step modulo the conductor. -/
theorem norm_sum_range_add_mul_le (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (hχ₀ : χ ≠ 1) (a : ZMod N) (d : (ZMod N)ˣ) (H : ℕ) :
    ‖∑ j ∈ range H, χ (a + (j : ZMod N) * (d : ZMod N))‖ ≤
      Real.sqrt N * (1 + Real.log N) := by
  have he (j : ℕ) : a + (j : ZMod N) * (d : ZMod N) =
      (d : ZMod N) * ((↑d⁻¹ : ZMod N) * a + j) := by
    rw [mul_add, d.mul_inv_cancel_left]
    ring
  simp_rw [he, map_mul, ← mul_sum, norm_mul, χ.unit_norm_eq_one d, one_mul]
  exact χ.norm_sum_range_add_le hχ hχ₀ _ H

/-- **Pólya–Vinogradov inequality** on an integer interval, including negative endpoints. -/
theorem norm_sum_Ico_le (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (hχ₀ : χ ≠ 1) (a b : ℤ) :
    ‖∑ j ∈ Ico a b, χ (j : ZMod N)‖ ≤ Real.sqrt N * (1 + Real.log N) := by
  rw [Int.Ico_eq_finset_map, sum_map]
  simpa only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
    addLeftEmbedding_apply, Int.cast_add, Int.cast_natCast] using
    χ.norm_sum_range_add_le hχ hχ₀ (a : ZMod N) (b - a).toNat

/-- The **Pólya–Vinogradov inequality** for the partial sums `∑ n ∈ Icc 1 K, χ n` of a primitive
nonprincipal complex Dirichlet character. -/
theorem norm_sum_Icc_le (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (hχ₀ : χ ≠ 1)
    (K : ℕ) : ‖∑ n ∈ Icc 1 K, χ n‖ ≤ Real.sqrt N * (1 + Real.log N) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simpa using χ.norm_sum_range_add_le hχ hχ₀ 1 K

/-- **Pólya–Vinogradov inequality** on the integers prime to `m`: for a primitive nonprincipal
complex Dirichlet character modulo `N`, every partial sum over the `n ≤ K` prime to `m` has norm
at most `2 ^ ω m * √N * (1 + log N)`. -/
theorem norm_sum_Icc_filter_coprime_le (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (hχ₀ : χ ≠ 1) (m K : ℕ) :
    ‖∑ n ∈ Icc 1 K with n.Coprime m, χ n‖ ≤
      2 ^ ω m * (Real.sqrt N * (1 + Real.log N)) :=
  χ.norm_sum_Icc_filter_coprime_le_two_pow_mul (χ.norm_sum_Icc_le hχ hχ₀) m K

/-- **Pólya–Vinogradov inequality for imprimitive characters.** If `χ` is a primitive
nonprincipal complex Dirichlet character modulo `N` and `N ∣ M`, then every partial sum of the
character induced from `χ` at level `M` has norm at most `2 ^ ω (M / N) * √N * (1 + log N)`. -/
theorem norm_sum_Icc_changeLevel_le (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (hχ₀ : χ ≠ 1) {M : ℕ} (h : N ∣ M) (K : ℕ) :
    ‖∑ n ∈ Icc 1 K, changeLevel h χ n‖ ≤
      2 ^ ω (M / N) * (Real.sqrt N * (1 + Real.log N)) := by
  simp_rw [changeLevel_natCast_eq_ite_coprime_div h, ← sum_filter]
  exact χ.norm_sum_Icc_filter_coprime_le hχ hχ₀ (M / N) K

/-- **Pólya–Vinogradov inequality** for an arbitrary nonprincipal complex Dirichlet character
`χ` modulo `N`: every partial sum `∑ n ∈ Icc 1 K, χ n` has norm at most `2 * √N * (1 + log N)`.

The character is induced from its primitive character of conductor `c ∣ N`, so the partial sums
are at most `2 ^ ω (N / c) * √c * (1 + log c)`, and `2 ^ ω (N / c) ≤ 2 * √(N / c)`. -/
theorem norm_sum_Icc_le_of_ne_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (K : ℕ) :
    ‖∑ n ∈ Icc 1 K, χ n‖ ≤ 2 * Real.sqrt N * (1 + Real.log N) := by
  have hc : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have : NeZero χ.conductor := ⟨hc⟩
  have hdvd := χ.conductor_dvd_level
  have hle : χ.conductor ≤ N := Nat.le_of_dvd (NeZero.pos N) hdvd
  have h := χ.primitiveCharacter.norm_sum_Icc_changeLevel_le χ.primitiveCharacter_isPrimitive
    (mt χ.primitiveCharacter_eq_one_iff.mp hχ) hdvd K
  rw [χ.changeLevel_primitiveCharacter] at h
  refine h.trans ?_
  have hω : (2 : ℝ) ^ ω (N / χ.conductor) ≤ 2 * Real.sqrt (N / χ.conductor : ℕ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt zero_le_two)
    exact_mod_cast ArithmeticFunction.two_pow_cardDistinctFactors_le_two_mul_sqrt
      (Nat.div_ne_zero_iff_of_dvd hdvd |>.mpr ⟨NeZero.ne N, hc⟩)
  have hsqrt : Real.sqrt (N / χ.conductor : ℕ) * Real.sqrt χ.conductor = Real.sqrt N := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  have hlog : Real.log χ.conductor ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hc) (by exact_mod_cast hle)
  calc (2 : ℝ) ^ ω (N / χ.conductor) * (Real.sqrt χ.conductor * (1 + Real.log χ.conductor))
      ≤ 2 * Real.sqrt (N / χ.conductor : ℕ) * (Real.sqrt χ.conductor * (1 + Real.log N)) := by
        gcongr
    _ = 2 * Real.sqrt N * (1 + Real.log N) := by rw [← hsqrt]; ring

/-! ### The classical explicit form -/

/-- **Cosecant form of the Pólya–Vinogradov inequality.** For a primitive nonprincipal complex
Dirichlet character `χ` modulo `N`, every interval sum `S_χ(M, H) = ∑_{M < n ≤ M + H} χ n`
satisfies `‖S_χ(M, H)‖ ≤ N^{-1/2} ∑_{b=1}^{N-1} min (H, 1 / sin (π b / N))`. -/
theorem norm_intervalSum_le_inv_sqrt_mul_sum_min (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hχ₀ : χ ≠ 1) (M : ℤ) (H : ℕ) :
    ‖χ.intervalSum M H‖ ≤
      (√N)⁻¹ * ∑ b ∈ Ico 1 N, min (H : ℝ) (Real.sin (π * b / N))⁻¹ := by
  rw [intervalSum_eq_sum_range, ← one_div, ← Real.sqrt_div_self']
  exact (norm_interval_sum_le_fourier χ hχ hχ₀ _ H).trans
    (mul_le_mul_of_nonneg_left (ZMod.sum_norm_sum_range_stdAddChar_mul_add_le_sum_min _ H)
      (by positivity))

/-- **Classical explicit Pólya–Vinogradov inequality.** For a primitive nonprincipal complex
Dirichlet character `χ` modulo `N`, every interval sum satisfies
`‖S_χ(M, H)‖ < (2 / π) √N log (4N / π)`. Since `log (4N / π) = log N + log (4 / π)`, this is
slightly sharper than the classical form `(2 / π) √N (log N + log (4 / π) + π² / (12 N²))`. -/
theorem norm_intervalSum_lt_two_div_pi_mul_sqrt_mul_log (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hχ₀ : χ ≠ 1) (M : ℤ) (H : ℕ) :
    ‖χ.intervalSum M H‖ < 2 / π * √N * Real.log (4 * N / π) := by
  calc
    _ ≤ (√N)⁻¹ * ∑ b ∈ Ico 1 N, min (H : ℝ) (Real.sin (π * b / N))⁻¹ :=
      χ.norm_intervalSum_le_inv_sqrt_mul_sum_min hχ hχ₀ M H
    _ ≤ (√N)⁻¹ * ∑ b ∈ Ico 1 N, (Real.sin (π * b / N))⁻¹ := by
      gcongr with b
      exact min_le_right _ _
    _ < (√N)⁻¹ * ((2 * N / π) * Real.log (4 * N / π)) :=
      mul_lt_mul_of_pos_left (Real.sum_inv_sin_pi_mul_div_lt (NeZero.pos N))
        (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))))
    _ = 2 / π * (N / √N) * Real.log (4 * N / π) := by ring
    _ = _ := by rw [Real.div_sqrt]

/-- The maximal interval sum of a primitive nonprincipal complex Dirichlet character `χ` modulo
`N` satisfies `M_χ < (2 / π) √N log (4N / π)`. -/
theorem maxIntervalSum_lt_two_div_pi_mul_sqrt_mul_log (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hχ₀ : χ ≠ 1) :
    χ.maxIntervalSum < 2 / π * √N * Real.log (4 * N / π) := by
  obtain ⟨M, -, H, -, h⟩ := χ.exists_norm_intervalSum_eq_maxIntervalSum
  exact h ▸ χ.norm_intervalSum_lt_two_div_pi_mul_sqrt_mul_log hχ hχ₀ M H

/-- **Classical explicit Pólya–Vinogradov inequality for nonprincipal characters.** A
nonprincipal complex Dirichlet character `χ` modulo `N` with conductor `c` satisfies
`M_χ < 2 ^ ω(r) (2 / π) √c log (4c / π)`, where `r` is the product of the primes dividing `N`
but not `c`. -/
theorem maxIntervalSum_lt_pow_mul (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    χ.maxIntervalSum < 2 ^ ω (radical N / (radical N).gcd χ.conductor) *
      (2 / π * √χ.conductor * Real.log (4 * χ.conductor / π)) :=
  (χ.maxIntervalSum_le_pow_mul_maxIntervalSum_primitiveCharacter hχ).trans_lt <|
    mul_lt_mul_of_pos_left (χ.primitiveCharacter.maxIntervalSum_lt_two_div_pi_mul_sqrt_mul_log
      χ.primitiveCharacter_isPrimitive (mt χ.primitiveCharacter_eq_one_iff.mp hχ))
      (by positivity)

/-- For a primitive nonprincipal complex Dirichlet character `χ` modulo `N`, every interval sum
satisfies `‖S_χ(M, H)‖ < √N log N`. Every nonprincipal character of prime level is primitive
(`DirichletCharacter.isPrimitive_of_ne_one_of_prime`), so this covers every nonprincipal
character modulo a prime. -/
theorem norm_intervalSum_lt_sqrt_mul_log (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (hχ₀ : χ ≠ 1) (M : ℤ) (H : ℕ) :
    ‖χ.intervalSum M H‖ < √N * Real.log N := by
  have hN : (3 : ℝ) ≤ N := by exact_mod_cast three_le_level_of_ne_one hχ₀
  have hlog : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact Real.exp_one_lt_d9.trans_le (by linarith)
  have hsplit : Real.log (4 * N / π) = Real.log N + Real.log (4 / π) := by
    rw [mul_div_right_comm, Real.log_mul (by positivity) (by positivity), add_comm]
  -- `2 log (4 / π) ≤ 2 (4 / π - 1) < 2 / 3 < (π - 2) log N`.
  have hlog4 : Real.log (4 / π) ≤ 4 / π - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h4 : 4 / π < 4 / 3 := div_lt_div_of_pos_left four_pos three_pos Real.pi_gt_three
  have hπ : 3 * Real.log N < π * Real.log N :=
    mul_lt_mul_of_pos_right Real.pi_gt_three (by linarith)
  have key : 2 / π * (Real.log N + Real.log (4 / π)) ≤ Real.log N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    linarith
  calc
    _ < 2 / π * √N * Real.log (4 * N / π) :=
      χ.norm_intervalSum_lt_two_div_pi_mul_sqrt_mul_log hχ hχ₀ M H
    _ = 2 / π * (Real.log N + Real.log (4 / π)) * √N := by rw [hsplit]; ring
    _ ≤ Real.log N * √N := mul_le_mul_of_nonneg_right key (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

end DirichletCharacter
