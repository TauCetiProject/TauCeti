/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.DirichletCharacter.IntervalSum
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.Fourier.ZMod.IntervalSum
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.InitialSegment

/-!
# The Frolenkov–Soundararajan inequality for nonprincipal characters

Every interval sum of a nonprincipal complex Dirichlet character `χ` modulo `q`, primitive or not,
satisfies `‖∑_{M < n ≤ M + N} χ n‖ ≤ (1 / (π √2)) √q (log q + 6) + √q`
(`DirichletCharacter.norm_intervalSum_le_frolenkovSoundararajan`). The leading constant is
`1 / (π √2) ≈ 0.2251`. The bound depends only on the level: it avoids the factor `2 ^ ω(r)` lost in
reducing an imprimitive character to its primitive character, where `r` is the product of the primes
dividing `q` but not the conductor of `χ`.

The input about characters is a mean-square bound for the Fourier coefficients over initial
segments, `∑_{a=1}^m ‖𝓕 χ a‖ ^ 2 ≤ q m` (`DirichletCharacter.sum_Icc_norm_sq_dft_le`). The
coefficients of an imprimitive character can exceed `√q`, so this fails pointwise. It holds on
average because `‖𝓕 χ a‖` is unchanged when `a` is multiplied by a unit, which reduces it to
Parseval's identity over all residues; no evaluation of Gauss sums is needed. The interval sums are
then bounded by the general estimate `ZMod.norm_sum_range_add_le_of_sum_norm_sq_dft_le` for
periodic functions.

## References

* D. A. Frolenkov, K. Soundararajan, *A generalization of the Pólya–Vinogradov inequality*,
  Ramanujan J. 31 (2013), 271–279, Theorem 1 and Corollary 1. The inequality is usually
  quoted for large `q`, such as `q ≥ 1000`; here it is proved for every `q ≥ 1`.
-/

public section

open Finset ZMod
open scoped Real

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

/-- The modulus of the Fourier coefficients of a Dirichlet character is invariant under
multiplication of the frequency by units. -/
theorem norm_dft_unit_mul (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) (a : ZMod q) :
    ‖𝓕 (χ : ZMod q → ℂ) (u * a)‖ = ‖𝓕 (χ : ZMod q → ℂ) a‖ := by
  have h := dft_comp_unitMul (χ : ZMod q → ℂ) u⁻¹ a
  simp_rw [map_mul, inv_inv] at h
  rw [← h, dft_const_mul, norm_mul, χ.unit_norm_eq_one, one_mul]

/-- **Mean square of the Fourier coefficients on initial segments.** For every Dirichlet character
`χ` modulo `q`, primitive or not, `∑_{a=1}^m ‖𝓕 χ a‖ ^ 2 ≤ q m`. -/
theorem sum_Icc_norm_sq_dft_le (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ∑ a ∈ Icc 1 m, ‖𝓕 (χ : ZMod q → ℂ) (a : ℕ)‖ ^ 2 ≤ q * m := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hnorm : ∑ j, ‖χ j‖ ^ 2 = q.totient := by
    have h (j : ZMod q) : ‖χ j‖ ^ 2 = if IsUnit j then 1 else 0 := by
      split_ifs with hj
      · rw [← hj.unit_spec, χ.unit_norm_eq_one, one_pow]
      · rw [χ.map_nonunit hj, norm_zero, zero_pow two_ne_zero]
    simp_rw [h, sum_boole, ZMod.card_filter_isUnit]
  have h := totient_mul_sum_Icc_le (G := fun a ↦ ‖𝓕 (χ : ZMod q → ℂ) a‖ ^ 2)
    (fun _ ↦ sq_nonneg _) (fun u a ↦ by rw [χ.norm_dft_unit_mul]) m
  rw [sum_norm_sq_dft, hnorm] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) hφ
  ring

/-- **The Frolenkov–Soundararajan inequality.** Every interval sum of a nonprincipal character `χ`
modulo `q` has norm at most `(1 / (π √2)) √q (log q + 6) + √q`. The character need not be
primitive. -/
theorem norm_intervalSum_le_frolenkovSoundararajan {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ ≤ 1 / (π * √2) * √q * (Real.log q + 6) + √q := by
  rw [intervalSum_eq_sum_range]
  refine norm_sum_range_add_le_of_sum_norm_sq_dft_le χ.norm_le_one
    (MulChar.sum_eq_zero_of_ne_one hχ) (fun m _ ↦ ?_) _ N
  have hneg (a : ZMod q) : ‖𝓕 (χ : ZMod q → ℂ) (-a)‖ = ‖𝓕 (χ : ZMod q → ℂ) a‖ := by
    simpa using χ.norm_dft_unit_mul (-1) a
  simp_rw [hneg, ← two_mul, ← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (χ.sum_Icc_norm_sq_dft_le m) zero_le_two

/-- **The Frolenkov–Soundararajan inequality** for the maximal interval sum of a nonprincipal
character. -/
theorem maxIntervalSum_le_frolenkovSoundararajan {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    χ.maxIntervalSum ≤ 1 / (π * √2) * √q * (Real.log q + 6) + √q :=
  (maxIntervalSum_le_iff hχ).mpr (norm_intervalSum_le_frolenkovSoundararajan hχ)

end DirichletCharacter
