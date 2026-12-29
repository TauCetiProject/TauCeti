/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
public import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic

import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Growth
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Order of the completed Dedekind zeta function

By `toMeromorphicNFOn_mul_completedDedekindZeta_eq_sum`, the entire extension of
`s(s - 1) Λ_K(s)` is a finite sum of the pole-cleared Mellin completions of ideal lattices.
The split Mellin estimates for these lattices bound the entire extension by
`exp (C (1 + ‖s‖) log (2 + ‖s‖))`, the order-one estimate used for Hadamard factorization.
At the positive even integers the archimedean factors give a factorial lower bound.
-/

public section

open NumberField NumberField.mixedEmbedding Set

namespace TauCeti.LFunctions

variable (K : Type*) [Field K] [NumberField K]

/-- The pole-cleared completed Dedekind zeta function satisfies a global
`exp (C (1 + ‖s‖) log (2 + ‖s‖))` bound. -/
theorem exists_norm_toMeromorphicNFOn_mul_completedDedekindZeta_le_exp_mul_log :
    ∃ C > 0, ∀ s : ℂ, ‖toMeromorphicNFOn
      (fun z : ℂ ↦ z * (z - 1) * completedDedekindZeta K z) univ s‖ ≤
        Real.exp (C * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  classical
  obtain ⟨rep, hrep, -⟩ := exists_completedDedekindZeta_eq_sum K
  let hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  choose C hC hb using fun c ↦
    exists_norm_mellinKernelEntireCompletion_le_exp_mul_log hD (idealLattice K (rep c))
  let B : ℝ := ∑ c, C c
  have hB : 0 ≤ B := Finset.sum_nonneg fun c _ ↦ (hC c).le
  have hcard : 0 < (Fintype.card (ClassGroup (𝓞 K)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨B + 2 * Fintype.card (ClassGroup (𝓞 K)),
    add_pos_of_nonneg_of_pos hB (mul_pos two_pos hcard), fun s ↦ ?_⟩
  have hCB (c : ClassGroup (𝓞 K)) : C c ≤ B :=
    Finset.single_le_sum (f := C) (fun i _ ↦ (hC i).le) (Finset.mem_univ c)
  have hsum := norm_sum_mul_le_mul_exp_mul_log (t := Finset.univ) (a := fun _ ↦ (1 : ℂ))
    (fun c _ ↦ hCB c) (fun c _ ↦ hb c s)
  rw [toMeromorphicNFOn_mul_completedDedekindZeta_eq_sum K hD rep hrep, Finset.sum_apply]
  exact (by simpa using hsum : _ ≤ _).trans
    (Real.mul_exp_mul_one_add_mul_log_two_add_le (by positivity) (norm_nonneg s))

/-- The entire extension of `s(s - 1) Λ_K(s)` has growth order at most one. -/
theorem orderLE_toMeromorphicNFOn_mul_completedDedekindZeta :
    OrderLE (toMeromorphicNFOn
      (fun s : ℂ ↦ s * (s - 1) * completedDedekindZeta K s) univ) 1 := by
  obtain ⟨C, -, hC⟩ := exists_norm_toMeromorphicNFOn_mul_completedDedekindZeta_le_exp_mul_log K
  exact orderLE_one_of_norm_le_exp_mul_log hC

open Complex NumberField.InfinitePlace
open scoped _root_.Nat

/-- The entire function obtained from `Λ_K` by cancelling its poles has
at least factorial growth up to a geometric factor at positive even integers. -/
theorem factorial_div_pow_le_norm_toMeromorphicNFOn_mul_completedDedekindZeta (n : ℕ) :
    (n ! : ℝ) / (Real.pi ^ nrRealPlaces K * ((2 * Real.pi) ^ 2) ^ nrComplexPlaces K) ^
      (n + 1) ≤ ‖toMeromorphicNFOn (fun s : ℂ ↦ s * (s - 1) * completedDedekindZeta K s)
        univ (2 * n + 2)‖ := by
  have hs : (1 : ℝ) < 2 * n + 2 := by linarith [n.cast_nonneg (α := ℝ)]
  have hs0 : (2 * n + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
  have hs1 : (2 * n + 2 : ℂ) ≠ 1 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 1)
  have hpoly : 1 ≤ ‖(2 * n + 2 : ℂ) * (2 * n + 2 - 1)‖ := by
    rw [norm_mul]
    apply one_le_mul_of_one_le_of_one_le
    · exact le_trans (by simpa using hs.le) (re_le_norm _)
    · apply le_trans _ (re_le_norm _)
      simp only [sub_re, add_re, mul_re, re_ofNat, natCast_re, im_ofNat, zero_mul,
        sub_zero, one_re]
      linarith [n.cast_nonneg (α := ℝ)]
  have hζ : 1 ≤ ‖dedekindZeta K (2 * n + 2)‖ := by
    have h := sum_absNorm_rpow_neg_le_dedekindZeta_re (K := K) hs {⊤}
    simpa using h.trans (re_le_norm _)
  have hd : 1 ≤ ‖((|discr K| : ℤ) : ℂ) ^ ((2 * n + 2 : ℂ) / 2)‖ := by
    rw [show (2 * n + 2 : ℂ) / 2 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      cpow_natCast, norm_pow, norm_intCast]
    apply one_le_pow₀
    rw [Int.cast_abs, abs_abs]
    exact NumberField.one_le_abs_cast_discr K
  rw [toMeromorphicNFOn_mul_completedDedekindZeta_eq K hs0 hs1,
    completedDedekindZeta_eq_mul_dedekindZeta K (by simpa using hs), norm_mul,
    norm_mul _ (dedekindZeta K _), mul_assoc _ (Gammaℝ _ ^ _), norm_mul _ (_ * _),
    norm_mul (Gammaℝ _ ^ _), norm_pow, norm_pow]
  have hfac : (n ! : ℝ) ≤ (n ! : ℝ) ^ (nrRealPlaces K + nrComplexPlaces K) :=
    le_self_pow₀ (by exact_mod_cast Nat.factorial_pos n)
      (nrRealPlaces_add_nrComplexPlaces_pos K).ne'
  refine (div_le_div_of_nonneg_right hfac (by positivity)).trans
    ((factorial_pow_div_pow_le_norm_Gammaℝ_mul_Gammaℂ _ _ n).trans ?_)
  exact le_trans (le_mul_of_one_le_left (by positivity) hd)
    ((le_mul_of_one_le_right (by positivity) hζ).trans
      (le_mul_of_one_le_left (by positivity) hpoly))

end TauCeti.LFunctions
