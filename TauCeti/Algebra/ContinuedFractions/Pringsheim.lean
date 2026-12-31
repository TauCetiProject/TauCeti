/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.ReductionOfOrder
import Mathlib.Tactic.Positivity

/-!
# Pringsheim's convergence criterion for continued fractions

If `‖bₙ‖ ≥ ‖aₙ‖ + 1` for all `n ≥ 1`, the continued fraction `a₁/(b₁ + a₂/(b₂ + ⋯))`
(`TauCeti.contFrac a b`) converges in every complete normed field, and its convergents have norm
less than `1`. The denominators satisfy `‖Bₙ₊₁‖ - ‖Bₙ‖ ≥ ‖a₁ ⋯ aₙ₊₁‖`, so by the determinant formula
two consecutive convergents differ by at most `1/‖Bₙ‖ - 1/‖Bₙ₊₁‖`, which telescopes. No hypothesis
`aₙ ≠ 0` is needed.

## Main results

* `TauCeti.one_le_norm_dens_contFrac`: the denominators have norm at least `1`.
* `TauCeti.norm_convs_contFrac_sub_le`: `‖Cₙ - Cₘ‖ ≤ 1/‖Bₘ‖ - 1/‖Bₙ‖` for `m ≤ n`.
* `TauCeti.norm_convs_contFrac_lt_one`: the convergents have norm less than `1`.
* `TauCeti.exists_tendsto_convs_contFrac_of_norm_add_one_le`: **Pringsheim's theorem**.

## References

* NIST Digital Library of Mathematical Functions, §1.12(v), 1.12.25.
* The proof is adapted from B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/AlgebraicAnalytic/ContinuedFractions/Convergence.lean`.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti

variable {K : Type*} [NormedField K] {a b : ℕ → K}

/-- If `‖bₙ‖ ≥ ‖aₙ‖ + 1` for `n ≥ 1`, the denominators satisfy `‖Bₙ₊₁‖ - ‖Bₙ‖ ≥ ‖a₁ ⋯ aₙ₊₁‖`. -/
theorem prod_norm_le_norm_dens_contFrac_sub (h : ∀ n, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) (n : ℕ) :
    ∏ j ∈ Icc 1 (n + 1), ‖a j‖ ≤
      ‖(contFrac a b).dens (n + 1)‖ - ‖(contFrac a b).dens n‖ := by
  have hB := contFrac_contsAux_b_recurrence a b
  simp only [contFrac_dens_eq]
  induction n with
  | zero =>
    have h₂ := hB.eq le_rfl
    simp only [Nat.sub_self, GenContFract.zeroth_contAux_eq_one_zero, mul_zero, add_zero,
      GenContFract.first_contAux_eq_h_one, mul_one] at h₂
    have h₁ := h 1 le_rfl
    simp only [zero_add, Icc_self, prod_singleton, h₂, GenContFract.first_contAux_eq_h_one,
      norm_one]
    linarith
  | succ n ih =>
    rw [prod_Icc_succ_top (Nat.le_add_left 1 _), hB.eq (Nat.le_add_left 1 (n + 1)),
      Nat.add_sub_cancel]
    set x := ((contFrac a b).contsAux (n + 1 + 1)).b
    set y := ((contFrac a b).contsAux (n + 1)).b
    have h₁ := norm_sub_le_norm_add (b (n + 1 + 1) * x) (a (n + 1 + 1) * y)
    rw [norm_mul, norm_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (h (n + 1 + 1) (by omega)) (norm_nonneg x)
    have h₃ := mul_le_mul_of_nonneg_right ih (norm_nonneg (a (n + 1 + 1)))
    linarith

/-- If `‖bₙ‖ ≥ ‖aₙ‖ + 1` for `n ≥ 1`, the denominators of `contFrac a b` have norm at least `1`. -/
theorem one_le_norm_dens_contFrac (h : ∀ n, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) (n : ℕ) :
    1 ≤ ‖(contFrac a b).dens n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    linarith [prod_norm_le_norm_dens_contFrac_sub h n,
      prod_nonneg fun j (_ : j ∈ Icc 1 (n + 1)) ↦ norm_nonneg (a j)]

/-- If `‖bₙ‖ ≥ ‖aₙ‖ + 1` for `n ≥ 1`, the convergents `Cₙ = Aₙ/Bₙ` satisfy
`‖Cₙ - Cₘ‖ ≤ 1/‖Bₘ‖ - 1/‖Bₙ‖` for `m ≤ n`. -/
theorem norm_convs_contFrac_sub_le (h : ∀ n, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) {m n : ℕ} (hmn : m ≤ n) :
    ‖(contFrac a b).convs n - (contFrac a b).convs m‖ ≤
      1 / ‖(contFrac a b).dens m‖ - 1 / ‖(contFrac a b).dens n‖ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((contFrac a b).convs n) _).trans ?_
    have h₀ : 0 < ‖(contFrac a b).dens n‖ :=
      zero_lt_one.trans_le (one_le_norm_dens_contFrac h n)
    have h₁ : 0 < ‖(contFrac a b).dens (n + 1)‖ :=
      zero_lt_one.trans_le (one_le_norm_dens_contFrac h (n + 1))
    have hstep : ‖(contFrac a b).convs (n + 1) - (contFrac a b).convs n‖ ≤
        1 / ‖(contFrac a b).dens n‖ - 1 / ‖(contFrac a b).dens (n + 1)‖ := by
      have hdet := contFrac_contsAux_det a b (n + 1)
      rw [← contFrac_nums_eq, ← contFrac_dens_eq, ← contFrac_nums_eq, ← contFrac_dens_eq] at hdet
      rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
        div_sub_div _ _ (norm_pos_iff.1 h₁) (norm_pos_iff.1 h₀), norm_div, norm_mul,
        div_sub_div _ _ h₀.ne' h₁.ne', one_mul, mul_one, norm_sub_rev,
        mul_comm ‖(contFrac a b).dens (n + 1)‖, mul_comm ((contFrac a b).dens (n + 1)),
        mul_comm ((contFrac a b).nums (n + 1)), hdet, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, norm_prod]
      gcongr
      exact prod_norm_le_norm_dens_contFrac_sub h n
    linarith

/-- If `‖bₙ‖ ≥ ‖aₙ‖ + 1` for `n ≥ 1`, the convergents of `contFrac a b` have norm less than `1`. -/
theorem norm_convs_contFrac_lt_one (h : ∀ n, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) (n : ℕ) :
    ‖(contFrac a b).convs n‖ < 1 := by
  have h₀ := norm_convs_contFrac_sub_le h n.zero_le
  have h₁ : 0 < 1 / ‖(contFrac a b).dens n‖ :=
    one_div_pos.2 (zero_lt_one.trans_le (one_le_norm_dens_contFrac h n))
  simp only [GenContFract.zeroth_conv_eq_h, contFrac_h, sub_zero,
    GenContFract.zeroth_den_eq_one, norm_one, div_one] at h₀
  linarith

/-- **Pringsheim's theorem.** If `‖bₙ‖ ≥ ‖aₙ‖ + 1` for `n ≥ 1`, the continued fraction
`contFrac a b` converges in a complete normed field, to a limit `v` with
`‖v - Cₙ‖ ≤ 1/‖Bₙ‖`. -/
theorem exists_tendsto_convs_contFrac_of_norm_add_one_le [CompleteSpace K]
    (h : ∀ n, 1 ≤ n → ‖a n‖ + 1 ≤ ‖b n‖) :
    ∃ v, Tendsto (contFrac a b).convs atTop (𝓝 v) ∧
      ∀ n, ‖v - (contFrac a b).convs n‖ ≤ 1 / ‖(contFrac a b).dens n‖ := by
  set r : ℕ → ℝ := fun n ↦ 1 / ‖(contFrac a b).dens n‖
  have hr₀ (n : ℕ) : 0 ≤ r n := by positivity
  have hanti : Antitone r := antitone_nat_of_succ_le fun n ↦ by
    have := (norm_nonneg _).trans (norm_convs_contFrac_sub_le h n.le_succ)
    exact sub_nonneg.1 this
  have hr := (tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hr₀ n⟩).cauchySeq
  have hc : CauchySeq (contFrac a b).convs := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hr ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    refine (norm_convs_contFrac_sub_le h hn).trans_lt ((le_abs_self _).trans_lt ?_)
    have := hN n hn
    rwa [Real.dist_eq, abs_sub_comm] at this
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, hv, fun m ↦ le_of_tendsto (hv.sub_const _).norm ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (norm_convs_contFrac_sub_le h hn).trans (sub_le_self _ (hr₀ n))

end TauCeti
