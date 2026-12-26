/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.Complex.SingularityAnalysis.RingChoose
public import TauCeti.Analysis.Complex.SingularityAnalysis.StandardScaleCoeff
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Asymptotics.Sum.Telescoping
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.RingTheory.Binomial

/-!
# The full expansion of the coefficients of a complex power

The coefficients of `(1 - z) ^ (-α)` admit an expansion in descending powers of `n` with
leading factor `n ^ (α - 1) / Γ(α)` (Flajolet and Sedgewick, *Analytic Combinatorics*,
Theorem VI.1, p. 381, and DLMF 5.11.13). We compare the recurrence of the normalized
coefficients with that of the truncations of the series `E(α, w) = ∑ k, eₖ(α) w ^ k`
at `w = 1/n`, where `eₖ(α) = standardScaleCoeff α k`.

The key formal identity is
`(1 + w) ^ α E(α, w / (1 + w)) = E(α + 1, w) = (1 + α w) E(α, w)`.
It holds for natural numbers by induction, then for all parameters by polynomiality.

Dividing the normalized coefficient by the truncation through degree `N` gives a sequence
with limit `1 / Γ(α)` and increments of order `O(n^(-N-1))`. Telescoping gives the remainder
`O(n^(-N))` before restoring the factor `n ^ (α - 1)`. This uses
`TauCeti.tendsto_ringChoose_add_sub_one_div_cpow` for the limit and
`TauCeti.isBigO_sub_of_tendsto_of_isBigO_succ_sub` for the rate.

The result is available as `TauCeti.hasAsymptoticExpansion_ringChoose_add_sub_one` and with
a real error bound as `TauCeti.isBigO_ringChoose_add_sub_one_sub_sum`.
-/

public section

open Asymptotics Complex Filter Finset
open scoped Topology

namespace TauCeti

section Algebra

variable {K : Type*} [Field K] [CharZero K]

-- Raising the parameter in the left side of the formal identity multiplies it by
-- (1 + w) + α w. Split off the contribution of each summand.
private theorem standardScaleCoeff_transform_succ (α : K) (m : ℕ) :
    (∑ p ∈ antidiagonal (m + 1), standardScaleCoeff (α + 1) p.1 *
      Ring.choose (α + 1 - p.1) p.2) =
    (∑ p ∈ antidiagonal (m + 1), standardScaleCoeff α p.1 * Ring.choose (α - p.1) p.2) +
      (α + 1) * ∑ p ∈ antidiagonal m, standardScaleCoeff α p.1 * Ring.choose (α - p.1) p.2 := by
  let T : K := ∑ p ∈ antidiagonal m, standardScaleCoeff α p.1 * Ring.choose (α - p.1) p.2
  calc
    _ = (∑ p ∈ antidiagonal (m + 1), standardScaleCoeff α p.1 *
        Ring.choose (α + 1 - p.1) p.2) + α * T := by
      rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ (f := fun p ↦
        standardScaleCoeff α p.1 * Ring.choose (α + 1 - p.1) p.2), add_assoc]
      simp only [T, standardScaleCoeff_zero_right, standardScaleCoeff_add_one, Nat.cast_add,
        Nat.cast_one, add_sub_add_right_eq_sub, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    _ = _ := by
      rw [Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ' (f := fun p ↦
        standardScaleCoeff α p.1 * Ring.choose (α - p.1) p.2)]
      simp only [Ring.choose_zero_right, add_sub_right_comm α 1, Ring.choose_succ_succ,
        mul_add, sum_add_distrib, T]
      ring

private theorem sum_standardScaleCoeff_mul_choose_natCast (n m : ℕ) :
    (∑ p ∈ antidiagonal m, standardScaleCoeff (n : K) p.1 *
      Ring.choose ((n : K) - p.1) p.2) = standardScaleCoeff ((n : K) + 1) m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.sum_antidiagonal_succ]
      simp [Ring.choose_zero_succ]
  | succ n ih =>
    rw [Nat.cast_succ]
    cases m with
    | zero => simp
    | succ m =>
      rw [standardScaleCoeff_transform_succ, ih, ih, ← standardScaleCoeff_add_one]

open Polynomial in
/-- The coefficient identity for shifting the argument from `n` to `n + 1` in the
standard scale. The left hand side is the coefficient of `w ^ m` in
`(1 + w) ^ α E(α, w / (1 + w))`, where `E(α, w) = ∑ k, standardScaleCoeff α k * w ^ k`. -/
theorem sum_standardScaleCoeff_mul_choose (α : K) (m : ℕ) :
    (∑ p ∈ antidiagonal m, standardScaleCoeff α p.1 * Ring.choose (α - p.1) p.2) =
      standardScaleCoeff (α + 1) m := by
  choose P _ _ hP using standardScaleCoeff_polynomial (K := K)
  let Q : K[X] := ∑ p ∈ antidiagonal m, P p.1 *
    (C (p.2.factorial : K)⁻¹ * (descPochhammer K p.2).comp (X - (p.1 : K[X])))
  have hQ (x : K) : Q.eval x =
      ∑ p ∈ antidiagonal m, standardScaleCoeff x p.1 * Ring.choose (x - p.1) p.2 := by
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_sub, eval_X,
      eval_natCast, hP, Ring.choose_eq_inv_factorial_mul_eval_descPochhammer]
  have h : Q = (P m).comp (X + 1) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      (Nat.cast_injective (R := K))).mono ?_)
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, hQ, eval_comp, eval_add, eval_X, eval_one]
    rw [sum_standardScaleCoeff_mul_choose_natCast, hP]
  rw [← hQ, h]
  simp [hP]

end Algebra

/-! ### The recurrence of the truncated expansion -/

private noncomputable def scaleSum (α : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ range N, standardScaleCoeff α k * z ^ k

private theorem scaleSum_add_one (α : ℂ) (N : ℕ) (z : ℂ) :
    (1 + α * z) * scaleSum α (N + 1) z - scaleSum (α + 1) (N + 1) z =
      α * standardScaleCoeff α N * z ^ (N + 1) := by
  induction N with
  | zero => simp [scaleSum]
  | succ N ih =>
    unfold scaleSum at *
    rw [sum_range_succ _ (N + 1), sum_range_succ _ (N + 1), standardScaleCoeff_add_one]
    rw [pow_succ _ (N + 1)]
    linear_combination ih

-- Collect the Taylor terms of total degree below N by antidiagonals.
private theorem scaleSum_eq_sum_choose (α : ℂ) (N : ℕ) (z : ℂ) :
    scaleSum (α + 1) N z = ∑ k ∈ range N, standardScaleCoeff α k * z ^ k *
      ∑ j ∈ range (N - k), Ring.choose (α - k) j * z ^ j := by
  let g (k j : ℕ) := standardScaleCoeff α k * z ^ k * (Ring.choose (α - k) j * z ^ j)
  simp_rw [mul_sum]
  rw [← Nat.sum_range_sum_antidiagonal g]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← sum_standardScaleCoeff_mul_choose, sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  dsimp only [g]
  rw [← mem_antidiagonal.mp hp, pow_add]
  ring

private theorem isBigO_scaleSum_shift (α : ℂ) (N : ℕ) :
    (fun z : ℂ ↦ (1 + z) ^ α * scaleSum α N (z / (1 + z)) - scaleSum (α + 1) N z)
      =O[𝓝 0] fun z ↦ z ^ N := by
  have h (k : ℕ) (hk : k ∈ range N) :
      (fun z : ℂ ↦ standardScaleCoeff α k * z ^ k * ((1 + z) ^ (α - k) -
        ∑ j ∈ range (N - k), Ring.choose (α - k) j * z ^ j)) =O[𝓝 0] fun z ↦ z ^ N := by
    refine (((isBigO_refl (fun z : ℂ ↦ z ^ k) (𝓝 0)).const_mul_left
      (standardScaleCoeff α k)).mul (isBigO_one_add_cpow_sub_sum (α - k) (N - k))).congr_right
        fun z ↦ ?_
    rw [← pow_add, Nat.add_sub_of_le (mem_range.mp hk).le]
  refine (IsBigO.fun_sum h).congr' ?_ .rfl
  filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually_ne
    (by simp : (1 : ℂ) + 0 ≠ 0)] with z hz
  simp only [Pi.add_apply, id_eq] at hz
  rw [scaleSum_eq_sum_choose, scaleSum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [cpow_sub _ _ hz, cpow_natCast, div_pow]
  ring

private theorem isBigO_scaleSum_residual (α : ℂ) (N : ℕ) :
    (fun z : ℂ ↦ (1 + z) ^ (-α) * (1 + α * z) * scaleSum α (N + 1) z -
      scaleSum α (N + 1) (z / (1 + z))) =O[𝓝 0] fun z ↦ z ^ (N + 1) := by
  have hb : (fun z : ℂ ↦ (1 + z) ^ (-α)) =O[𝓝 0] fun _ ↦ (1 : ℂ) := by
    simpa using isBigO_one_add_cpow_sub_sum (-α) 0
  have h := (isBigO_const_mul_self (α * standardScaleCoeff α N)
    (fun z : ℂ ↦ z ^ (N + 1)) (𝓝 0)).sub (isBigO_scaleSum_shift α (N + 1))
  refine (hb.mul h).congr' ?_ (Eventually.of_forall fun z ↦ one_mul _)
  filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually_ne
    (by simp : (1 : ℂ) + 0 ≠ 0)] with z hz
  have hp := cpow_ne_zero_iff.mpr (Or.inl hz : 1 + z ≠ 0 ∨ α = 0)
  rw [← scaleSum_add_one, cpow_neg]
  field_simp
  ring

/-! ### Comparison with the normalized coefficients -/

-- Write the comparison as a quotient. Only the truncation, whose limit is 1, appears
-- in the denominator, so this also works when the reciprocal gamma function vanishes.
private theorem isBigO_ringChoose_div_cpow_sub_scaleSum (α : ℂ) (N : ℕ) :
    (fun n : ℕ ↦ Ring.choose (α + n - 1) n / (n : ℂ) ^ (α - 1) -
      (Gamma α)⁻¹ * scaleSum α (N + 1) (n : ℂ)⁻¹) =O[atTop] fun n ↦ ((n : ℝ) ^ N)⁻¹ := by
  let v (n : ℕ) := Ring.choose (α + n - 1) n / (n : ℂ) ^ (α - 1)
  let S (n : ℕ) := scaleSum α (N + 1) (n : ℂ)⁻¹
  have hv : Tendsto v atTop (𝓝 (Gamma α)⁻¹) := tendsto_ringChoose_add_sub_one_div_cpow α
  have hi : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hS : Tendsto S atTop (𝓝 1) := by
    have h : Continuous (scaleSum α (N + 1)) := by unfold scaleSum; fun_prop
    simpa [S, Function.comp_def, scaleSum, sum_range_succ'] using (h.tendsto 0).comp hi
  have hS' : Tendsto (fun n ↦ S (n + 1)) atTop (𝓝 1) := hS.comp (tendsto_add_atTop_nat 1)
  have hq : Tendsto (fun n ↦ v n / S n) atTop (𝓝 (Gamma α)⁻¹) := by
    simpa only [Pi.div_def, div_one] using hv.div hS one_ne_zero
  have hstep : (fun n ↦ v (n + 1) / S (n + 1) - v n / S n) =O[atTop]
      fun n ↦ ((n : ℝ) ^ (N + 1))⁻¹ := by
    have hb := (hq.div hS' one_ne_zero).isBigO_one ℂ
    refine ((hb.mul ((isBigO_scaleSum_residual α N).comp_tendsto hi)).congr' ?_ .rfl).trans_le
      fun n ↦ by simp
    filter_upwards [eventually_ne_atTop 0, hS.eventually_ne one_ne_zero,
      hS'.eventually_ne one_ne_zero] with n hn hs hs'
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have he : (n : ℂ)⁻¹ / (1 + (n : ℂ)⁻¹) = ((n + 1 : ℕ) : ℂ)⁻¹ := by
      rw [Nat.cast_succ, inv_div_left, add_mul, one_mul, inv_mul_cancel₀ hn']
    have hr : v (n + 1) = v n * ((1 + (n : ℂ)⁻¹) ^ (-α) * (1 + α * (n : ℂ)⁻¹)) :=
      ringChoose_div_cpow_succ α hn
    simp only [Function.comp_apply, Pi.div_apply, he, hr]
    rw [div_sub_div _ _ hs' hs, div_div, div_mul_eq_mul_div, mul_comm (S n)]
    simp only [S]
    ring
  have hrate := isBigO_sub_of_tendsto_of_isBigO_succ_sub hq hstep
  refine (hrate.mul (hS.isBigO_one ℝ)).congr' ?_ (Eventually.of_forall fun n ↦ mul_one _)
  filter_upwards [hS.eventually_ne one_ne_zero] with n hn
  rw [sub_mul, div_mul_cancel₀ _ hn]

/-- **The full expansion of the coefficients of a complex power** in the scale
`n ^ (α - 1) n⁻ᵏ`. The coefficient of index `k` is `eₖ(α) / Γ(α)`, where the polynomials
`eₖ` are given by `standardScaleCoeff`. -/
theorem hasAsymptoticExpansion_ringChoose_add_sub_one (α : ℂ) :
    HasAsymptoticExpansion atTop (fun k (n : ℕ) ↦ (n : ℂ) ^ (α - 1) * (n : ℂ)⁻¹ ^ k)
      (fun k ↦ (Gamma α)⁻¹ * standardScaleCoeff α k) (fun n ↦ Ring.choose (α + n - 1) n) := by
  have h : HasAsymptoticExpansion atTop (fun k (n : ℕ) ↦ (n : ℂ)⁻¹ ^ k)
      (fun k ↦ (Gamma α)⁻¹ * standardScaleCoeff α k)
      (fun n ↦ Ring.choose (α + n - 1) n / (n : ℂ) ^ (α - 1)) := by
    refine .of_isBigO fun N ↦ ?_
    -- Dropping the last term costs precisely the order of the error.
    have hN := (isBigO_ringChoose_div_cpow_sub_scaleSum α N).trans_le
      (k := fun n : ℕ ↦ (n : ℂ)⁻¹ ^ N) (fun n ↦ by simp)
    refine (hN.add (isBigO_const_mul_self ((Gamma α)⁻¹ * standardScaleCoeff α N)
      (fun n : ℕ ↦ (n : ℂ)⁻¹ ^ N) atTop)).congr_left fun n ↦ ?_
    rw [scaleSum, sum_range_succ, mul_add, ← mul_assoc]
    rw [sub_add_eq_sub_sub, sub_add_cancel, mul_sum]
    exact congrArg _ (sum_congr rfl fun k _ ↦ by rw [smul_eq_mul]; ring)
  refine (h.smul_left (fun n ↦ (n : ℂ) ^ (α - 1))).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hp : (n : ℂ) ^ (α - 1) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hn))
  rw [smul_eq_mul, mul_div_cancel₀ _ hp]

/-- After `N` terms the remainder for `[zⁿ](1 - z)^(-α)` is `O(n ^ (Re α - 1 - N))`
(Flajolet and Sedgewick, Theorem VI.1). This includes nonpositive integral `α`, where
the expansion is zero and the coefficients eventually vanish. -/
theorem isBigO_ringChoose_add_sub_one_sub_sum (α : ℂ) (N : ℕ) :
    (fun n : ℕ ↦ Ring.choose (α + n - 1) n -
        (n : ℂ) ^ (α - 1) * (Gamma α)⁻¹ *
          ∑ k ∈ range N, standardScaleCoeff α k / (n : ℂ) ^ k)
      =O[atTop] fun n ↦ (n : ℝ) ^ (α.re - 1 - N) := by
  refine (((hasAsymptoticExpansion_ringChoose_add_sub_one α).isBigO N).trans
    (IsBigO.of_bound 1 ?_)).congr_left fun n ↦ ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    simpa [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (α.re - 1 - N))] using
      (norm_pow_mul_cpow_mul_inv_pow 1 (α - 1) N hn).le
  · rw [mul_sum]
    exact congrArg _ (sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, inv_pow, div_eq_mul_inv]; ring)

end TauCeti
