/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.LinearAlgebra.Matrix.BirthDeath
public import TauCeti.Probability.Queueing.ErlangLoss

/-!
# The machine-repair law

In the machine-repair model, `M` machines work independently; each working machine breaks down at
rate `λ`, and one repairer fixes broken machines one at a time at rate `μ`. With `n` broken
machines, `M - n` are working, so the number of broken machines is a birth–death chain on
`{0, …, M}` with birth rates `(M - n) λ` and constant death rate `μ`. Its stationary law depends
only on the load `r = λ / μ`: it is the **machine-repair law**

`machineRepairLaw M r n = M (M - 1) ⋯ (M - n + 1) rⁿ / ∑_(k ≤ M) M (M - 1) ⋯ (M - k + 1) rᵏ`

with the falling factorial `Nat.descFactorial M n`, which vanishes for `n > M`. For `r > 0`
the number `M - n` of working machines has the truncated Poisson (Erlang) law with `M` servers and
load `r⁻¹ = μ / λ`, so the repairer is idle with probability Erlang's loss formula `B(M, μ / λ)`.

## Main definitions

* `TauCeti.machineRepairLaw M r`: the machine-repair law with `M` machines and load `r`.

## Main results

* `TauCeti.machineRepairLaw_nonneg`, `TauCeti.sum_machineRepairLaw`: for `r ≥ 0`,
  `machineRepairLaw M r` is a probability vector on `{0, …, M}`.
* `TauCeti.stationary_iff_eq_machineRepairLaw`: for `λ ≥ 0` and `μ > 0`, the machine-repair law
  with load `λ / μ` is the unique stationary probability vector of the birth–death generator with
  birth rates `(M - n) λ` and death rate `μ`.
* `TauCeti.machineRepairLaw_eq_erlangLaw`: for `r ≠ 0` and `n ≤ M`, the mass at `n` is the mass of
  the Erlang law with `M` servers and load `r⁻¹` at `M - n`.
* `TauCeti.machineRepairLaw_zero_eq_erlangB`: for `r ≠ 0` the mass at `0`, where the repairer is
  idle, is Erlang's loss formula `B(M, r⁻¹)`.

## References

* M. Zukerman, *Introduction to Queueing Theory and Stochastic Teletraffic Models*,
  arXiv:1307.2968, §11, equation (412), p. 192 (birth–death chains with state-dependent rates).
-/

public noncomputable section

open Finset Matrix
open scoped Nat

namespace TauCeti

/-- The **machine-repair law** with `M` machines and load `r`:
`M (M - 1) ⋯ (M - n + 1) rⁿ / ∑_(k ≤ M) M (M - 1) ⋯ (M - k + 1) rᵏ`. The falling factorial
`M (M - 1) ⋯ (M - n + 1)` vanishes for `n > M`, so the law is carried by `{0, …, M}`. For `r ≥ 0`
it is the stationary law of the number of broken machines. -/
def machineRepairLaw (M : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  (M.descFactorial n * r ^ n) / ∑ k ∈ range (M + 1), (M.descFactorial k : ℝ) * r ^ k

variable {M n : ℕ} {r : ℝ}

/-- The machine-repair law is the falling-factorial weight `M (M - 1) ⋯ (M - n + 1) rⁿ` over the
normalizing sum on `{0, …, M}`. -/
theorem machineRepairLaw_def (M : ℕ) (r : ℝ) (n : ℕ) :
    machineRepairLaw M r n =
      (M.descFactorial n * r ^ n) / ∑ k ∈ range (M + 1), (M.descFactorial k : ℝ) * r ^ k :=
  (rfl)

/-- The machine-repair law vanishes beyond the largest state `M`. -/
@[simp]
theorem machineRepairLaw_eq_zero_of_lt (h : M < n) : machineRepairLaw M r n = 0 := by
  rw [machineRepairLaw_def, Nat.descFactorial_eq_zero_iff_lt.2 h, Nat.cast_zero, zero_mul,
    zero_div]

/-- For `r ≥ 0` the normalizing sum `∑_(k ≤ M) M (M - 1) ⋯ (M - k + 1) rᵏ` is positive: its term
`k = 0` is `1`. -/
theorem sum_range_descFactorial_mul_pow_pos (hr : 0 ≤ r) (M : ℕ) :
    0 < ∑ k ∈ range (M + 1), (M.descFactorial k : ℝ) * r ^ k := by
  rw [sum_range_succ']
  simpa using add_pos_of_nonneg_of_pos (sum_nonneg fun k _ ↦ by positivity) one_pos

/-- For `r ≥ 0` every mass of the machine-repair law is nonnegative. -/
theorem machineRepairLaw_nonneg (hr : 0 ≤ r) (M n : ℕ) : 0 ≤ machineRepairLaw M r n := by
  rw [machineRepairLaw_def]
  exact div_nonneg (by positivity) (sum_range_descFactorial_mul_pow_pos hr M).le

/-- For `r ≥ 0` the machine-repair law is a probability vector on `{0, …, M}`. -/
theorem sum_machineRepairLaw (hr : 0 ≤ r) (M : ℕ) :
    ∑ n ∈ range (M + 1), machineRepairLaw M r n = 1 := by
  simp_rw [machineRepairLaw_def]
  rw [← sum_div, div_self (sum_range_descFactorial_mul_pow_pos hr M).ne']

/-- For `r ≥ 0` every mass of the machine-repair law is at most `1`. -/
theorem machineRepairLaw_le_one (hr : 0 ≤ r) (M n : ℕ) : machineRepairLaw M r n ≤ 1 := by
  rcases le_or_gt n M with h | h
  · rw [← sum_machineRepairLaw hr M]
    exact single_le_sum (fun k _ ↦ machineRepairLaw_nonneg hr M k)
      (mem_range.2 (Nat.lt_succ_of_le h))
  · rw [machineRepairLaw_eq_zero_of_lt h]
    exact zero_le_one

/-- At load `0` the machine-repair law is the point mass at the state `0`: no machine is
broken. -/
@[simp]
theorem machineRepairLaw_zero_load (M n : ℕ) :
    machineRepairLaw M 0 n = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [machineRepairLaw_def, sum_range_succ']
  · simp only [hn.ne', ↓reduceIte]
    rw [machineRepairLaw_def, zero_pow hn.ne', mul_zero, zero_div]

/-! ### Stationarity -/

/-- The product weights of the machine-repair birth–death generator, with birth rates
`(M - n) λ` and constant death rate `μ`, are `M (M - 1) ⋯ (M - n + 1) (λ / μ)ⁿ`; for `μ = 0`
both sides vanish beyond the state `0`. -/
theorem productWeight_machineRepair (l μ : ℝ) (n : ℕ) :
    productWeight (fun k ↦ ((M - k : ℕ) : ℝ) * l) (fun _ ↦ μ) n =
      M.descFactorial n * (l / μ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [productWeight_succ, ih, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- **Stationary law of the machine-repair model.** With `M` machines, each working machine
breaking down at rate `λ ≥ 0`, and one repairer of rate `μ > 0`, the machine-repair law with load
`λ / μ` is the unique stationary probability vector of the birth–death generator on `{0, …, M}`
with birth rates `(M - n) λ` and death rate `μ`. -/
theorem stationary_iff_eq_machineRepairLaw {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 < μ)
    (π : Fin (M + 1) → ℝ) :
    ((∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧
        π ᵥ* birthDeathGenerator M (fun k ↦ ((M - k : ℕ) : ℝ) * l) (fun _ ↦ μ) = 0) ↔
      π = fun i : Fin (M + 1) ↦ machineRepairLaw M (l / μ) i := by
  rw [stationary_iff_eq_birthDeathLaw (fun k _ ↦ by positivity) (fun _ _ _ ↦ hμ)]
  refine Eq.congr_right (funext fun i ↦ ?_)
  rw [birthDeathLaw_apply, machineRepairLaw_def,
    productWeight_machineRepair, Fin.sum_univ_eq_sum_range (fun m ↦ productWeight
      (fun k ↦ ((M - k : ℕ) : ℝ) * l) (fun _ ↦ μ) m) (M + 1)]
  simp_rw [productWeight_machineRepair]

/-! ### The Erlang form -/

/-- For `r ≠ 0` and `k ≤ M`, the falling-factorial weight `M (M - 1) ⋯ (M - k + 1) rᵏ` is
`M! rᴹ` times the Poisson weight `(r⁻¹)^(M - k) / (M - k)!`. -/
theorem descFactorial_mul_pow_eq_mul_inv_pow_div_factorial (hr : r ≠ 0) {k : ℕ} (hk : k ≤ M) :
    (M.descFactorial k : ℝ) * r ^ k = M ! * r ^ M * (r⁻¹ ^ (M - k) / (M - k)!) := by
  have h1 : ((M - k)! : ℝ) * M.descFactorial k = M ! := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have h2 : r ^ M = r ^ k * r ^ (M - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [h2, ← h1, inv_pow]
  field_simp

/-- **The working machines follow the Erlang law.** For `r ≠ 0` and `n ≤ M`, the machine-repair
law with `M` machines and load `r` at `n` broken machines is the truncated Poisson (Erlang) law
with `M` servers and load `r⁻¹` at the `M - n` working machines. -/
theorem machineRepairLaw_eq_erlangLaw (hr : r ≠ 0) (hn : n ≤ M) :
    machineRepairLaw M r n = erlangLaw M r⁻¹ (M - n) := by
  have hsum : ∑ k ∈ range (M + 1), (M.descFactorial k : ℝ) * r ^ k =
      M ! * r ^ M * ∑ k ∈ range (M + 1), r⁻¹ ^ k / k ! := by
    rw [mul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk : k ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [Nat.add_sub_cancel,
      descFactorial_mul_pow_eq_mul_inv_pow_div_factorial hr (Nat.sub_le M k),
      Nat.sub_sub_self hk]
  have hpos : (M ! : ℝ) * r ^ M ≠ 0 := mul_ne_zero (by positivity) (pow_ne_zero _ hr)
  rw [machineRepairLaw_def, erlangLaw_of_le (Nat.sub_le M n), hsum,
    descFactorial_mul_pow_eq_mul_inv_pow_div_factorial hr hn, mul_div_mul_left _ _ hpos]

/-- **The repairer is idle with Erlang's loss probability.** For `r ≠ 0`, the machine-repair law
gives the state `0`, where no machine is broken, the mass `B(M, r⁻¹)`. -/
theorem machineRepairLaw_zero_eq_erlangB (hr : r ≠ 0) (M : ℕ) :
    machineRepairLaw M r 0 = erlangB M r⁻¹ := by
  rw [machineRepairLaw_eq_erlangLaw hr (Nat.zero_le M), Nat.sub_zero, erlangB_eq_erlangLaw]

/-! ### Examples

With two machines at unit load the machine-repair law is `(1/5, 2/5, 2/5)`, and `B(2, 1) = 1/5`
is its mass at `0`. -/

example : machineRepairLaw 2 1 0 = 1 / 5 ∧ machineRepairLaw 2 1 1 = 2 / 5 ∧
    machineRepairLaw 2 1 2 = 2 / 5 := by
  norm_num [machineRepairLaw_def, sum_range_succ, Nat.descFactorial]

end TauCeti
