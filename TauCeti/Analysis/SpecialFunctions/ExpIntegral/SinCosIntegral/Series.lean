/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Basic.Complex.Basic

/-!
# Power series of the sine and cosine integrals

The power series of the sine and cosine integrals (DLMF 6.6.5–6.6.6) and of their hyperbolic
analogues, and their expansions at the origin to every order.

The series are the odd and even parts of the series `Ein(z) = ∑_{n ≥ 1} (−1)^{n−1} zⁿ/(n n!)`
(DLMF 6.6.4) at `±iz`, through `Si(z) = (Ein(iz) − Ein(−iz))/(2i)` and
`Cin(z) = (Ein(iz) + Ein(−iz))/2`; those of `Shi` and `Chi` follow from `Shi(z) = −i Si(iz)` and
`Chi(z) = γ + ln z − Cin(iz)`. The expansions at the origin bound the tails of these series
(`TauCeti.isBigO_pow_of_hasSum_mul_pow_mul_add`).

## Main results

* `TauCeti.hasSum_sinIntegral`, `TauCeti.hasSum_cosIntegralCin`: DLMF 6.6.5 and the series of
  `Cin`, `Si(z) = ∑_{n ≥ 0} (−1)ⁿ z^{2n+1}/((2n+1) (2n+1)!)` and
  `Cin(z) = ∑_{n ≥ 0} (−1)ⁿ z^{2n+2}/((2n+2) (2n+2)!)`, for every `z`.
* `TauCeti.hasSum_cosIntegral_sub_log`, `TauCeti.cosIntegral_eq_add_tsum`: DLMF 6.6.6,
  `Ci(z) = γ + ln z + ∑_{n ≥ 1} (−1)ⁿ z^{2n}/((2n) (2n)!)`.
* `TauCeti.hasSum_sinhIntegral`, `TauCeti.hasSum_coshIntegral_sub_log`,
  `TauCeti.coshIntegral_eq_add_tsum`: the hyperbolic analogues
  `Shi(z) = ∑_{n ≥ 0} z^{2n+1}/((2n+1) (2n+1)!)` and
  `Chi(z) = γ + ln z + ∑_{n ≥ 1} z^{2n}/((2n) (2n)!)`.
* `TauCeti.sinIntegral_sub_sum_isBigO_pow` and its companions for `Cin`, `Ci`, `Shi` and `Chi`:
  the remainder after the first `N` terms of each series is `O(z^{2N+1})` (odd functions) or
  `O(z^{2N+2})` (even parts) as `z → 0`.
* `TauCeti.sinIntegral_sub_isBigO_pow`, `TauCeti.cosIntegralCin_sub_isBigO_pow`,
  `TauCeti.sinhIntegral_sub_isBigO_pow`, `TauCeti.coshIntegral_sub_isBigO_pow`: as `z → 0`,
  `Si(z) = z − z³/18 + O(z⁵)`, `Cin(z) = z²/4 + O(z⁴)`, `Shi(z) = z + z³/18 + O(z⁵)` and
  `Chi(z) = γ + ln z + z²/4 + O(z⁴)`; and `TauCeti.cosIntegral_sub_isBigO_pow`:
  `Ci(z) = γ + ln z + O(z²)`.

## References

* NIST *Digital Library of Mathematical Functions*, §6.6, <https://dlmf.nist.gov/6.6>.
-/

public section

noncomputable section

open Complex Filter Asymptotics
open scoped Nat Topology

namespace TauCeti

/-! ### Power series -/

/-- **DLMF 6.6.5**: `Si(z) = ∑_{n ≥ 0} (−1)ⁿ z^{2n+1}/((2n+1) (2n+1)!)` for every `z`. -/
theorem hasSum_sinIntegral (z : ℂ) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * z ^ (2 * n + 1) / ((2 * n + 1) * (2 * n + 1)!))
      (sinIntegral z) := by
  have h := ((hasSum_expIntegralEin (I * z)).sub
    (hasSum_expIntegralEin (-I * z))).div_const (2 * I)
  rw [← sinIntegral_eq_expIntegralEin] at h
  -- the terms of odd index `k = 2n + 1` cancel, those of even index `k = 2n` are doubled
  refine ((Function.Injective.hasSum_iff (mul_right_injective₀ two_ne_zero) fun k hk ↦ ?_).2
    h).congr_fun fun n ↦ ?_
  · obtain ⟨n, rfl⟩ := (Nat.even_or_odd k).resolve_left fun ⟨m, hm⟩ ↦
      hk ⟨m, by beta_reduce; omega⟩
    rw [neg_mul, Even.neg_pow (⟨n + 1, by ring⟩ : Even (2 * n + 1 + 1)) (I * z), sub_self,
      zero_div]
  · rw [Function.comp_apply, neg_mul, Odd.neg_pow (odd_two_mul_add_one n),
      Even.neg_one_pow (even_two_mul n), mul_pow, pow_succ I, I_pow_two_mul]
    push_cast
    field_simp
    ring

/-- The series `Cin(z) = ∑_{n ≥ 0} (−1)ⁿ z^{2n+2}/((2n+2) (2n+2)!)` for every `z`, the negative
of the entire part of DLMF 6.6.6 (`Ci(z) = γ + ln z − Cin(z)`). -/
theorem hasSum_cosIntegralCin (z : ℂ) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * z ^ (2 * n + 2) / ((2 * n + 2) * (2 * n + 2)!))
      (cosIntegralCin z) := by
  have h := ((hasSum_expIntegralEin (I * z)).add (hasSum_expIntegralEin (-I * z))).div_const 2
  rw [← cosIntegralCin_eq_expIntegralEin] at h
  -- the terms of even index `k = 2n` cancel, those of odd index `k = 2n + 1` are doubled
  refine ((Function.Injective.hasSum_iff (g := fun n ↦ 2 * n + 1)
    (fun a b hab ↦ by beta_reduce at hab; omega) fun k hk ↦ ?_).2 h).congr_fun fun n ↦ ?_
  · obtain ⟨n, rfl⟩ := (Nat.even_or_odd k).resolve_right fun ⟨m, hm⟩ ↦
      hk ⟨m, by beta_reduce; omega⟩
    rw [neg_mul, Odd.neg_pow (⟨n, by ring⟩ : Odd (n + n + 1)) (I * z)]
    ring
  · have hI : I ^ (2 * n + 1 + 1) = -(-1) ^ n := by
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, I_pow_two_mul, pow_succ, mul_neg_one]
    rw [Function.comp_apply, neg_mul, Even.neg_pow (⟨n + 1, by ring⟩ : Even (2 * n + 1 + 1)),
      Odd.neg_one_pow (odd_two_mul_add_one n), mul_pow, hI, show 2 * n + 1 + 1 = 2 * n + 2 by ring]
    push_cast
    ring

/-- **DLMF 6.6.6**: `Ci(z) − (γ + ln z) = ∑_{n ≥ 1} (−1)ⁿ z^{2n}/((2n) (2n)!)` for every `z`,
written with `n = k + 1`; at `z = 0` both sides are `0`, as `Ci(0)` takes the junk value `γ`. -/
theorem hasSum_cosIntegral_sub_log (z : ℂ) :
    HasSum (fun k : ℕ ↦ (-1) ^ (k + 1) * z ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2)!))
      (cosIntegral z - (Real.eulerMascheroniConstant + log z)) := by
  rw [show cosIntegral z - (Real.eulerMascheroniConstant + log z) = -cosIntegralCin z by
    rw [cosIntegral_def]; ring]
  exact (hasSum_cosIntegralCin z).neg.congr_fun fun k ↦ by ring

/-- **DLMF 6.6.6**: `Ci(z) = γ + ln z + ∑_{n ≥ 1} (−1)ⁿ z^{2n}/((2n) (2n)!)` for every `z`, written
with `n = k + 1`; at `z = 0` both sides take the junk value `γ`. -/
theorem cosIntegral_eq_add_tsum (z : ℂ) :
    cosIntegral z = Real.eulerMascheroniConstant + log z +
      ∑' k : ℕ, (-1) ^ (k + 1) * z ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2)!) := by
  rw [(hasSum_cosIntegral_sub_log z).tsum_eq]
  ring

/-- The series `Shi(z) = ∑_{n ≥ 0} z^{2n+1}/((2n+1) (2n+1)!)` for every `z`. -/
theorem hasSum_sinhIntegral (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ (2 * n + 1) / ((2 * n + 1) * (2 * n + 1)!)) (sinhIntegral z) := by
  rw [sinhIntegral_eq_neg_I_mul_sinIntegral]
  refine ((hasSum_sinIntegral (I * z)).mul_left (-I)).congr_fun fun n ↦ ?_
  have h1 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [mul_pow, pow_succ I, I_pow_two_mul]
  linear_combination (((-1) ^ n) ^ 2 * I_sq - h1) * z ^ (2 * n + 1) / ((2 * n + 1) * (2 * n + 1)!)

/-- The series `Chi(z) − (γ + ln z) = ∑_{n ≥ 1} z^{2n}/((2n) (2n)!)` for every `z`, written with
`n = k + 1`; at `z = 0` both sides are `0`, as `Chi(0)` takes the junk value `γ`. -/
theorem hasSum_coshIntegral_sub_log (z : ℂ) :
    HasSum (fun k : ℕ ↦ z ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2)!))
      (coshIntegral z - (Real.eulerMascheroniConstant + log z)) := by
  rw [show coshIntegral z - (Real.eulerMascheroniConstant + log z) = -cosIntegralCin (I * z) by
    rw [coshIntegral_eq_cosIntegralCin]; ring]
  refine (hasSum_cosIntegralCin (I * z)).neg.congr_fun fun k ↦ ?_
  have hI : I ^ (2 * k + 2) = -(-1) ^ k := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, I_pow_two_mul, pow_succ, mul_neg_one]
  have h1 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [mul_pow, hI]
  linear_combination -z ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2)!) * h1

/-- The series `Chi(z) = γ + ln z + ∑_{n ≥ 1} z^{2n}/((2n) (2n)!)` for every `z`, written with
`n = k + 1`; at `z = 0` both sides take the junk value `γ`. -/
theorem coshIntegral_eq_add_tsum (z : ℂ) :
    coshIntegral z = Real.eulerMascheroniConstant + log z +
      ∑' k : ℕ, z ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2)!) := by
  rw [(hasSum_coshIntegral_sub_log z).tsum_eq]
  ring

/-! ### Expansions at the origin -/

/-- `Si(z) = ∑_{n < N} (−1)ⁿ z^{2n+1}/((2n+1) (2n+1)!) + O(z^{2N+1})` as `z → 0`. -/
theorem sinIntegral_sub_sum_isBigO_pow (N : ℕ) :
    (fun z ↦ sinIntegral z -
      ∑ n ∈ Finset.range N, (-1) ^ n * z ^ (2 * n + 1) / ((2 * n + 1) * (2 * n + 1)!))
      =O[𝓝 0] fun z ↦ z ^ (2 * N + 1) := by
  refine isBigO_pow_of_hasSum_mul_pow_mul_add (m := 2)
    (c := fun n ↦ (-1 : ℂ) ^ (n + N) / ((2 * (n + N : ℕ) + 1) * (2 * (n + N) + 1)!))
    (.of_forall fun z ↦ ((hasSum_nat_add_iff' N).2 (hasSum_sinIntegral z)).congr_fun fun n ↦ ?_)
  rw [show 2 * n + (2 * N + 1) = 2 * (n + N) + 1 by ring]
  ring

/-- `Cin(z) = ∑_{n < N} (−1)ⁿ z^{2n+2}/((2n+2) (2n+2)!) + O(z^{2N+2})` as `z → 0`. -/
theorem cosIntegralCin_sub_sum_isBigO_pow (N : ℕ) :
    (fun z ↦ cosIntegralCin z -
      ∑ n ∈ Finset.range N, (-1) ^ n * z ^ (2 * n + 2) / ((2 * n + 2) * (2 * n + 2)!))
      =O[𝓝 0] fun z ↦ z ^ (2 * N + 2) := by
  refine isBigO_pow_of_hasSum_mul_pow_mul_add (m := 2)
    (c := fun n ↦ (-1 : ℂ) ^ (n + N) / ((2 * (n + N : ℕ) + 2) * (2 * (n + N) + 2)!))
    (.of_forall fun z ↦ ((hasSum_nat_add_iff' N).2 (hasSum_cosIntegralCin z)).congr_fun
      fun n ↦ ?_)
  rw [show 2 * n + (2 * N + 2) = 2 * (n + N) + 2 by ring]
  ring

/-- `Ci(z) = γ + ln z + ∑_{n < N} (−1)^{n+1} z^{2n+2}/((2n+2) (2n+2)!) + O(z^{2N+2})` as
`z → 0`. -/
theorem cosIntegral_sub_sum_isBigO_pow (N : ℕ) :
    (fun z ↦ cosIntegral z - (Real.eulerMascheroniConstant + log z) -
      ∑ n ∈ Finset.range N, (-1) ^ (n + 1) * z ^ (2 * n + 2) / ((2 * n + 2) * (2 * n + 2)!))
      =O[𝓝 0] fun z ↦ z ^ (2 * N + 2) := by
  refine isBigO_pow_of_hasSum_mul_pow_mul_add (m := 2)
    (c := fun n ↦ (-1 : ℂ) ^ (n + N + 1) / ((2 * (n + N : ℕ) + 2) * (2 * (n + N) + 2)!))
    (.of_forall fun z ↦ ((hasSum_nat_add_iff' N).2 (hasSum_cosIntegral_sub_log z)).congr_fun
      fun n ↦ ?_)
  rw [show 2 * n + (2 * N + 2) = 2 * (n + N) + 2 by ring]
  ring

/-- `Shi(z) = ∑_{n < N} z^{2n+1}/((2n+1) (2n+1)!) + O(z^{2N+1})` as `z → 0`. -/
theorem sinhIntegral_sub_sum_isBigO_pow (N : ℕ) :
    (fun z ↦ sinhIntegral z -
      ∑ n ∈ Finset.range N, z ^ (2 * n + 1) / ((2 * n + 1) * (2 * n + 1)!))
      =O[𝓝 0] fun z ↦ z ^ (2 * N + 1) := by
  refine isBigO_pow_of_hasSum_mul_pow_mul_add (m := 2)
    (c := fun n ↦ (1 : ℂ) / ((2 * (n + N : ℕ) + 1) * (2 * (n + N) + 1)!))
    (.of_forall fun z ↦ ((hasSum_nat_add_iff' N).2 (hasSum_sinhIntegral z)).congr_fun fun n ↦ ?_)
  rw [show 2 * n + (2 * N + 1) = 2 * (n + N) + 1 by ring]
  ring

/-- `Chi(z) = γ + ln z + ∑_{n < N} z^{2n+2}/((2n+2) (2n+2)!) + O(z^{2N+2})` as `z → 0`. -/
theorem coshIntegral_sub_sum_isBigO_pow (N : ℕ) :
    (fun z ↦ coshIntegral z - (Real.eulerMascheroniConstant + log z) -
      ∑ n ∈ Finset.range N, z ^ (2 * n + 2) / ((2 * n + 2) * (2 * n + 2)!))
      =O[𝓝 0] fun z ↦ z ^ (2 * N + 2) := by
  refine isBigO_pow_of_hasSum_mul_pow_mul_add (m := 2)
    (c := fun n ↦ (1 : ℂ) / ((2 * (n + N : ℕ) + 2) * (2 * (n + N) + 2)!))
    (.of_forall fun z ↦ ((hasSum_nat_add_iff' N).2 (hasSum_coshIntegral_sub_log z)).congr_fun
      fun n ↦ ?_)
  rw [show 2 * n + (2 * N + 2) = 2 * (n + N) + 2 by ring]
  ring

/-- `Si(z) = z − z³/18 + O(z⁵)` as `z → 0`. -/
theorem sinIntegral_sub_isBigO_pow :
    (fun z ↦ sinIntegral z - (z - z ^ 3 / 18)) =O[𝓝 0] fun z ↦ z ^ 5 :=
  (sinIntegral_sub_sum_isBigO_pow 2).congr_left fun z ↦ by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring

/-- `Cin(z) = z²/4 + O(z⁴)` as `z → 0`. -/
theorem cosIntegralCin_sub_isBigO_pow :
    (fun z ↦ cosIntegralCin z - z ^ 2 / 4) =O[𝓝 0] fun z ↦ z ^ 4 :=
  (cosIntegralCin_sub_sum_isBigO_pow 1).congr_left fun z ↦ by
    simp [Nat.factorial]
    ring

/-- `Ci(z) = γ + ln z + O(z²)` as `z → 0`. -/
theorem cosIntegral_sub_isBigO_pow :
    (fun z ↦ cosIntegral z - (Real.eulerMascheroniConstant + log z)) =O[𝓝 0]
      fun z ↦ z ^ 2 :=
  (cosIntegral_sub_sum_isBigO_pow 0).congr_left fun z ↦ by simp

/-- `Shi(z) = z + z³/18 + O(z⁵)` as `z → 0`. -/
theorem sinhIntegral_sub_isBigO_pow :
    (fun z ↦ sinhIntegral z - (z + z ^ 3 / 18)) =O[𝓝 0] fun z ↦ z ^ 5 :=
  (sinhIntegral_sub_sum_isBigO_pow 2).congr_left fun z ↦ by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring

/-- `Chi(z) = γ + ln z + z²/4 + O(z⁴)` as `z → 0`. -/
theorem coshIntegral_sub_isBigO_pow :
    (fun z ↦ coshIntegral z - (Real.eulerMascheroniConstant + log z + z ^ 2 / 4)) =O[𝓝 0]
      fun z ↦ z ^ 4 :=
  (coshIntegral_sub_sum_isBigO_pow 1).congr_left fun z ↦ by
    simp [Nat.factorial]
    ring

end TauCeti
