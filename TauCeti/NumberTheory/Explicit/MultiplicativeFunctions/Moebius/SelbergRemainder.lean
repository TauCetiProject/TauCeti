/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt.Selberg

/-!
# The Selberg remainder and the hyperbola decomposition of `∑ μ(d) log² d`

Selberg's identity `μ · log² = μ * (Λ * Λ - Λ · log)`
(`ArithmeticFunction.coe_moebius_pmul_log_ppow_two`) reduces the weighted Mertens sum
`∑_{d ≤ D} μ(d) log² d` to the summatory function of `Λ * Λ - Λ · log`. That summatory function
is `-2γ ⌊D⌋ + R₂*(D)`, where the Selberg remainder

`R₂*(D) = ∑_{d ≤ D} ((Λ * Λ)(d) - Λ(d) log d) + 2γ ⌊D⌋`

(`TauCeti.selbergRemainder`) is the quantity that explicit estimates for the primes bound: by
Selberg's asymptotic formula it is `o(D)`, and Ramaré bounds it explicitly through Chebyshev's
functions. The sums run over `Finset.Icc 1 ⌊D⌋₊`, so `R₂*` vanishes below `1` and is constant on
each `[N, N + 1)`.

Summing Selberg's identity over `n ≤ D` and using Meissel's identity gives, for `D ≥ 1`,

`∑_{d ≤ D} μ(d) log² d = ∑_{ℓ ≤ D} μ(ℓ) R₂*(D / ℓ) - 2γ`.

For large `ℓ` the argument `D / ℓ` is small, and there `R₂*` is better written as its defining
sum. Splitting at `ℓ = D / (K + 1)` and exchanging the sums over the small arguments gives the
hyperbola decomposition, for every natural `K`,

`∑_{d ≤ D} μ(d) log² d = -2γ + ∑_{ℓ ≤ D / (K + 1)} μ(ℓ) R₂*(D / ℓ)
  + ∑_{k ≤ K} (Λ * Λ - Λ · log + 2γ)(k) M(D / k) - R₂*(K) M(D / (K + 1))`,

where `M` is the Mertens function. The first sum involves `R₂*` only at arguments at least
`K + 1`, where explicit bounds for it are available, and the other terms involve `M` only at
arguments at least `D / (K + 1)`, where a linear bound `|M(x)| ≤ x / A` applies. This is the
identity from which Ramaré deduces explicit bounds for `∑_{d ≤ D} μ(d) log² d`, and then for
`M(D)`.

## Main declarations

* `TauCeti.selbergRemainder`: the Selberg remainder `R₂*(D)`.
* `TauCeti.selbergRemainder_eq_sum`: `R₂*(D) = ∑_{d ≤ D} (Λ * Λ - Λ · log + 2γ)(d)`.
* `TauCeti.selbergRemainder_of_lt_one`, `TauCeti.selbergRemainder_natFloor`,
  `TauCeti.selbergRemainder_one`: `R₂*` vanishes below `1`, is constant on each `[N, N + 1)`, and
  `R₂*(1) = 2γ`.
* `TauCeti.selbergRemainder_natCast_add_one`: the recurrence
  `R₂*(N + 1) = R₂*(N) + (Λ * Λ - Λ · log + 2γ)(N + 1)`.
* `TauCeti.sum_moebius_mul_log_sq_eq_sum_selbergRemainder`:
  `∑_{d ≤ D} μ(d) log² d = ∑_{ℓ ≤ D} μ(ℓ) R₂*(D / ℓ) - 2γ` for `D ≥ 1`.
* `TauCeti.sum_moebius_mul_log_sq_eq_sum_selbergRemainder_add_sum_moebiusSum`: the hyperbola
  decomposition.

## References

* O. Ramaré, *From explicit estimates for the primes to explicit estimates for the Möbius
  function*, Acta Arith. 157 (2013), 365–379, equations (3.4), (6.1) and (7.1)–(7.2).
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

namespace TauCeti

variable {D : ℝ}

/-- The Selberg remainder `R₂*(D) = ∑_{d ≤ D} ((Λ * Λ)(d) - Λ(d) log d) + 2γ ⌊D⌋` at a real
argument; the sum runs over `Finset.Icc 1 ⌊D⌋₊`, so `R₂*(D) = 0` for `D < 1`. -/
noncomputable def selbergRemainder (D : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 ⌊D⌋₊, ((Λ * Λ) d - Λ d * Real.log d) + 2 * Real.eulerMascheroniConstant * ⌊D⌋₊

/-- The defining formula of `R₂*(D)`. -/
theorem selbergRemainder_def (D : ℝ) :
    selbergRemainder D =
      ∑ d ∈ Icc 1 ⌊D⌋₊, ((Λ * Λ) d - Λ d * Real.log d) +
        2 * Real.eulerMascheroniConstant * ⌊D⌋₊ := (rfl)

/-- `R₂*(D) = ∑_{d ≤ D} (Λ * Λ - Λ · log + 2γ)(d)`: the term `2γ ⌊D⌋` distributes over the
`⌊D⌋₊` summands. -/
theorem selbergRemainder_eq_sum (D : ℝ) :
    selbergRemainder D =
      ∑ d ∈ Icc 1 ⌊D⌋₊, ((Λ * Λ) d - Λ d * Real.log d + 2 * Real.eulerMascheroniConstant) := by
  rw [selbergRemainder, sum_add_distrib, sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul]
  ring

/-- `R₂*(D) = 0` for `D < 1`: the sum is empty and `⌊D⌋₊ = 0`. -/
theorem selbergRemainder_of_lt_one (hD : D < 1) : selbergRemainder D = 0 := by
  simp [selbergRemainder, Nat.floor_eq_zero.mpr hD]

/-- `R₂*` at a natural number `N` is the sum over `Finset.Icc 1 N`. -/
theorem selbergRemainder_natCast (N : ℕ) :
    selbergRemainder N =
      ∑ d ∈ Icc 1 N, ((Λ * Λ) d - Λ d * Real.log d) + 2 * Real.eulerMascheroniConstant * N := by
  simp [selbergRemainder]

/-- `R₂*` is constant on each `[N, N + 1)`: `R₂*(⌊D⌋₊) = R₂*(D)`. -/
@[simp]
theorem selbergRemainder_natFloor (D : ℝ) : selbergRemainder ⌊D⌋₊ = selbergRemainder D := by
  simp [selbergRemainder]

/-- The recurrence of the step function `R₂*`:
`R₂*(N + 1) = R₂*(N) + (Λ * Λ - Λ · log + 2γ)(N + 1)`. -/
theorem selbergRemainder_natCast_add_one (N : ℕ) :
    selbergRemainder (N + 1) =
      selbergRemainder N +
        ((Λ * Λ) (N + 1) - Λ (N + 1) * Real.log (N + 1) + 2 * Real.eulerMascheroniConstant) := by
  rw [← Nat.cast_add_one, selbergRemainder_eq_sum, selbergRemainder_eq_sum, Nat.floor_natCast,
    Nat.floor_natCast, sum_Icc_succ_top (by omega), Nat.cast_add_one]

/-- `R₂*(1) = 2γ`: both `Λ * Λ` and `Λ · log` vanish at `1`. -/
@[simp]
theorem selbergRemainder_one : selbergRemainder 1 = 2 * Real.eulerMascheroniConstant := by
  simp [selbergRemainder]

/-- The summatory function of `Λ * Λ - Λ · log` up to `N` is `R₂*(N) - 2γ N`. -/
private theorem sum_Ioc_vonMangoldt_mul_sub_pmul_log (N : ℕ) :
    ∑ m ∈ Ioc 0 N, (Λ * Λ - ArithmeticFunction.pmul Λ ArithmeticFunction.log) m =
      selbergRemainder N - 2 * Real.eulerMascheroniConstant * N := by
  rw [selbergRemainder_natCast, ← Icc_add_one_left_eq_Ioc, zero_add]
  simp [ArithmeticFunction.log_apply]

/-- For `D ≥ 1`, `∑_{d ≤ D} μ(d) log² d = ∑_{ℓ ≤ D} μ(ℓ) R₂*(D / ℓ) - 2γ`, the summed form of
Selberg's identity. -/
theorem sum_moebius_mul_log_sq_eq_sum_selbergRemainder (hD : 1 ≤ D) :
    ∑ d ∈ Icc 1 ⌊D⌋₊, (μ d : ℝ) * Real.log d ^ 2 =
      ∑ ℓ ∈ Icc 1 ⌊D⌋₊, (μ ℓ : ℝ) * selbergRemainder (D / ℓ) -
        2 * Real.eulerMascheroniConstant := by
  have h := congrArg (fun f : ArithmeticFunction ℝ ↦ ∑ n ∈ Ioc 0 ⌊D⌋₊, f n)
    ArithmeticFunction.coe_moebius_pmul_log_ppow_two
  simp only [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, ArithmeticFunction.pmul_apply,
    ArithmeticFunction.ppow_apply two_pos, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.log_apply] at h
  rw [← Icc_add_one_left_eq_Ioc, zero_add] at h
  rw [h, ← mul_one (2 * Real.eulerMascheroniConstant), ← sum_moebius_mul_natFloor_div hD,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [← Nat.floor_div_natCast, sum_Ioc_vonMangoldt_mul_sub_pmul_log, selbergRemainder_natFloor]
  ring

/-- **The hyperbola decomposition** of `∑_{d ≤ D} μ(d) log² d`: for `D ≥ 1` and every natural
`K`,
`∑_{d ≤ D} μ(d) log² d = -2γ + ∑_{ℓ ≤ D / (K + 1)} μ(ℓ) R₂*(D / ℓ)
  + ∑_{k ≤ K} (Λ * Λ - Λ · log + 2γ)(k) M(D / k) - R₂*(K) M(D / (K + 1))`.
The sum over `ℓ ≤ D / (K + 1)` uses the Selberg remainder only at arguments at least `K + 1`,
and the boundary term uses its value `R₂*(K)`; the Mertens function only appears at arguments at
least `D / (K + 1)`. -/
theorem sum_moebius_mul_log_sq_eq_sum_selbergRemainder_add_sum_moebiusSum (hD : 1 ≤ D) (K : ℕ) :
    ∑ d ∈ Icc 1 ⌊D⌋₊, (μ d : ℝ) * Real.log d ^ 2 =
      -(2 * Real.eulerMascheroniConstant) +
        ∑ ℓ ∈ Icc 1 ⌊D / (K + 1)⌋₊, (μ ℓ : ℝ) * selbergRemainder (D / ℓ) +
        ∑ k ∈ Icc 1 K, ((Λ * Λ) k - Λ k * Real.log k + 2 * Real.eulerMascheroniConstant) *
          moebiusSum (D / k) -
        selbergRemainder K * moebiusSum (D / (K + 1)) := by
  have hI (n : ℕ) : Icc 1 n = Ioc 0 n := Icc_add_one_left_eq_Ioc 0 n
  have hK : ⌊D / (K + 1)⌋₊ = ⌊D⌋₊ / (K + 1) := by exact_mod_cast Nat.floor_div_natCast D (K + 1)
  -- For `ℓ > D / (K + 1)` the argument `D / ℓ` is below `K + 1`, where `R₂*` is its defining sum;
  -- exchanging the two sums leaves the Mertens function at `D / k` for `k ≤ K`.
  have htail : ∑ ℓ ∈ Ioc (⌊D⌋₊ / (K + 1)) ⌊D⌋₊, (μ ℓ : ℝ) * selbergRemainder (D / ℓ) =
      ∑ k ∈ Icc 1 K, (moebiusSum (D / k) - moebiusSum (D / (K + 1))) *
        ((Λ * Λ) k - Λ k * Real.log k + 2 * Real.eulerMascheroniConstant) := by
    simp_rw [selbergRemainder_eq_sum, Nat.floor_div_natCast]
    rw [sum_Ioc_mul_sum_Icc_div_comm]
    refine sum_congr rfl fun k hk ↦ congrArg (· * _) ?_
    obtain ⟨hk1, hkK⟩ := mem_Icc.mp hk
    have hle : ⌊D⌋₊ / (K + 1) ≤ ⌊D⌋₊ / k := Nat.div_le_div_left (by omega) (by omega)
    rw [moebiusSum_def, moebiusSum_def, Nat.floor_div_natCast, hK, hI, hI,
      ← sum_Ioc_consecutive _ (Nat.zero_le _) hle, add_sub_cancel_left]
  rw [sum_moebius_mul_log_sq_eq_sum_selbergRemainder hD, hK, hI ⌊D⌋₊, hI (⌊D⌋₊ / (K + 1)),
    ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.div_le_self _ (K + 1)), htail,
    selbergRemainder_eq_sum K, Nat.floor_natCast]
  simp only [sub_mul, sum_sub_distrib, ← sum_mul, mul_comm (moebiusSum _)]
  ring

end TauCeti
