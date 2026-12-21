/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.LSeries.WeakPNT
import TauCeti.Analysis.Asymptotics.Integration
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt.Selberg
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.Chebyshev.LogFactorial
import TauCeti.NumberTheory.Chebyshev.Mertens.WeightedTail
import TauCeti.NumberTheory.Chebyshev.PrimeNumberTheorem

/-!
# The Selberg remainder: the hyperbola decomposition and the Chebyshev decomposition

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

Explicit bounds for `R₂*` itself come from explicit bounds for the primes. Writing
`∑_{d ≤ D} (Λ * Λ)(d)` by Dirichlet's hyperbola method and `∑_{d ≤ D} Λ(d) log d` by Abel
summation expresses `R₂*(D)` exactly through `R(t) = ψ(t) - t`, `r(t) = ∑_{n ≤ t} Λ(n) / n -
log t + γ` and `R₄(D) = ∑_{d ≤ √D} Λ(d) R(D / d)`: for `D > 0`,

`R₂*(D) = 2 √D (√D r(√D) - R(√D)) - R(√D)² - R(D) log D - 1 - 2γ {D} + 2 R₄(D)
  + ∫_1^D R(t) dt / t`.

Its absolute value is bounded term by term, in two forms: Ramaré's, with `|r(√D)|` and `|R(√D)|`
separately, and the sharper one of Ramaré and Zuniga Alterman, with `|√D r(√D) - R(√D)|`, which
is small when `r(y)` is close to `R(y) / y`. Fed with the prime number theorem with error
`O(x / log² x)`, the decomposition gives Selberg's asymptotic formula `R₂*(D) = o(D)`.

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
* `TauCeti.selbergRemainder_eq_chebyshev`: the Chebyshev decomposition of `R₂*(D)`.
* `TauCeti.abs_selbergRemainder_le_chebyshev`, `TauCeti.abs_selbergRemainder_le_chebyshev_sub`:
  Ramaré's bound for `|R₂*(D)|` and its sharper form.
* `TauCeti.selbergRemainder_isLittleO`: Selberg's asymptotic formula `R₂*(D) = o(D)`.

## References

* O. Ramaré, *From explicit estimates for the primes to explicit estimates for the Möbius
  function*, Acta Arith. 157 (2013), 365–379, equations (3.4), (6.1) and (7.1)–(7.2), and
  Lemma 6.2.
* O. Ramaré and S. Zuniga Alterman, *From explicit estimates for the primes to explicit estimates
  for the Moebius function II*, Funct. Approx. (2025), arXiv:2408.05969, Lemma 6.1.
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt Chebyshev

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
    rw [sum_Ioc_mul_sum_Icc_div_comm _ _
      (by rw [add_one_mul]; exact Nat.lt_div_mul_add K.succ_pos)]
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

/-! ### The Chebyshev decomposition and Selberg's asymptotic formula -/

/-- **The Chebyshev decomposition of the Selberg remainder** (Ramaré 2013, proof of Lemma 6.2):
for every `D > 0`, with `R(t) = ψ(t) - t`, `r(t) = ∑_{n ≤ t} Λ(n) / n - log t + γ` and
`R₄(D) = ∑_{d ≤ √D} Λ(d) R(D / d)`,
`R₂*(D) = 2 √D (√D r(√D) - R(√D)) - R(√D)² - R(D) log D - 1 - 2γ {D} + 2 R₄(D)
  + ∫_1^D R(t) dt / t`,
where `{D} = D - ⌊D⌋` is the fractional part. -/
theorem selbergRemainder_eq_chebyshev (hD : 0 < D) :
    selbergRemainder D =
      2 * √D * (√D * (∑ n ∈ Ioc 0 ⌊√D⌋₊, Λ n / n - Real.log √D + Real.eulerMascheroniConstant) -
          (ψ √D - √D)) -
        (ψ √D - √D) ^ 2 - (ψ D - D) * Real.log D - 1 -
        2 * Real.eulerMascheroniConstant * (D - ⌊D⌋₊) +
        2 * ∑ d ∈ Ioc 0 ⌊√D⌋₊, Λ d * (ψ (D / d) - D / d) +
        ∫ t in (1 : ℝ)..D, (ψ t - t) / t := by
  have hsq : √D * √D = D := Real.mul_self_sqrt hD.le
  -- `∫_1^D ψ(t) dt / t = ∫_1^D (ψ(t) - t) dt / t + (D - 1)`; the interval lies in `(0, ∞)`.
  have hpos : ∀ t ∈ Set.uIcc 1 D, t ≠ 0 := fun t ht ↦
    (lt_of_lt_of_le (lt_min one_pos hD) ht.1).ne'
  have hint : IntervalIntegrable (fun t ↦ (ψ t - t) / t) MeasureTheory.volume 1 D := by
    simpa only [div_eq_mul_inv] using
      (Chebyshev.psi_mono.intervalIntegrable.sub
        intervalIntegral.intervalIntegrable_id).mul_continuousOn (continuousOn_inv₀.mono hpos)
  have hI : ∫ t in (1 : ℝ)..D, ψ t / t = (∫ t in (1 : ℝ)..D, (ψ t - t) / t) + (D - 1) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ (ψ t - t) / t + 1) fun t ht ↦ by
        field_simp [hpos t ht]; ring,
      intervalIntegral.integral_add hint intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
  -- `∑_{a ≤ √D} Λ(a) ψ(D / a) = D ∑_{a ≤ √D} Λ(a) / a + ∑_{a ≤ √D} Λ(a) (ψ(D / a) - D / a)`.
  have hsplit : ∑ a ∈ Ioc 0 ⌊√D⌋₊, Λ a * ψ (D / a) =
      D * ∑ n ∈ Ioc 0 ⌊√D⌋₊, Λ n / n + ∑ d ∈ Ioc 0 ⌊√D⌋₊, Λ d * (ψ (D / d) - D / d) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  rw [selbergRemainder_def, sum_sub_distrib, show Icc 1 ⌊D⌋₊ = Ioc 0 ⌊D⌋₊ from
      Icc_add_one_left_eq_Ioc 0 _, Chebyshev.sum_vonMangoldt_mul_vonMangoldt_eq_two_mul_sum_sub_sq,
    Chebyshev.sum_vonMangoldt_mul_log_eq_psi_mul_log_sub_integral, hI, hsplit,
    Real.log_sqrt hD.le]
  linear_combination (-(2 * (∑ n ∈ Ioc 0 ⌊√D⌋₊, Λ n / n - Real.log D / 2 +
    Real.eulerMascheroniConstant) + 1)) * hsq

/-- **The Chebyshev bound for the Selberg remainder**, in the form of Ramaré and Zuniga Alterman
(2025, Lemma 6.1): for every real `D`, with `R`, `r` and `R₄` as in
`TauCeti.selbergRemainder_eq_chebyshev`,
`|R₂*(D)| ≤ 1 + 2γ + 2 √D |√D r(√D) - R(√D)| + R(√D)² + |R(D)| log D + |∫_1^D R(t) dt / t|
  + 2 |R₄(D)|`.
For `D < 1` the left side is `0`; the right side is nonnegative there, since `|R(D)| log D` is
`|D| log D ≥ -1`. -/
theorem abs_selbergRemainder_le_chebyshev_sub (D : ℝ) :
    |selbergRemainder D| ≤
      1 + 2 * Real.eulerMascheroniConstant +
        2 * √D * |√D * (∑ n ∈ Ioc 0 ⌊√D⌋₊, Λ n / n - Real.log √D +
          Real.eulerMascheroniConstant) - (ψ √D - √D)| +
        (ψ √D - √D) ^ 2 + |ψ D - D| * Real.log D + |∫ t in (1 : ℝ)..D, (ψ t - t) / t| +
        2 * |∑ d ∈ Ioc 0 ⌊√D⌋₊, Λ d * (ψ (D / d) - D / d)| := by
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  set X := √D * (∑ n ∈ Ioc 0 ⌊√D⌋₊, Λ n / n - Real.log √D + Real.eulerMascheroniConstant) -
    (ψ √D - √D) with hXdef
  set W := ∑ d ∈ Ioc 0 ⌊√D⌋₊, Λ d * (ψ (D / d) - D / d) with hWdef
  set I := ∫ t in (1 : ℝ)..D, (ψ t - t) / t with hIdef
  have hX : 0 ≤ 2 * √D * |X| := by positivity
  rcases lt_or_ge D 1 with hD1 | hD1
  · -- Below `1` the remainder vanishes, and `|ψ D - D| log D = |D| log D ≥ -1`.
    rw [selbergRemainder_of_lt_one hD1, abs_zero,
      Chebyshev.psi_eq_zero_of_lt_two (x := D) (by linarith), zero_sub, abs_neg]
    have h := Real.self_sub_one_le_mul_log (abs_nonneg D)
    rw [Real.log_abs] at h
    linarith [abs_nonneg D, sq_nonneg (ψ √D - √D), abs_nonneg I, abs_nonneg W]
  · have hD : 0 < D := by linarith
    have hlog : 0 ≤ Real.log D := Real.log_nonneg hD1
    have hfr : 0 ≤ D - ⌊D⌋₊ := sub_nonneg.2 (Nat.floor_le hD.le)
    have hfr1 : D - ⌊D⌋₊ < 1 := by linarith [Nat.lt_floor_add_one D]
    -- Fold the decomposition into the abbreviations:
    -- `R₂*(D) = 2 √D X - R(√D)² - R(D) log D - 1 - 2γ {D} + 2 W + I`.
    rw [selbergRemainder_eq_chebyshev hD, ← hXdef, ← hWdef, ← hIdef]
    -- Bound each signed term by its absolute value.
    have hs : 0 ≤ 2 * √D := by positivity
    have hX₁ := mul_le_mul_of_nonneg_left (le_abs_self X) hs
    have hX₂ := mul_le_mul_of_nonneg_left (neg_abs_le X) hs
    have hR₁ := mul_le_mul_of_nonneg_right (le_abs_self (ψ D - D)) hlog
    have hR₂ := mul_le_mul_of_nonneg_right (neg_abs_le (ψ D - D)) hlog
    -- The fractional-part term `2γ {D}` lies in `[0, 2γ]`.
    have hγ0 : 0 ≤ Real.eulerMascheroniConstant := by linarith
    have hF₁ := mul_nonneg hγ0 hfr
    have hF₂ := mul_le_mul_of_nonneg_left hfr1.le hγ0
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      linarith [neg_abs_le W, le_abs_self W, neg_abs_le I, le_abs_self I, sq_nonneg (ψ √D - √D)]

/-- **Ramaré's Chebyshev bound for the Selberg remainder** (Ramaré 2013, Lemma 6.2): for every
`D ≥ 0`, with `R`, `r` and `R₄` as in `TauCeti.selbergRemainder_eq_chebyshev`,
`|R₂*(D)| ≤ 2D |r(√D)| + 2 √D |R(√D)| + R(√D)² + |R(D)| log D + 1 + 2γ + 2 |R₄(D)|
  + |∫_1^D R(t) dt / t|`.
It follows from `TauCeti.abs_selbergRemainder_le_chebyshev_sub` by the triangle inequality, and
separates the bounds needed for `r` and for `R`. -/
theorem abs_selbergRemainder_le_chebyshev (hD : 0 ≤ D) :
    |selbergRemainder D| ≤
      2 * D * |∑ n ∈ Ioc 0 ⌊√D⌋₊, Λ n / n - Real.log √D + Real.eulerMascheroniConstant| +
        2 * √D * |ψ √D - √D| + (ψ √D - √D) ^ 2 + |ψ D - D| * Real.log D + 1 +
        2 * Real.eulerMascheroniConstant +
        2 * |∑ d ∈ Ioc 0 ⌊√D⌋₊, Λ d * (ψ (D / d) - D / d)| +
        |∫ t in (1 : ℝ)..D, (ψ t - t) / t| := by
  have h := abs_selbergRemainder_le_chebyshev_sub D
  have hsub := abs_sub (√D * (∑ n ∈ Ioc 0 ⌊√D⌋₊, Λ n / n - Real.log √D +
    Real.eulerMascheroniConstant)) (ψ √D - √D)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg D)] at hsub
  have h2 := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 2 * √D)
  have h3 (a b : ℝ) : 2 * √D * (√D * a + b) = 2 * D * a + 2 * √D * b := by
    linear_combination (2 * a) * Real.mul_self_sqrt hD
  rw [h3] at h2
  linarith

/-- If `|ψ(x) - x| ≤ C x / log² x` for `x ≥ 3`, then for `D ≥ 9` the sum
`∑_{d ≤ √D} Λ(d) (ψ(D / d) - D / d)` is at most `4 C D / log D` in absolute value. -/
private theorem abs_sum_vonMangoldt_mul_psi_sub_le {C : ℝ}
    (hC : ∀ x : ℝ, 3 ≤ x → |ψ x - x| ≤ C * x / Real.log x ^ 2) (hD : 9 ≤ D) :
    |∑ d ∈ Ioc 0 ⌊√D⌋₊, Λ d * (ψ (D / d) - D / d)| ≤ 4 * C * D / Real.log D := by
  have hD0 : 0 < D := by linarith
  have hs3 : 3 ≤ √D := Real.le_sqrt_of_sq_le (by linarith)
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hlogs : Real.log √D = Real.log D / 2 := Real.log_sqrt hD0.le
  have hC0 : 0 ≤ C := by
    by_contra! hneg
    have h3 : C * 3 / Real.log 3 ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by linarith) (pow_pos (Real.log_pos (by norm_num)) 2)
    linarith [(abs_nonneg _).trans (hC 3 le_rfl)]
  have hterm (d : ℕ) (hd : d ∈ Ioc 0 ⌊√D⌋₊) :
      |Λ d * (ψ (D / d) - D / d)| ≤ 4 * C * D / Real.log D ^ 2 * (Λ d / d) := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.1 hd).1
    have hds : (d : ℝ) ≤ √D := (Nat.le_floor_iff (Real.sqrt_nonneg D)).1 (mem_Ioc.1 hd).2
    -- `D / d ≥ √D ≥ 3`, so `log (D / d) ≥ log √D = log D / 2`.
    have hDd : √D ≤ D / d := by
      rw [le_div_iff₀ hd0]
      calc √D * d ≤ √D * √D := by gcongr
        _ = D := Real.mul_self_sqrt hD0.le
    have hlog : Real.log D / 2 ≤ Real.log (D / d) :=
      hlogs ▸ Real.log_le_log (by linarith) hDd
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hb : |ψ (D / d) - D / d| ≤ 4 * C * D / Real.log D ^ 2 / d := by
      refine (hC _ (hs3.trans hDd)).trans ?_
      rw [div_div, div_le_div_iff₀ (pow_pos (by linarith) 2) (mul_pos (pow_pos hlogD 2) hd0)]
      have : (Real.log D / 2) ^ 2 ≤ Real.log (D / d) ^ 2 := by gcongr
      calc C * (D / d) * (Real.log D ^ 2 * d) = 4 * (C * (D / d)) * (Real.log D / 2) ^ 2 * d := by
            ring
        _ ≤ 4 * (C * (D / d)) * Real.log (D / d) ^ 2 * d := by gcongr
        _ = 4 * C * D * Real.log (D / d) ^ 2 := by field_simp
    calc Λ d * |ψ (D / d) - D / d| ≤ Λ d * (4 * C * D / Real.log D ^ 2 / d) :=
          mul_le_mul_of_nonneg_left hb ArithmeticFunction.vonMangoldt_nonneg
      _ = 4 * C * D / Real.log D ^ 2 * (Λ d / d) := by ring
  calc _ ≤ ∑ d ∈ Ioc 0 ⌊√D⌋₊, 4 * C * D / Real.log D ^ 2 * (Λ d / d) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    _ = 4 * C * D / Real.log D ^ 2 * ∑ d ∈ Ioc 0 ⌊√D⌋₊, Λ d / d := by rw [mul_sum]
    _ ≤ 4 * C * D / Real.log D ^ 2 * (2 * Real.log √D) := by
        gcongr
        exact Chebyshev.sum_vonMangoldt_div_le_two_mul_log (by linarith)
    _ = 4 * C * D / Real.log D := by
        rw [hlogs]
        field_simp

/-- If `|ψ(x) - x| ≤ C x / log² x` for `x ≥ 3`, then for `D ≥ 9` the Chebyshev decomposition
bounds `|R₂*(D)| / D` by a sum of terms that each tend to `0`. -/
private theorem abs_selbergRemainder_div_le {C : ℝ}
    (hR : ∀ x : ℝ, 3 ≤ x → |ψ x - x| ≤ C * x / Real.log x ^ 2) (hD : 9 ≤ D) :
    |selbergRemainder D| / D ≤
      2 * |∑ n ∈ Ioc 0 ⌊√D⌋₊, Λ n / n - Real.log √D + Real.eulerMascheroniConstant| +
        2 * |(ψ √D - √D) / √D| + ((ψ √D - √D) / √D) ^ 2 + 9 * C * (1 / Real.log D) +
        (1 + 2 * Real.eulerMascheroniConstant) / D +
        |(∫ t in (1 : ℝ)..D, (ψ t - t) / t) / D| := by
  have hD0 : 0 < D := by linarith
  have hs0 : 0 < √D := Real.sqrt_pos.2 hD0
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hsq : √D * √D = D := Real.mul_self_sqrt hD0.le
  have hmain := abs_selbergRemainder_le_chebyshev hD0.le
  have hW := abs_sum_vonMangoldt_mul_psi_sub_le hR hD
  have hRD : |ψ D - D| * Real.log D ≤ C * D / Real.log D := by
    have := mul_le_mul_of_nonneg_right (hR D (by linarith)) hlogD.le
    rwa [show C * D / Real.log D ^ 2 * Real.log D = C * D / Real.log D by field_simp] at this
  rw [div_le_iff₀ hD0]
  have e1 : (2 * |(ψ √D - √D) / √D|) * D = 2 * √D * |ψ √D - √D| := by
    have key (s R : ℝ) (hs : 0 < s) : 2 * |R / s| * (s * s) = 2 * s * |R| := by
      rw [abs_div, abs_of_pos hs]; field_simp
    simpa only [hsq] using key √D (ψ √D - √D) hs0
  have e2 : ((ψ √D - √D) / √D) ^ 2 * D = (ψ √D - √D) ^ 2 := by
    have key (s R : ℝ) (hs : 0 < s) : (R / s) ^ 2 * (s * s) = R ^ 2 := by field_simp
    simpa only [hsq] using key √D (ψ √D - √D) hs0
  have e3 : 9 * C * (1 / Real.log D) * D =
      C * D / Real.log D + 2 * (4 * C * D / Real.log D) := by
    field_simp; ring
  have e4 : (1 + 2 * Real.eulerMascheroniConstant) / D * D =
      1 + 2 * Real.eulerMascheroniConstant := div_mul_cancel₀ _ hD0.ne'
  have e5 : |(∫ t in (1 : ℝ)..D, (ψ t - t) / t) / D| * D =
      |∫ t in (1 : ℝ)..D, (ψ t - t) / t| := by
    rw [abs_div, abs_of_pos hD0]; field_simp
  simp only [add_mul, e1, e2, e3, e4, e5]
  linarith

open Filter Topology in
/-- **Selberg's asymptotic formula** in the form `R₂*(D) = o(D)`, that is
`∑_{d ≤ D} (Λ * Λ)(d) - ∑_{d ≤ D} Λ(d) log d = -2γ D + o(D)`. -/
theorem selbergRemainder_isLittleO : selbergRemainder =o[atTop] fun D ↦ D := by
  -- The prime number theorem with the error `O(x / log² x)`.
  obtain ⟨C, -, hC⟩ := Chebyshev.exists_abs_psiAP_sub_div_totient_le_div_log_pow 1 2
  have hR (x : ℝ) (hx : 3 ≤ x) : |ψ x - x| ≤ C * x / Real.log x ^ 2 := by
    simpa [Chebyshev.psiAP_one] using hC 1 isUnit_one x hx
  -- Each term of the bound `abs_selbergRemainder_div_le` tends to `0`.
  have hr : Tendsto (fun D : ℝ ↦ ∑ n ∈ Ioc 0 ⌊√D⌋₊, Λ n / n - Real.log √D +
      Real.eulerMascheroniConstant) atTop (𝓝 0) := by
    have := (Chebyshev.tendsto_sum_vonMangoldt_div_sub_log.add_const
      Real.eulerMascheroniConstant).comp Real.tendsto_sqrt_atTop
    rwa [neg_add_cancel] at this
  have hψ : Tendsto (fun y : ℝ ↦ (ψ y - y) / y) atTop (𝓝 0) := by
    refine (Chebyshev.tendsto_psi_div_atTop.sub_const 1).congr' ?_ |>.trans (by simp)
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [sub_div, div_self hy.ne']
  have hlog : Tendsto (fun D : ℝ ↦ 1 / Real.log D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hI : Tendsto (fun D : ℝ ↦ (∫ t in (1 : ℝ)..D, (ψ t - t) / t) / D) atTop (𝓝 0) := by
    have ho : (fun t : ℝ ↦ (ψ t - t) / t) =o[atTop] fun t : ℝ ↦ t ^ (0 : ℝ) := by
      simpa only [Real.rpow_zero] using (Asymptotics.isLittleO_one_iff ℝ).2 hψ
    have := (ho.intervalIntegral_rpow (a := 1) (by norm_num)).tendsto_div_nhds_zero
    simpa only [zero_add, Real.rpow_one] using this
  have h1 := hψ.comp Real.tendsto_sqrt_atTop
  have hsum := (((((hr.abs.const_mul 2).add (h1.abs.const_mul 2)).add (h1.pow 2)).add
    (hlog.const_mul (9 * C))).add
      ((tendsto_const_nhds (x := 1 + 2 * Real.eulerMascheroniConstant)).div_atTop
        tendsto_id)).add hI.abs
  simp only [abs_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hsum
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 (squeeze_zero_norm' ?_ hsum)
  · filter_upwards [eventually_gt_atTop 0] with D hD h
    exact absurd h hD.ne'
  filter_upwards [eventually_ge_atTop 9] with D hD
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := D) (by linarith)]
  exact abs_selbergRemainder_div_le hR hD

end TauCeti
