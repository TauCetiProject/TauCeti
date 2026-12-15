/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.Arcs
public import TauCeti.NumberTheory.CircleMethod.PrimeExpSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.CircleMethod.VaughanBound

/-!
# Vinogradov's minor-arc bound and minor-arc integral

For an exponential sum over primes `S(α) = ∑_{n=1}^N Λ(n) e(nα)` (`TauCeti.primeExpSum`), this
file proves Vinogradov's minor-arc bound in Vaughan's form and deduces the supremum and cubic
integral bounds on the minor arcs `TauCeti.minorArcs`.

* `TauCeti.norm_primeExpSum_le_mul` and `TauCeti.norm_primeExpSum_le`: whenever `q ≥ 1`,
  `gcd(c, q) = 1`, and `|α - c / q| ≤ q⁻²`,
  `|S(α)| ≤ 896 (N / √q + N^(4/5) + √(N q)) (log N)⁴`.
  For `q ≤ N` this specializes `TauCeti.norm_sum_vonMangoldt_smul_expTwoPiI_le` at
  `U = V = ⌊N^(2/5)⌋`; for `q > N` it follows directly from the trivial bound `|S(α)| ≤ ψ(N)`.
* `TauCeti.norm_primeExpSum_le_of_mem_minorArcs`: for any `Q > 0` and any `α ∈ minorArcs N Q`,
  `|S(α)| ≤ 896 (2 N / √Q + N^(4/5)) (log N)⁴`.
* `TauCeti.exists_norm_primeExpSum_le_of_mem_minorArcs`: for every real `B`, there is `C ≥ 0` such
  that `|S(α)| ≤ C N (log N)^(4 - B / 2)` for all `N` and all `α ∈ minorArcs N ((log N)^B)`.
* `TauCeti.setIntegral_norm_primeExpSum_sq_le` and
  `TauCeti.setIntegral_norm_primeExpSum_pow_three_le_of_forall_le`: by `1`-periodicity and
  Parseval's bound `TauCeti.integral_norm_sq_primeExpSum_le`, a supremum bound `M ≥ 0` on a subset
  `s ⊆ arcInterval N Q` yields `∫ α in s, |S(α)|³ dα ≤ M (log 4) N log N`.
* `TauCeti.exists_setIntegral_norm_primeExpSum_pow_three_le_minorArcs` and
  `TauCeti.exists_norm_setIntegral_primeExpSum_pow_three_mul_le_minorArcs`: for every real `B`,
  there is `C ≥ 0` such that
  `∫ α in minorArcs N ((log N)^B), |S(α)|³ dα ≤ C N² (log N)^(5 - B / 2)` and
  `|∫ α in minorArcs N ((log N)^B), S(α)³ e(-Nα) dα| ≤ C N² (log N)^(5 - B / 2)`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapters 25
  and 26.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  §13.5 and §19.4.
* R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*, C. R. Acad. Sci. Paris
  Sér. A 285 (1977), 981–983.
* R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  1997, Chapter 3.
* I. M. Vinogradov, *Representation of an odd number as a sum of three primes*, Dokl. Akad. Nauk
  SSSR 15 (1937), 291–294.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Real ArithmeticFunction.vonMangoldt Chebyshev

namespace TauCeti

/-! ### Vaughan specialization bounds at `U = V = ⌊N^(2/5)⌋` -/

-- proof-specific: specializes the inner type II square root of Vaughan's bound at `U = ⌊N^(2/5)⌋₊`
private theorem sqrt_typeII_inner_le (N q : ℕ) :
    let U := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
    √(N : ℝ) * √((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) ≤
      2 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) := by
  intro U
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hUlo : (N : ℝ) ^ (2 / 5 : ℝ) ≤ 2 * U := by
    linarith [Nat.div_two_lt_floor (Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 2 / 5))]
  have hU0 : (0 : ℝ) < U := by linarith [Real.rpow_pos_of_pos hN0 (2 / 5 : ℝ)]
  have hNU : (N : ℝ) ^ 2 / U ≤ 2 * (N : ℝ) ^ (8 / 5 : ℝ) := by
    rw [div_le_iff₀ hU0]
    calc (N : ℝ) ^ 2 = (N : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
      _ ≤ (N : ℝ) ^ (8 / 5 : ℝ) * (2 * U) := by gcongr
      _ = 2 * (N : ℝ) ^ (8 / 5 : ℝ) * U := by ring
  have h85 : (N : ℝ) ^ (8 / 5 : ℝ) = ((N : ℝ) ^ (4 / 5 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hN0.le]; norm_num
  have hsq : (N : ℝ) * ((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) ≤
      (2 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q))) ^ 2 := by
    have h1 : (N : ℝ) * ((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) =
        2 * ((N : ℝ) ^ 2 / U) + ((N : ℝ) / √q) ^ 2 + (√((N : ℝ) * q)) ^ 2 := by
      rw [Real.div_sqrt_sq (Nat.cast_nonneg q), Real.sq_sqrt (by positivity)]; ring
    rw [h1]
    have ha : 0 ≤ (N : ℝ) / √q := by positivity
    have hb : 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by positivity
    have hc : 0 ≤ √((N : ℝ) * q) := by positivity
    nlinarith [hNU, h85]
  rw [← Real.sqrt_mul hN0.le]
  exact (Real.sqrt_le_left (by positivity)).2 hsq

-- proof-specific: bounds a type I summand of Vaughan's bound for `M ≤ N^(4/5)` and `K ≤ N`
private theorem vaughan_typeI_term_le {N q M K : ℕ} (hqN : q ≤ N)
    (hM : (M : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ)) (hKN : K ≤ N) :
    ((N : ℝ) / q + M + q) * Real.log (2 * M * q) * Real.log K ≤
      12 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4 := by
  by_cases hN : 2 ≤ N
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [CharP.cast_eq_zero, div_zero, add_zero, mul_zero, Real.log_zero, zero_mul]
      positivity
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
    have hMN : M ≤ N := by exact_mod_cast hM.trans (Real.rpow_le_self_of_one_le hN1 (by norm_num))
    have hNq : (N : ℝ) / q ≤ (N : ℝ) / √q := div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.2 hq0) (Real.sqrt_le_self_iff.2 (.inr hq1))
    have hq_sq : (q : ℝ) ≤ √(N * q) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hL : (1 / 2 : ℝ) ≤ Real.log N :=
      (Real.one_half_le_log_two_add (r := (N : ℝ) - 2) (by linarith)).trans_eq
        (by rw [add_sub_cancel])
    have hlogM : Real.log (2 * M * q) ≤ 3 * Real.log N := by
      exact_mod_cast Real.log_natCast_mul_mul_le_three_mul_log hN hMN hqN
    have hlogK : Real.log K ≤ Real.log N := Real.log_natCast_le_log_natCast hKN
    have hL2 : Real.log N ^ 2 ≤ 4 * Real.log N ^ 4 := by
      have : 1 ≤ 4 * Real.log N ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log N)]
    set S : ℝ := (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)
    have h0 : 0 ≤ Real.log (2 * M * q) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_mul]
      exact Real.log_natCast_nonneg _
    have : 0 ≤ Real.log K := Real.log_natCast_nonneg K
    calc ((N : ℝ) / q + M + q) * Real.log (2 * M * q) * Real.log K
        ≤ S * (3 * Real.log N) * Real.log N := by gcongr; linarith
      _ = 3 * S * Real.log N ^ 2 := by ring
      _ ≤ 3 * S * (4 * Real.log N ^ 4) := by gcongr
      _ = 12 * S * Real.log N ^ 4 := by ring
  · have : K ≤ 1 := by omega
    interval_cases K <;>
      simp only [CharP.cast_eq_zero, Nat.cast_one, Real.log_zero, Real.log_one, mul_zero] <;>
      positivity

-- proof-specific: combines Vaughan's two type I terms at `U = V = ⌊N^(2/5)⌋₊`
private theorem vaughan_typeI_le {N q : ℕ} (hqN : q ≤ N) :
    let U := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
    let S := (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)
    32 * ((N : ℝ) / q + U + q) * Real.log (2 * U * q) * Real.log N +
        16 * ((N : ℝ) / q + U * U + q) * Real.log (2 * U * U * q) * Real.log (U * U) ≤
      576 * S * Real.log N ^ 4 := by
  intro U S
  by_cases hN : 2 ≤ N
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hU_le : (U : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
    have hU_45 : (U : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
      hU_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    have hUU_45 : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by
      rw [Nat.cast_mul]
      calc (U : ℝ) * U ≤ (N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by gcongr
        _ = (N : ℝ) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
    have hUU_N : U * U ≤ N := by
      exact_mod_cast hUU_45.trans (Real.rpow_le_self_of_one_le hN1 (by norm_num))
    have hT1 := vaughan_typeI_term_le hqN hU_45 le_rfl
    have hT2 := vaughan_typeI_term_le hqN hUU_45 hUU_N
    rw [Nat.cast_mul, ← mul_assoc (2 : ℝ)] at hT2
    linarith
  · dsimp only [U]
    interval_cases N <;> norm_num

-- proof-specific: specializes the type II term of Vaughan's bound at `U = V = ⌊N^(2/5)⌋₊`
private theorem vaughan_typeII_le {N q : ℕ} (hqN : q ≤ N) :
    let U := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
    let S := (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)
    6 * ((Nat.log 2 N : ℝ) + 1) * √N * Real.log N *
        √(((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) * Real.log (2 * N * q)) ≤
      288 * S * Real.log N ^ 4 := by
  intro U S
  by_cases hN : 2 ≤ N
  · have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hL : (1 / 2 : ℝ) ≤ Real.log N :=
      (Real.one_half_le_log_two_add (r := (N : ℝ) - 2) (by linarith)).trans_eq
        (by rw [add_sub_cancel])
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 :=
      (Real.one_half_le_log_two_add (r := 0) le_rfl).trans_eq (by rw [add_zero])
    have hnatLog : (Nat.log 2 N : ℝ) + 1 ≤ 4 * Real.log N := by
      have hle := Real.natLog_le_log_div_log (b := 2) (c := 2) one_lt_two (by norm_num) N
      rw [le_div_iff₀ (by linarith)] at hle; nlinarith
    have hlogNq : Real.log (2 * N * q) ≤ 3 * Real.log N := by
      exact_mod_cast Real.log_natCast_mul_mul_le_three_mul_log hN le_rfl hqN
    have hsqrtLog : √(Real.log (2 * N * q)) ≤ 3 * Real.log N :=
      (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
    have hinner : √(N : ℝ) * √((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) ≤ 2 * S :=
      sqrt_typeII_inner_le N q
    have hL3 : Real.log N ^ 3 ≤ 2 * Real.log N ^ 4 := by
      have : 0 ≤ Real.log N ^ 3 := by positivity
      nlinarith
    rw [Real.sqrt_mul (by positivity)]
    calc 6 * ((Nat.log 2 N : ℝ) + 1) * √N * Real.log N *
          (√((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) * √(Real.log (2 * N * q)))
        = 6 * (((Nat.log 2 N : ℝ) + 1) * Real.log N * √(Real.log (2 * N * q))) *
            (√(N : ℝ) * √((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q)) := by ring
      _ ≤ 6 * ((4 * Real.log N) * Real.log N * (3 * Real.log N)) * (2 * S) := by gcongr
      _ = 144 * S * Real.log N ^ 3 := by ring
      _ ≤ 144 * S * (2 * Real.log N ^ 4) := by gcongr
      _ = 288 * S * Real.log N ^ 4 := by ring
  · interval_cases N <;> simp

/-! ### Vinogradov's minor-arc bound -/

/-- **Vinogradov's minor-arc bound (explicit constant).** For every `N`, `q ≥ 1`, integer `c`
coprime to `q`, and real `α` with `|α - c / q| ≤ q⁻²`,
`|S(α)| ≤ 896 (N / √q + N^(4/5) + √(N q)) (log N)⁴`. -/
theorem norm_primeExpSum_le_mul {N q : ℕ} {α : ℝ} {c : ℤ} (hq : 1 ≤ q)
    (hc : Int.gcd c q = 1) (hα : |α - c / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖primeExpSum N α‖ ≤
      896 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4 := by
  by_cases hN : 2 ≤ N
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hL : (1 / 2 : ℝ) ≤ Real.log N :=
      (Real.one_half_le_log_two_add (r := (N : ℝ) - 2) (by linarith)).trans_eq
        (by rw [add_sub_cancel])
    have hL4 : 1 ≤ 16 * Real.log N ^ 4 := by
      have h1 : (1 : ℝ) ≤ 2 * Real.log N := by linarith
      linarith [pow_le_pow_left₀ zero_le_one h1 4]
    set S : ℝ := (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)
    have hS0 : 0 ≤ S := by positivity
    have hpsi_le : ∀ {M : ℕ}, (M : ℝ) ≤ S → ψ M ≤ 32 * S * Real.log N ^ 4 := fun hM ↦ by
      have hpsi : ψ _ ≤ S * 2 := (Chebyshev.psi_le_mul_log_four (Nat.cast_nonneg _)).trans
        (mul_le_mul hM Real.log_four_le_two (Real.log_nonneg (by norm_num)) hS0)
      nlinarith
    rcases le_or_gt q N with hqN | hNq
    · set U : ℕ := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
      have hU : 0 < U := (Nat.one_le_floor_iff _).2 (Real.one_le_rpow hN1 (by norm_num))
      have hUS : (U : ℝ) ≤ S := by
        have hU_45 : (U : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
          (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
        have : 0 ≤ (N : ℝ) / √q := by positivity
        have : 0 ≤ √((N : ℝ) * q) := by positivity
        linarith
      have h_eq : primeExpSum N α = ∑ n ∈ Ioc 0 N, Λ n • expTwoPiI (n * α) := by
        rw [primeExpSum_def, ← Icc_add_one_left_eq_Ioc, zero_add]
        exact sum_congr rfl fun n _ ↦ (Complex.real_smul ..).symm
      have hv := norm_sum_vonMangoldt_smul_expTwoPiI_le (α := α) (a := c) hq hc hα hU hU N
      rw [← h_eq] at hv
      linarith [hpsi_le hUS, vaughan_typeI_le hqN, vaughan_typeII_le hqN]
    · have hlt : (N : ℝ) < q := by exact_mod_cast hNq
      have hN_sqrt : (N : ℝ) ≤ √(N * q) := Real.le_sqrt_of_sq_le (by nlinarith)
      have hNS : (N : ℝ) ≤ S := by
        have : 0 ≤ (N : ℝ) / √q := by positivity
        have : 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by positivity
        linarith
      have : 0 ≤ S * Real.log N ^ 4 := by positivity
      linarith [norm_primeExpSum_le_psi N α, hpsi_le hNS]
  · interval_cases N <;> simp

/-- **Vinogradov's minor-arc bound**, in Vaughan's form: there is an absolute constant `C` such
that for every `N`, `q ≥ 1`, integer `c` coprime to `q`, and real `α` with `|α - c / q| ≤ q⁻²`,
`|S(α)| ≤ C (N / √q + N^(4/5) + √(N q)) (log N)⁴`. -/
theorem norm_primeExpSum_le : ∃ C : ℝ, ∀ (N : ℕ) (α : ℝ) (c : ℤ) (q : ℕ),
    1 ≤ q → Int.gcd c q = 1 → |α - c / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖primeExpSum N α‖ ≤
        C * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4 :=
  ⟨896, fun _ _ _ _ hq hc hα ↦ norm_primeExpSum_le_mul hq hc hα⟩

/-! ### Minor-arc supremum bounds -/

/-- **Parametric minor-arc bound.** For every `Q > 0`, every `N`, and every `α ∈ minorArcs N Q`,
`|S(α)| ≤ 896 (2 N / √Q + N^(4/5)) (log N)⁴`. -/
theorem norm_primeExpSum_le_of_mem_minorArcs {N : ℕ} {Q α : ℝ} (hQ : 0 < Q)
    (hα : α ∈ minorArcs N Q) :
    ‖primeExpSum N α‖ ≤ 896 * (2 * (N : ℝ) / √Q + (N : ℝ) ^ (4 / 5 : ℝ)) * Real.log N ^ 4 := by
  by_cases hN : 2 ≤ N
  · obtain ⟨q, a, hqQ, hqN, hgcd, happrox⟩ :=
      exists_abs_sub_div_le_of_mem_minorArcs hQ (by omega) hα
    have hq1 : 1 ≤ q := Nat.succ_le_of_lt (by exact_mod_cast hQ.trans hqQ)
    have h1 : (N : ℝ) / √q ≤ (N : ℝ) / √Q :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.sqrt_pos.2 hQ) (Real.sqrt_le_sqrt hqQ.le)
    have h2 : √((N : ℝ) * q) ≤ (N : ℝ) / √Q := by
      rw [Real.sqrt_le_left (by positivity), Real.div_sqrt_sq hQ.le, sq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hqN (Nat.cast_nonneg N)
    refine (norm_primeExpSum_le_mul hq1 hgcd happrox).trans ?_
    have hsum : (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q) ≤
        2 * (N : ℝ) / √Q + (N : ℝ) ^ (4 / 5 : ℝ) := by
      linarith [mul_div_assoc (2 : ℝ) (N : ℝ) (√Q)]
    gcongr
  · interval_cases N <;> simp

/-- **Minor-arc supremum bound.** For every real `B` there is `C ≥ 0` such that for every `N` and
every `α ∈ minorArcs N ((log N)^B)`, `|S(α)| ≤ C N (log N)^(4 - B / 2)`. -/
theorem exists_norm_primeExpSum_le_of_mem_minorArcs (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (α : ℝ), α ∈ minorArcs N (Real.log N ^ B) →
      ‖primeExpSum N α‖ ≤ C * N * Real.log N ^ (4 - B / 2) := by
  set K : ℝ := if 0 ≤ B then (5 * B / 2) ^ (B / 2) else Real.log 2 ^ (B / 2)
  have hK0 : 0 ≤ K := by
    by_cases hB : 0 ≤ B <;> simp only [K, hB, ↓reduceIte] <;> positivity
  refine ⟨896 * (2 + K), by positivity, fun N α hα ↦ ?_⟩
  by_cases hN : 2 ≤ N
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    have hsqrtQ : √(Real.log N ^ B) = Real.log N ^ (B / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]; ring_nf
    have hlogK : Real.log N ^ (B / 2) ≤ K * (N : ℝ) ^ (1 / 5 : ℝ) := by
      by_cases hB : 0 ≤ B
      · simp only [K, hB, ↓reduceIte]
        have hlog := log_rpow_le_div_rpow_mul_rpow hN1 (by norm_num : (0 : ℝ) < 1 / 5)
          (by linarith : 0 ≤ B / 2)
        have hdiv : (B / 2) / (1 / 5 : ℝ) = 5 * B / 2 := by ring
        rwa [hdiv] at hlog
      · simp only [K, hB, ↓reduceIte]
        exact (Real.rpow_le_rpow_of_nonpos (Real.log_pos one_lt_two)
          (Real.log_le_log two_pos (by exact_mod_cast hN)) (by linarith)).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hN1 (by norm_num)))
    have h45 : (N : ℝ) ^ (4 / 5 : ℝ) ≤ K * (N : ℝ) / Real.log N ^ (B / 2) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
      calc (N : ℝ) ^ (4 / 5 : ℝ) * Real.log N ^ (B / 2)
          ≤ (N : ℝ) ^ (4 / 5 : ℝ) * (K * (N : ℝ) ^ (1 / 5 : ℝ)) := by gcongr
        _ = K * ((N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ)) := by ring
        _ = K * N := by rw [← Real.rpow_add (by positivity)]; norm_num
    have hpow4 : (Real.log N ^ (B / 2))⁻¹ * Real.log N ^ 4 = Real.log N ^ (4 - B / 2) := by
      rw [mul_comm, ← div_eq_mul_inv, Real.rpow_sub hL]; norm_num
    calc ‖primeExpSum N α‖
        ≤ 896 * (2 * (N : ℝ) / √(Real.log N ^ B) + (N : ℝ) ^ (4 / 5 : ℝ)) * Real.log N ^ 4 :=
          norm_primeExpSum_le_of_mem_minorArcs (Real.rpow_pos_of_pos hL B) hα
      _ ≤ 896 * (2 * (N : ℝ) / Real.log N ^ (B / 2) + K * N / Real.log N ^ (B / 2)) *
            Real.log N ^ 4 := by rw [hsqrtQ]; gcongr
      _ = 896 * (2 + K) * N * ((Real.log N ^ (B / 2))⁻¹ * Real.log N ^ 4) := by ring
      _ = 896 * (2 + K) * N * Real.log N ^ (4 - B / 2) := by rw [hpow4]
  · have h0 : primeExpSum N α = 0 := by interval_cases N <;> simp
    rw [h0, norm_zero]
    positivity

/-! ### Minor-arc cubic integral -/

/-- The integral of `‖S(α)‖²` over any subset `s` of `arcInterval N Q` is at most
`(log 4) N log N`. -/
theorem setIntegral_norm_primeExpSum_sq_le {N : ℕ} {Q : ℝ} {s : Set ℝ}
    (hs : s ⊆ arcInterval N Q) :
    ∫ α in s, ‖primeExpSum N α‖ ^ 2 ≤ Real.log 4 * N * Real.log N := by
  have hcont : Continuous fun α : ℝ ↦ ‖primeExpSum N α‖ ^ 2 := by fun_prop
  have hper : Function.Periodic (fun α : ℝ ↦ ‖primeExpSum N α‖ ^ 2) 1 :=
    (primeExpSum_periodic N).comp (fun z : ℂ ↦ ‖z‖ ^ 2)
  have hIcc : ∫ α in arcInterval N Q, ‖primeExpSum N α‖ ^ 2 =
      ∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2 := by
    rw [arcInterval_eq_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : Q / N ≤ 1 + Q / N),
      add_comm (1 : ℝ), hper.intervalIntegral_add_eq (Q / N) 0, zero_add]
  have hint : IntegrableOn (fun α : ℝ ↦ ‖primeExpSum N α‖ ^ 2) (arcInterval N Q) := by
    rw [arcInterval_eq_Icc]
    exact hcont.integrableOn_Icc
  calc ∫ α in s, ‖primeExpSum N α‖ ^ 2
      ≤ ∫ α in arcInterval N Q, ‖primeExpSum N α‖ ^ 2 :=
        setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ hs)
    _ = ∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2 := hIcc
    _ ≤ Real.log 4 * N * Real.log N := integral_norm_sq_primeExpSum_le N

/-- **Parseval-to-cubic bridge.** If `‖S(α)‖ ≤ M` on a subset `s ⊆ arcInterval N Q` with `0 ≤ M`,
then `∫ α in s, ‖S(α)‖³ dα ≤ M (log 4) N log N`. -/
theorem setIntegral_norm_primeExpSum_pow_three_le_of_forall_le {N : ℕ} {Q M : ℝ} {s : Set ℝ}
    (hs : s ⊆ arcInterval N Q) (hM0 : 0 ≤ M) (hM : ∀ α ∈ s, ‖primeExpSum N α‖ ≤ M) :
    ∫ α in s, ‖primeExpSum N α‖ ^ 3 ≤ M * (Real.log 4 * N * Real.log N) := by
  have hcont2 : Continuous fun α : ℝ ↦ ‖primeExpSum N α‖ ^ 2 := by fun_prop
  have hs' : s ⊆ Icc (Q / N) (1 + Q / N) := by rwa [← arcInterval_eq_Icc]
  have hint2 : IntegrableOn (fun α : ℝ ↦ M * ‖primeExpSum N α‖ ^ 2) s :=
    (hcont2.integrableOn_Icc.mono_set hs').const_mul M
  calc ∫ α in s, ‖primeExpSum N α‖ ^ 3
      ≤ ∫ α in s, M * ‖primeExpSum N α‖ ^ 2 := by
        refine setIntegral_mono_of_nonneg (fun _ _ ↦ pow_nonneg (norm_nonneg _) 3) ?_ hint2
        intro α hα
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (hM α hα) (sq_nonneg _)
    _ = M * ∫ α in s, ‖primeExpSum N α‖ ^ 2 := integral_const_mul M _
    _ ≤ M * (Real.log 4 * N * Real.log N) :=
        mul_le_mul_of_nonneg_left (setIntegral_norm_primeExpSum_sq_le hs) hM0

/-- **Minor-arc cubic integral bound.** For every real `B` there is `C ≥ 0` such that for every
`N`, `∫ α in minorArcs N ((log N)^B), ‖S(α)‖³ dα ≤ C N² (log N)^(5 - B / 2)`. -/
theorem exists_setIntegral_norm_primeExpSum_pow_three_le_minorArcs (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∫ α in minorArcs N (Real.log N ^ B), ‖primeExpSum N α‖ ^ 3 ≤
        C * (N : ℝ) ^ 2 * Real.log N ^ (5 - B / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_primeExpSum_le_of_mem_minorArcs B
  refine ⟨C * Real.log 4, mul_nonneg hC0 (Real.log_nonneg (by norm_num)), fun N ↦ ?_⟩
  by_cases hN : 2 ≤ N
  · have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    have hM0 : 0 ≤ C * N * Real.log N ^ (4 - B / 2) := by positivity
    calc ∫ α in minorArcs N (Real.log N ^ B), ‖primeExpSum N α‖ ^ 3
        ≤ (C * N * Real.log N ^ (4 - B / 2)) * (Real.log 4 * N * Real.log N) :=
          setIntegral_norm_primeExpSum_pow_three_le_of_forall_le minorArcs_subset_arcInterval
            hM0 (hC N)
      _ = C * Real.log 4 * (N : ℝ) ^ 2 * (Real.log N ^ (4 - B / 2) * Real.log N) := by ring
      _ = C * Real.log 4 * (N : ℝ) ^ 2 * Real.log N ^ (5 - B / 2) := by
          rw [← Real.rpow_add_one hL.ne']
          ring_nf
  · have h0 : ∀ α, ‖primeExpSum N α‖ ^ 3 = 0 := fun α ↦ by
      have : primeExpSum N α = 0 := by interval_cases N <;> simp
      simp [this]
    simp_rw [h0, integral_zero]
    positivity

/-- **Minor-arc integral of `S(α)³ e(-Nα)`.** For every real `B` there is `C ≥ 0` such that for
every `N`, `‖∫ α in minorArcs N ((log N)^B), S(α)³ e(-Nα) dα‖ ≤ C N² (log N)^(5 - B / 2)`. -/
theorem exists_norm_setIntegral_primeExpSum_pow_three_mul_le_minorArcs (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖∫ α in minorArcs N (Real.log N ^ B),
          primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ ≤
        C * (N : ℝ) ^ 2 * Real.log N ^ (5 - B / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_setIntegral_norm_primeExpSum_pow_three_le_minorArcs B
  refine ⟨C, hC0, fun N ↦ ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm : ∀ α : ℝ, ‖primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ =
      ‖primeExpSum N α‖ ^ 3 := fun α ↦ by simp [norm_expTwoPiI]
  simp_rw [hnorm]
  exact hC N

end TauCeti
