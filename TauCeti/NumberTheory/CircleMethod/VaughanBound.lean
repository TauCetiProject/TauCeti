/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.ArithmeticFunction.Vaughan
public import TauCeti.NumberTheory.CircleMethod.BilinearSum
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.NumberTheory.ArithmeticFunction.Moebius

/-!
# Vaughan's bound for `∑ Λ(n) e(nα)`

For `α` close to a reduced fraction, `|α - a / q| ≤ q⁻²` with `gcd(a, q) = 1`, this file bounds
the exponential sum over primes `∑_{0 < n ≤ N} Λ(n) e(nα)` for arbitrary cutoffs `U, V ≥ 1`
(`TauCeti.norm_sum_vonMangoldt_smul_expTwoPiI_le`):

```text
|∑_{n ≤ N} Λ(n) e(nα)| ≤ ψ(V) + 32 (N/q + U + q) log(2Uq) log N
    + 16 (N/q + UV + q) log(2UVq) log(UV)
    + 6 (log₂ N + 1) √N log N ((N/U + N/V + N/q + q) log(2Nq))^(1/2),
```

where `log₂ N` is `Nat.log 2 N`. With `U = V = ⌊N^(2/5)⌋` and `q ≤ N` every term is at most a
constant times `(N q^(-1/2) + N^(4/5) + (Nq)^(1/2)) (log N)⁴`, which is Vinogradov's bound on the
minor arcs.

The proof runs through the type I–type II decomposition of Vaughan's identity,
`TauCeti.SieveVaughan.sum_Ioc_vonMangoldt_smul_eq_typeI_add_typeII`, with the weight
`w(n) = e(nα)`. Its three pieces are bounded separately.

* The short sum `∑_{n ≤ min(N, V)} Λ(n) e(nα)` is at most `ψ(V)`.
* The type I piece `∑_{m ≤ M} μ(m) ∑_{V < ℓ ≤ N/m} λ_V(ℓ) e(mℓα)`
  (`TauCeti.norm_typeI_vaughan_le`). Writing `λ_V(ℓ) = log ℓ - ∑_{d ∣ ℓ, d ≤ V} Λ(d)`, the
  logarithmic part is handled by partial summation in `ℓ`
  (`TauCeti.norm_sum_Ioc_log_smul_expTwoPiI_le`) and the type I bound
  `TauCeti.sum_min_inv_distInt_le` over `m ≤ M`. In the other part the variable `d ≤ V` is
  merged with `m` into `r = md ≤ MV`, with total weight `∑_{d ∣ r} Λ(d) = log r`, and the type I
  bound is applied over `r ≤ MV`.
* The type II piece `∑_{U < m ≤ N/(V+1)} μ(m) ∑_{V < ℓ ≤ N/m} λ_V(ℓ) e(mℓα)`
  (`TauCeti.norm_typeII_vaughan_le`). It is split into the dyadic blocks `2^j U < m ≤ 2^(j+1) U`,
  and each block is bounded by the bilinear estimate `TauCeti.norm_typeII_le`, with the
  coefficient energies `∑ μ(m)² ≤ M` and `∑_{ℓ ≤ L} λ_V(ℓ)² ≤ L (log L)²`.

As in `TauCeti.norm_sum_expTwoPiI_le`, the minimum `min(X, 1 / ‖x‖)` takes the value `X` when
`‖x‖ = 0`.

## References

* R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*, C. R. Acad. Sci. Paris
  Sér. A 285 (1977), 981–983.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapter 25.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  §13.5.
-/

public section

noncomputable section

namespace TauCeti

open Finset ArithmeticFunction SieveVaughan
open scoped ArithmeticFunction.Moebius

/-! ### The type I piece -/

/-- The logarithmic type I sum: `|∑_{0 < ℓ ≤ N/m} log ℓ · e(mℓα)| ≤ 2 log N · min(N/m, 1/‖mα‖)`. -/
private theorem norm_sum_Ioc_log_smul_expTwoPiI_mul_le (α : ℝ) (m N : ℕ) :
    ‖∑ ℓ ∈ Ioc 0 (N / m), Real.log ℓ • expTwoPiI ((m * ℓ : ℕ) * α)‖ ≤
      2 * Real.log N * if distInt (m * α) = 0 then (N : ℝ) / m
        else min ((N : ℝ) / m) (distInt (m * α))⁻¹ := by
  have h := norm_sum_Ioc_log_smul_expTwoPiI_le (Nat.cast_div_le (m := N) (n := m)) (m * α)
  have hsum : ∑ ℓ ∈ Ioc 0 (N / m), Real.log ℓ • expTwoPiI ((m * ℓ : ℕ) * α) =
      ∑ ℓ ∈ Ioc 0 (N / m), Real.log ℓ • expTwoPiI (ℓ * (m * α)) :=
    sum_congr rfl fun ℓ _ ↦ by push_cast; ring_nf
  rw [hsum]
  refine h.trans (mul_le_mul_of_nonneg_right ?_
    (ite_min_inv_distInt_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
  rcases Nat.eq_zero_or_pos (N / m) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero, mul_zero]
    exact mul_nonneg zero_le_two (Real.log_natCast_nonneg N)
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast h0)
      (by exact_mod_cast Nat.div_le_self N m)) zero_le_two

/-- The short-divisor type I sum: for `m` fixed,
`|∑_{0 < d ≤ V} Λ(d) ∑_{0 < k ≤ N/m/d} e(mdkα)| ≤ ∑_{0 < d ≤ V} Λ(d) min(N/(md), 1/‖mdα‖)`. -/
private theorem norm_sum_Ioc_vonMangoldt_smul_sum_expTwoPiI_le (α : ℝ) (m V N : ℕ) :
    ‖∑ d ∈ Ioc 0 V, Λ d • ∑ k ∈ Ioc 0 (N / m / d), expTwoPiI ((m * (d * k) : ℕ) * α)‖ ≤
      ∑ d ∈ Ioc 0 V, Λ d * if distInt ((m * d : ℕ) * α) = 0 then (N : ℝ) / (m * d : ℕ)
        else min ((N : ℝ) / (m * d : ℕ)) (distInt ((m * d : ℕ) * α))⁻¹ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg vonMangoldt_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
  rw [Nat.div_div_eq_div_mul]
  have hY : ((N / (m * d) - 0 : ℕ) : ℝ) ≤ (N : ℝ) / (m * d : ℕ) := by
    rw [Nat.sub_zero]
    exact Nat.cast_div_le
  have h := norm_sum_Ioc_expTwoPiI_le_ite_min_inv_distInt hY ((m * d : ℕ) * α)
  refine (le_of_eq (congrArg norm (sum_congr rfl fun k _ ↦ congrArg expTwoPiI ?_))).trans h
  push_cast
  ring

/-- The short-divisor type I sums, summed over `m ≤ M`: merging `m` and `d` into `r = md ≤ MV`
and applying the type I bound over `r` gives at most
`16 (N/q + MV + q) log(2MVq) log(MV)`. -/
private theorem sum_norm_sum_Ioc_vonMangoldt_smul_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 0 < q)
    (ha : Int.gcd a q = 1) (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (M V N : ℕ) :
    ∑ m ∈ Ioc 0 M,
        ‖∑ d ∈ Ioc 0 V, Λ d • ∑ k ∈ Ioc 0 (N / m / d), expTwoPiI ((m * (d * k) : ℕ) * α)‖ ≤
      16 * ((N : ℝ) / q + M * V + q) * Real.log (2 * M * V * q) * Real.log (M * V) := by
  set G : ℕ → ℝ := fun r ↦ if distInt (r * α) = 0 then (N : ℝ) / r
    else min ((N : ℝ) / r) (distInt (r * α))⁻¹
  have hG0 (r : ℕ) : 0 ≤ G r := ite_min_inv_distInt_nonneg (by positivity)
  calc _ ≤ ∑ m ∈ Ioc 0 M, ∑ d ∈ Ioc 0 V, Λ d * G (m * d) :=
        sum_le_sum fun m _ ↦ norm_sum_Ioc_vonMangoldt_smul_sum_expTwoPiI_le α m V N
    _ ≤ ∑ r ∈ Ioc 0 (M * V), Real.log r * G r := sum_Ioc_sum_Ioc_vonMangoldt_mul_le M V hG0
    _ ≤ ∑ r ∈ Ioc 0 (M * V), Real.log (M * V) * G r := by
        refine sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right ?_ (hG0 r)
        rw [mem_Ioc] at hr
        exact_mod_cast Real.log_le_log (by exact_mod_cast hr.1) (by exact_mod_cast hr.2)
    _ = Real.log (M * V) * ∑ r ∈ Icc 1 (M * V), G r := by
        rw [mul_sum, ← Icc_add_one_left_eq_Ioc, zero_add]
    _ ≤ Real.log (M * V) *
          (16 * ((N : ℝ) / q + (M * V : ℕ) + q) * Real.log (2 * (M * V : ℕ) * q)) :=
        mul_le_mul_of_nonneg_left (sum_min_inv_distInt_le hq ha hα (M * V) (Nat.cast_nonneg N))
          (by exact_mod_cast Real.log_natCast_nonneg (M * V))
    _ = 16 * ((N : ℝ) / q + M * V + q) * Real.log (2 * M * V * q) * Real.log (M * V) := by
        push_cast
        rw [← mul_assoc (2 : ℝ)]
        ring

/-- **The type I piece of Vaughan's identity.** If `|α - a / q| ≤ q⁻²` with `q ≥ 1` and
`gcd(a, q) = 1`, then for all natural `M`, `V` and `N`,
`|∑_{0 < m ≤ M} μ(m) ∑_{V < ℓ ≤ N/m} λ_V(ℓ) e(mℓα)|` is at most
`32 (N/q + M + q) log(2Mq) log N + 16 (N/q + MV + q) log(2MVq) log(MV)`. -/
theorem norm_typeI_vaughan_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 0 < q) (ha : Int.gcd a q = 1)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (M V N : ℕ) :
    ‖∑ m ∈ Ioc 0 M, (μ m : ℝ) • ∑ ℓ ∈ Ioc V (N / m),
        incompleteLog V ℓ • expTwoPiI ((m * ℓ : ℕ) * α)‖ ≤
      32 * ((N : ℝ) / q + M + q) * Real.log (2 * M * q) * Real.log N +
        16 * ((N : ℝ) / q + M * V + q) * Real.log (2 * M * V * q) * Real.log (M * V) := by
  set G : ℕ → ℝ := fun r ↦ if distInt (r * α) = 0 then (N : ℝ) / r
    else min ((N : ℝ) / r) (distInt (r * α))⁻¹
  set P₁ : ℕ → ℂ := fun m ↦ ∑ ℓ ∈ Ioc 0 (N / m), Real.log ℓ • expTwoPiI ((m * ℓ : ℕ) * α)
  set P₂ : ℕ → ℂ := fun m ↦
    ∑ d ∈ Ioc 0 V, Λ d • ∑ k ∈ Ioc 0 (N / m / d), expTwoPiI ((m * (d * k) : ℕ) * α)
  -- Split `λ_V = log - ∑_{d ≤ V} Λ(d)` inside each inner sum.
  have hsplit (m : ℕ) : ∑ ℓ ∈ Ioc V (N / m), incompleteLog V ℓ • expTwoPiI ((m * ℓ : ℕ) * α) =
      P₁ m - P₂ m := by
    rw [sum_Ioc_incompleteLog_smul_eq_sub V (N / m) fun ℓ ↦ expTwoPiI ((m * ℓ : ℕ) * α)]
  simp only [hsplit]
  -- The logarithmic part, by the type I bound over `m ≤ M`.
  have h₁ : ∑ m ∈ Ioc 0 M, ‖P₁ m‖ ≤
      32 * ((N : ℝ) / q + M + q) * Real.log (2 * M * q) * Real.log N := by
    calc ∑ m ∈ Ioc 0 M, ‖P₁ m‖ ≤ ∑ m ∈ Icc 1 M, 2 * Real.log N * G m := by
          rw [← Icc_add_one_left_eq_Ioc]
          exact sum_le_sum fun m _ ↦ norm_sum_Ioc_log_smul_expTwoPiI_mul_le α m N
      _ = 2 * Real.log N * ∑ m ∈ Icc 1 M, G m := by rw [mul_sum]
      _ ≤ 2 * Real.log N * (16 * ((N : ℝ) / q + M + q) * Real.log (2 * M * q)) :=
          mul_le_mul_of_nonneg_left (sum_min_inv_distInt_le hq ha hα M (Nat.cast_nonneg N))
            (mul_nonneg zero_le_two (Real.log_natCast_nonneg N))
      _ = 32 * ((N : ℝ) / q + M + q) * Real.log (2 * M * q) * Real.log N := by ring
  have h₂ := sum_norm_sum_Ioc_vonMangoldt_smul_le hq ha hα M V N
  calc ‖∑ m ∈ Ioc 0 M, (μ m : ℝ) • (P₁ m - P₂ m)‖ ≤ ∑ m ∈ Ioc 0 M, (‖P₁ m‖ + ‖P₂ m‖) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_sub_le _ _)
        rw [Real.norm_eq_abs, ← Int.cast_abs]
        exact_mod_cast abs_moebius_le_one
    _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add h₁ h₂

/-! ### The type II piece -/

/-- Above `m = N / (V + 1)` the inner sum of the type II piece is empty: there `N / m ≤ V`. -/
private theorem sum_Ioc_incompleteLog_smul_expTwoPiI_eq_zero (α : ℝ) {N V m : ℕ}
    (h : N / (V + 1) < m) :
    ∑ ℓ ∈ Ioc V (N / m), incompleteLog V ℓ • expTwoPiI ((m * ℓ : ℕ) * α) = 0 := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt h
  rw [Nat.div_lt_iff_lt_mul V.succ_pos] at h
  rw [Ioc_eq_empty_of_le (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm).2 (by rwa [mul_comm]))),
    sum_empty]

/-- The type II piece over a range of `m` as a bilinear form with coefficients `a(m) = μ(m)` and
`b(ℓ) = λ_V(ℓ)`, in the shape of `TauCeti.norm_typeII_le`. -/
private theorem sum_Ioc_moebius_smul_eq_sum_sum_mul (α : ℝ) (s : Finset ℕ) (V N : ℕ) :
    ∑ m ∈ s, (μ m : ℝ) • ∑ ℓ ∈ Ioc V (N / m), incompleteLog V ℓ • expTwoPiI ((m * ℓ : ℕ) * α) =
      ∑ m ∈ s, ∑ ℓ ∈ Ioc 0 (N / m),
        ((μ m : ℤ) : ℂ) * (incompleteLog V ℓ : ℂ) * expTwoPiI (α * m * ℓ) := by
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← sum_Ioc_zero_incompleteLog_smul, smul_sum]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [Complex.real_smul, Complex.real_smul, ← mul_assoc]
  push_cast
  ring_nf

/-- The coefficient energy of `λ_V` on `0 < ℓ ≤ N / M`: `∑ λ_V(ℓ)² ≤ (N / M) (log N)²`. -/
private theorem sum_Ioc_norm_incompleteLog_sq_le (V N M : ℕ) :
    ∑ ℓ ∈ Ioc 0 (N / M), ‖(incompleteLog V ℓ : ℂ)‖ ^ 2 ≤ (N : ℝ) / M * Real.log N ^ 2 := by
  have h := sum_Ioc_incompleteLog_sq_le V 0 (N / M)
  rw [Nat.sub_zero] at h
  refine le_of_eq_of_le (sum_congr rfl fun ℓ _ ↦ ?_) (h.trans ?_)
  · rw [Complex.norm_real, Real.norm_of_nonneg incompleteLog_nonneg]
  · have hlog : Real.log (N / M : ℕ) ≤ Real.log N := by
      rcases Nat.eq_zero_or_pos (N / M) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg N
      · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.div_le_self N M)
    exact mul_le_mul Nat.cast_div_le (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2)
      (sq_nonneg _) (by positivity)

/-- One dyadic block of the type II piece, by the bilinear bound `TauCeti.norm_typeII_le` and the
coefficient energies `∑ μ(m)² ≤ M` and `∑_{ℓ ≤ N/M} λ_V(ℓ)² ≤ (N/M) (log N)²`. -/
private theorem norm_typeII_vaughan_block_le {α : ℝ} {c : ℤ} {q : ℕ} (hq : 0 < q)
    (hc : Int.gcd c q = 1) (hα : |α - c / q| ≤ 1 / (q : ℝ) ^ 2) {U V M : ℕ} (hU : 0 < U)
    (hV : 0 < V) (hUM : U ≤ M) (N : ℕ) :
    ‖∑ m ∈ Ioc M (2 * M), (μ m : ℝ) • ∑ ℓ ∈ Ioc V (N / m),
        incompleteLog V ℓ • expTwoPiI ((m * ℓ : ℕ) * α)‖ ≤
      6 * √N * Real.log N * √(((N : ℝ) / U + N / V + N / q + q) * Real.log (2 * N * q)) := by
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hlog2Nq : 0 ≤ Real.log (2 * N * q) := by exact_mod_cast Real.log_natCast_nonneg (2 * N * q)
  rcases le_or_gt (N / (V + 1)) M with hBM | hMB
  · -- Every inner range `V < ℓ ≤ N / m` is empty.
    rw [sum_eq_zero fun m hm ↦ ?_, norm_zero]
    · positivity
    · rw [sum_Ioc_incompleteLog_smul_expTwoPiI_eq_zero α (hBM.trans_lt (mem_Ioc.1 hm).1),
        smul_zero]
  have hM : 0 < M := hU.trans_le hUM
  have hMV : (M : ℝ) ≤ N / V := by
    have h₁ : (M : ℝ) ≤ N / (V + 1) :=
      (Nat.cast_le.2 hMB.le).trans (by exact_mod_cast Nat.cast_div_le (m := N) (n := V + 1))
    exact h₁.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by exact_mod_cast hV)
      (by linarith))
  have ha : ∑ m ∈ Ioc M (2 * M), ‖((μ m : ℤ) : ℂ)‖ ^ 2 ≤ M := by
    have h := sum_Ioc_moebius_sq_le (R := ℝ) M (2 * M)
    rw [show 2 * M - M = M by omega] at h
    refine le_of_eq_of_le (sum_congr rfl fun m _ ↦ ?_) h
    rw [Complex.norm_intCast, sq_abs]
  have hK : ((N : ℝ) / M + M + N / q + q) * Real.log (2 * N * q) ≤
      ((N : ℝ) / U + N / V + N / q + q) * Real.log (2 * N * q) := by
    refine mul_le_mul_of_nonneg_right ?_ hlog2Nq
    have : (N : ℝ) / M ≤ N / U :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by exact_mod_cast hU)
        (by exact_mod_cast hUM)
    linarith
  have hsqrt : √(M : ℝ) * √((N : ℝ) / M * Real.log N ^ 2) = √N * Real.log N := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg M), ← mul_assoc,
      mul_div_cancel₀ _ (by exact_mod_cast hM.ne'), Real.sqrt_mul (Nat.cast_nonneg N),
      Real.sqrt_sq hlogN]
  rw [sum_Ioc_moebius_smul_eq_sum_sum_mul]
  refine (norm_typeII_le hq hc hα M N _ _).trans ?_
  calc 6 * √(∑ m ∈ Ioc M (2 * M), ‖((μ m : ℤ) : ℂ)‖ ^ 2) *
        √(∑ ℓ ∈ Ioc 0 (N / M), ‖(incompleteLog V ℓ : ℂ)‖ ^ 2) *
        √(((N : ℝ) / M + M + N / q + q) * Real.log (2 * N * q))
      ≤ 6 * √(M : ℝ) * √((N : ℝ) / M * Real.log N ^ 2) *
          √(((N : ℝ) / U + N / V + N / q + q) * Real.log (2 * N * q)) := by
        gcongr
        exact sum_Ioc_norm_incompleteLog_sq_le V N M
    _ = 6 * √N * Real.log N * √(((N : ℝ) / U + N / V + N / q + q) * Real.log (2 * N * q)) := by
        rw [mul_assoc 6, hsqrt, ← mul_assoc]

/-- **The type II piece of Vaughan's identity.** If `|α - c / q| ≤ q⁻²` with `q ≥ 1` and
`gcd(c, q) = 1`, then for `U, V ≥ 1` and every `N`,
`|∑_{U < m ≤ N/(V+1)} μ(m) ∑_{V < ℓ ≤ N/m} λ_V(ℓ) e(mℓα)|` is at most
`6 (log₂ N + 1) √N log N ((N/U + N/V + N/q + q) log(2Nq))^(1/2)`, where `log₂ N` is
`Nat.log 2 N`, the number of dyadic blocks less one. -/
theorem norm_typeII_vaughan_le {α : ℝ} {c : ℤ} {q : ℕ} (hq : 0 < q) (hc : Int.gcd c q = 1)
    (hα : |α - c / q| ≤ 1 / (q : ℝ) ^ 2) {U V : ℕ} (hU : 0 < U) (hV : 0 < V) (N : ℕ) :
    ‖∑ m ∈ Ioc U (N / (V + 1)), (μ m : ℝ) • ∑ ℓ ∈ Ioc V (N / m),
        incompleteLog V ℓ • expTwoPiI ((m * ℓ : ℕ) * α)‖ ≤
      6 * (Nat.log 2 N + 1) * √N * Real.log N *
        √(((N : ℝ) / U + N / V + N / q + q) * Real.log (2 * N * q)) := by
  set f : ℕ → ℂ := fun m ↦ (μ m : ℝ) • ∑ ℓ ∈ Ioc V (N / m),
    incompleteLog V ℓ • expTwoPiI ((m * ℓ : ℕ) * α)
  set J := Nat.log 2 N + 1
  -- Extend the range to `2^J U > N`; the added terms vanish.
  have hext : ∑ m ∈ Ioc U (N / (V + 1)), f m = ∑ m ∈ Ioc U (2 ^ J * U), f m := by
    have hJ : N / (V + 1) ≤ 2 ^ J * U :=
      (Nat.div_le_self N _).trans ((Nat.lt_pow_succ_log_self one_lt_two N).le.trans
        (Nat.le_mul_of_pos_right _ hU))
    refine sum_subset (Ioc_subset_Ioc_right hJ) fun m hm hm' ↦ ?_
    simp only [mem_Ioc, not_and, not_le] at hm hm'
    simp only [f]
    rw [sum_Ioc_incompleteLog_smul_expTwoPiI_eq_zero α (hm' hm.1), smul_zero]
  rw [hext, sum_Ioc_two_pow_mul_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun j _ ↦ norm_typeII_vaughan_block_le hq hc hα hU hV
    (Nat.le_mul_of_pos_left U (by positivity)) N).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast [J]
  ring

/-! ### Vaughan's bound -/

/-- The bound of `TauCeti.norm_typeI_vaughan_le` is monotone in `M` on `M ≤ U`, for `U, V ≥ 1`. -/
private theorem typeI_bound_le_of_le {q U V M : ℕ} (hq : 0 < q) (hU : 0 < U) (hV : 0 < V)
    (hMU : M ≤ U) (N : ℕ) :
    32 * ((N : ℝ) / q + M + q) * Real.log (2 * M * q) * Real.log N +
        16 * ((N : ℝ) / q + M * V + q) * Real.log (2 * M * V * q) * Real.log (M * V) ≤
      32 * ((N : ℝ) / q + U + q) * Real.log (2 * U * q) * Real.log N +
        16 * ((N : ℝ) / q + U * V + q) * Real.log (2 * U * V * q) * Real.log (U * V) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have hlogU : 0 ≤ Real.log (2 * U * q) := Real.log_nonneg (by nlinarith)
  have hlogUV : 0 ≤ Real.log (2 * U * V * q) :=
    Real.log_nonneg (by nlinarith [mul_le_mul hU1 hV1 zero_le_one (by linarith)])
  have hlogUV' : 0 ≤ Real.log (U * V) := Real.log_nonneg (by nlinarith)
  rcases Nat.eq_zero_or_pos M with hM0 | hM0
  · rw [hM0]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.log_zero, add_zero]
    positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hMU' : (M : ℝ) ≤ U := by exact_mod_cast hMU
  have hMVUV : (M : ℝ) * V ≤ U * V := mul_le_mul_of_nonneg_right hMU' (by linarith)
  have hMV1 : (1 : ℝ) ≤ M * V := by nlinarith
  have t₁ : ((N : ℝ) / q + M + q) * Real.log (2 * M * q) ≤
      ((N : ℝ) / q + U + q) * Real.log (2 * U * q) :=
    mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by gcongr))
      (Real.log_nonneg (by nlinarith)) (by positivity)
  have t₂ : ((N : ℝ) / q + M * V + q) * Real.log (2 * M * V * q) ≤
      ((N : ℝ) / q + U * V + q) * Real.log (2 * U * V * q) :=
    mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by gcongr))
      (Real.log_nonneg (by nlinarith)) (by positivity)
  have t₃ : Real.log (M * V) ≤ Real.log (U * V) := Real.log_le_log (by positivity) hMVUV
  calc 32 * ((N : ℝ) / q + M + q) * Real.log (2 * M * q) * Real.log N +
        16 * ((N : ℝ) / q + M * V + q) * Real.log (2 * M * V * q) * Real.log (M * V)
      = 32 * (((N : ℝ) / q + M + q) * Real.log (2 * M * q)) * Real.log N +
          16 * (((N : ℝ) / q + M * V + q) * Real.log (2 * M * V * q)) *
            Real.log (M * V) := by ring
    _ ≤ 32 * (((N : ℝ) / q + U + q) * Real.log (2 * U * q)) * Real.log N +
          16 * (((N : ℝ) / q + U * V + q) * Real.log (2 * U * V * q)) *
            Real.log (U * V) := by
        have := Real.log_nonneg hMV1
        gcongr
    _ = 32 * ((N : ℝ) / q + U + q) * Real.log (2 * U * q) * Real.log N +
          16 * ((N : ℝ) / q + U * V + q) * Real.log (2 * U * V * q) * Real.log (U * V) := by
        ring

/-- **Vaughan's bound** for the exponential sum over primes. If `|α - a / q| ≤ q⁻²` with `q ≥ 1`
and `gcd(a, q) = 1`, then for all cutoffs `U, V ≥ 1` and every `N`, `|∑_{0 < n ≤ N} Λ(n) e(nα)|`
is at most
`ψ(V) + 32 (N/q + U + q) log(2Uq) log N + 16 (N/q + UV + q) log(2UVq) log(UV)
  + 6 (log₂ N + 1) √N log N ((N/U + N/V + N/q + q) log(2Nq))^(1/2)`,
where `log₂ N` is `Nat.log 2 N`. -/
theorem norm_sum_vonMangoldt_smul_expTwoPiI_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 0 < q)
    (ha : Int.gcd a q = 1) (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {U V : ℕ} (hU : 0 < U)
    (hV : 0 < V) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, Λ n • expTwoPiI (n * α)‖ ≤
      Chebyshev.psi V + (32 * ((N : ℝ) / q + U + q) * Real.log (2 * U * q) * Real.log N +
        16 * ((N : ℝ) / q + U * V + q) * Real.log (2 * U * V * q) * Real.log (U * V)) +
        6 * (Nat.log 2 N + 1) * √N * Real.log N *
          √(((N : ℝ) / U + N / V + N / q + q) * Real.log (2 * N * q)) := by
  rw [sum_Ioc_vonMangoldt_smul_eq_typeI_add_typeII U V N fun n ↦ expTwoPiI (n * α)]
  refine norm_add₃_le.trans (add_le_add_three ?_ ?_ (norm_typeII_vaughan_le hq ha hα hU hV N))
  · -- The short sum is at most `ψ(V)`.
    calc ‖∑ n ∈ Ioc 0 (min N V), Λ n • expTwoPiI (n * α)‖ ≤ ∑ n ∈ Ioc 0 (min N V), Λ n := by
          refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun n _ ↦ ?_)
          rw [norm_smul, norm_expTwoPiI, mul_one, Real.norm_of_nonneg vonMangoldt_nonneg]
      _ ≤ ∑ n ∈ Ioc 0 V, Λ n := sum_le_sum_of_subset_of_nonneg
          (Ioc_subset_Ioc_right (min_le_right N V)) fun _ _ _ ↦ vonMangoldt_nonneg
      _ = Chebyshev.psi V := by rw [Chebyshev.psi, Nat.floor_natCast]
  · -- The type I piece, with `M = min(U, N/(V+1)) ≤ U`.
    exact (norm_typeI_vaughan_le hq ha hα _ V N).trans
      (typeI_bound_le_of_le hq hU hV (min_le_left U (N / (V + 1))) N)

end TauCeti
