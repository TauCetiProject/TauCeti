/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Analysis.InnerProductSpace.InfiniteSum
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.Analysis.SpecificLimits.ExponentialSeries

/-!
# Exponential series of skew-symmetric sequences

Let `u v : ℕ → F` be sequences in an inner product space with `⟪u m, v (n + 1)⟫ = -⟪u (m + 1), v n⟫`
for all `m` and `n`. The orbits `u n = Tⁿ x` and `v n = Tⁿ y` of a skew-symmetric, possibly
unbounded and only partially defined operator `T` satisfy this relation, and
`∑ tⁿ / n! u (n + k)` is then the exponential series of `exp (t T) Tᵏ x`. The relation passes to
such series, and where the exponential series converge absolutely they preserve inner products and
norms.

## Main results

* `Summable.inner_tsum_pow_div_factorial_smul_comp_add`: the exponential series preserve inner
  products.
* `Summable.norm_tsum_pow_div_factorial_smul_comp_add`: the exponential series preserve norms.
* `Summable.inner_tsum_smul_comp_add_succ`: series with arbitrary coefficients in the shifted
  sequences satisfy the skew-symmetry relation again.
-/

public section

open Finset
open scoped InnerProductSpace Nat

variable {𝕜 F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {u v : ℕ → F}

/-- Moving all applications of a skew-symmetric operator to the right entry. -/
private theorem inner_eq_neg_one_pow_mul
    (huv : ∀ m n, ⟪u m, v (n + 1)⟫_𝕜 = -⟪u (m + 1), v n⟫_𝕜) (m n : ℕ) :
    ⟪u m, v n⟫_𝕜 = (-1) ^ m * ⟪u 0, v (m + n)⟫_𝕜 := by
  induction m generalizing n with
  | zero => rw [pow_zero, one_mul, Nat.zero_add]
  | succ m ih =>
    rw [← neg_eq_iff_eq_neg.2 (huv m n), ih (n + 1), show m + (n + 1) = m + 1 + n by lia, pow_succ]
    ring

/-- The terms of degree `N` in the Cauchy product of two exponential series cancel for `N ≠ 0`. -/
private theorem sum_antidiagonal_inner_pow_div_factorial_smul
    (huv : ∀ m n, ⟪u m, v (n + 1)⟫_𝕜 = -⟪u (m + 1), v n⟫_𝕜) (t : ℝ) (N : ℕ) :
    ∑ p ∈ antidiagonal N, ⟪((t ^ p.1 / p.1 ! : ℝ) : 𝕜) • u p.1,
      ((t ^ p.2 / p.2 ! : ℝ) : 𝕜) • v p.2⟫_𝕜 = if N = 0 then ⟪u 0, v 0⟫_𝕜 else 0 := by
  have hterm : ∀ p ∈ antidiagonal N, ⟪((t ^ p.1 / p.1 ! : ℝ) : 𝕜) • u p.1,
      ((t ^ p.2 / p.2 ! : ℝ) : 𝕜) • v p.2⟫_𝕜 =
      (((-1) ^ p.1 * (t ^ p.1 / p.1 !) * (t ^ p.2 / p.2 !) : ℝ) : 𝕜) * ⟪u 0, v N⟫_𝕜 := by
    intro p hp
    rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      inner_eq_neg_one_pow_mul huv p.1 p.2, mem_antidiagonal.1 hp]
    push_cast
    ring
  rw [sum_congr rfl hterm, ← sum_mul, ← RCLike.ofReal_sum,
    TauCeti.sum_antidiagonal_neg_one_pow_mul]
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [↓reduceIte, RCLike.ofReal_one, one_mul]
  · simp only [hN, ↓reduceIte, RCLike.ofReal_zero, zero_mul]

/-- **Exponential series of skew-symmetric sequences preserve inner products.** If
`⟪u m, v (n + 1)⟫ = -⟪u (m + 1), v n⟫` for all `m` and `n`, and the exponential series at `t` of the
sequences `u (n + j)` and `v (n + k)` converge absolutely, then the inner product of their sums is
`⟪u j, v k⟫`. -/
theorem Summable.inner_tsum_pow_div_factorial_smul_comp_add [CompleteSpace F] {t : ℝ} {j k : ℕ}
    (hu : Summable fun n ↦ t ^ n / n ! * ‖u (n + j)‖)
    (hv : Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖)
    (huv : ∀ m n, ⟪u m, v (n + 1)⟫_𝕜 = -⟪u (m + 1), v n⟫_𝕜) :
    ⟪∑' n, ((t ^ n / n ! : ℝ) : 𝕜) • u (n + j), ∑' n, ((t ^ n / n ! : ℝ) : 𝕜) • v (n + k)⟫_𝕜 =
      ⟪u j, v k⟫_𝕜 := by
  have hu' : Summable fun n ↦ ‖((t ^ n / n ! : ℝ) : 𝕜) • u (n + j)‖ := by
    simpa only [norm_smul, RCLike.norm_ofReal, abs_mul, abs_norm] using hu.abs
  have hv' : Summable fun n ↦ ‖((t ^ n / n ! : ℝ) : 𝕜) • v (n + k)‖ := by
    simpa only [norm_smul, RCLike.norm_ofReal, abs_mul, abs_norm] using hv.abs
  have huv' (m n : ℕ) : ⟪u (m + j), v (n + 1 + k)⟫_𝕜 = -⟪u (m + 1 + j), v (n + k)⟫_𝕜 := by
    rw [Nat.add_right_comm n, Nat.add_right_comm m, huv]
  -- In the Cauchy product only the term `⟪u j, v k⟫` of degree zero survives.
  have h := (hu'.of_norm.hasSum.mapL (innerSL 𝕜)).sum_clm_apply_antidiagonal_of_summable_norm
    hv'.of_norm.hasSum (by simpa only [innerSL_apply_norm] using hu') hv'
  simp only [innerSL_apply_apply, sum_antidiagonal_inner_pow_div_factorial_smul
    (u := fun i ↦ u (i + j)) (v := fun i ↦ v (i + k)) huv' t, Nat.zero_add] at h
  exact h.unique (hasSum_ite_eq 0 _)

/-- **Exponential series of skew-symmetric sequences preserve norms.** If
`⟪v m, v (n + 1)⟫ = -⟪v (m + 1), v n⟫` for all `m` and `n`, and the exponential series at `t` of the
sequence `v (n + k)` converges absolutely, then its sum has the norm of `v k`. -/
theorem Summable.norm_tsum_pow_div_factorial_smul_comp_add [CompleteSpace F] {t : ℝ} {k : ℕ}
    (hv : Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖)
    (hskew : ∀ m n, ⟪v m, v (n + 1)⟫_𝕜 = -⟪v (m + 1), v n⟫_𝕜) :
    ‖∑' n, ((t ^ n / n ! : ℝ) : 𝕜) • v (n + k)‖ = ‖v k‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), hv.inner_tsum_pow_div_factorial_smul_comp_add hv hskew,
    ← norm_eq_sqrt_re_inner]

/-- If `⟪u m, v (n + 1)⟫ = -⟪u (m + 1), v n⟫` for all `m` and `n`, then the sequences
`m ↦ ∑ cᵢ u (i + m)` and `n ↦ ∑ dᵢ v (i + n)` satisfy the same relation wherever the four series in
it converge. -/
theorem Summable.inner_tsum_smul_comp_add_succ {L M : SummationFilter ℕ} [L.NeBot] [M.NeBot]
    {c d : ℕ → 𝕜} {m n : ℕ} (hu : Summable (fun i ↦ c i • u (i + m)) L)
    (hu' : Summable (fun i ↦ c i • u (i + (m + 1))) L)
    (hv : Summable (fun i ↦ d i • v (i + n)) M)
    (hv' : Summable (fun i ↦ d i • v (i + (n + 1))) M)
    (huv : ∀ m n, ⟪u m, v (n + 1)⟫_𝕜 = -⟪u (m + 1), v n⟫_𝕜) :
    ⟪∑'[L] i, c i • u (i + m), ∑'[M] i, d i • v (i + (n + 1))⟫_𝕜 =
      -⟪∑'[L] i, c i • u (i + (m + 1)), ∑'[M] i, d i • v (i + n)⟫_𝕜 := by
  rw [hu.inner_tsum_tsum hv', hu'.inner_tsum_tsum hv, ← tsum_neg]
  refine tsum_congr fun a ↦ ?_
  rw [← tsum_neg]
  refine tsum_congr fun b ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, ← Nat.add_assoc b,
    huv, Nat.add_assoc a]
  ring
