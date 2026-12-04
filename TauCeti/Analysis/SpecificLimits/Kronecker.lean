/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic

/-!
# Kronecker's lemma

If a scale `b : ℕ → ℝ` is monotone and tends to infinity, and the series `∑ x i / b i`
converges, possibly only conditionally, then the partial sums of `x` are negligible against `b`:
`(x 0 + ⋯ + x (n - 1)) / b n → 0`. This is the deterministic step that turns the almost sure
convergence of a random series `∑ X i / b i` into the strong law
`(X 0 + ⋯ + X (n - 1)) / b n → 0`.

The proof writes the partial sums of `x` by summation by parts against the remainders of the
convergent series, which tend to zero, and then averages the remainders against the increments
of `b` (`TauCeti.tendsto_inv_smul_sum_range_sub_smul`).

## Main results

* `TauCeti.tendsto_inv_smul_sum_range_of_tendsto_sum_range_inv_smul`: Kronecker's lemma in a real
  normed space.
* `TauCeti.tendsto_sum_div_of_tendsto_sum_div`: Kronecker's lemma for real sequences.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), Theorem 2.5.9.
-/

public section

open Filter Finset Topology

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Kronecker's lemma.** If a scale `b` is monotone and tends to infinity, and the series
`∑ (b i)⁻¹ • x i` converges, then the partial sums of `x` are negligible against `b`:
`(b n)⁻¹ • ∑ i < n, x i → 0`.

No positivity of `b` is assumed: `b` is positive from some index on, and the finitely many
earlier terms, whatever the junk value `(b i)⁻¹ = 0` makes of them when `b i = 0`, contribute a
fixed sum. -/
theorem tendsto_inv_smul_sum_range_of_tendsto_sum_range_inv_smul {x : ℕ → E} {b : ℕ → ℝ}
    (hb : Monotone b) (hb_top : Tendsto b atTop atTop) {s : E}
    (hs : Tendsto (fun n ↦ ∑ i ∈ range n, (b i)⁻¹ • x i) atTop (𝓝 s)) :
    Tendsto (fun n ↦ (b n)⁻¹ • ∑ i ∈ range n, x i) atTop (𝓝 0) := by
  -- `C n` is the remainder of the series `∑ (b i)⁻¹ • x i` after `n` terms, up to sign.
  set C : ℕ → E := fun n ↦ ∑ i ∈ range n, (b i)⁻¹ • x i - s
  have hC : Tendsto C atTop (𝓝 0) := by simpa [C] using hs.sub_const s
  have hinv : Tendsto (fun n ↦ (b n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hb_top
  -- Summation by parts against the remainders `C`.
  have hparts (n : ℕ) : ∑ i ∈ range n, b i • (b i)⁻¹ • x i =
      b n • C n - b 0 • C 0 - ∑ i ∈ range n, (b (i + 1) - b i) • C (i + 1) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← sum_range_sub (fun i ↦ b i • C i)]
    refine sum_congr rfl fun i _ ↦ ?_
    have hCi : C (i + 1) = C i + (b i)⁻¹ • x i := by simp only [C, sum_range_succ]; abel
    rw [hCi]
    simp only [smul_add, sub_smul]
    abel
  -- The remainders, weighted by the increments of `b`, average to zero.
  have hweighted : Tendsto (fun n ↦ (b n)⁻¹ • ∑ i ∈ range n, (b (i + 1) - b i) • C (i + 1))
      atTop (𝓝 0) :=
    tendsto_inv_smul_sum_range_sub_smul hb hb_top (hC.comp (tendsto_add_atTop_nat 1))
  -- The terms before `b` becomes positive contribute a fixed sum, negligible against `b`.
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hb_top.eventually_gt_atTop 0)
  have hhead : Tendsto (fun n ↦ (b n)⁻¹ • ∑ i ∈ range n, (x i - b i • (b i)⁻¹ • x i)) atTop
      (𝓝 0) := by
    have h0 := hinv.smul_const (∑ i ∈ range m, (x i - b i • (b i)⁻¹ • x i))
    rw [zero_smul] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [eventually_constant_sum (fun i hi ↦ by rw [smul_inv_smul₀ (hm i hi).ne', sub_self]) hn]
  have hlim := ((hhead.add hC).sub (hinv.smul_const (b 0 • C 0))).sub hweighted
  rw [zero_smul, add_zero, sub_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [← sub_add_cancel (∑ i ∈ range n, x i) (∑ i ∈ range n, b i • (b i)⁻¹ • x i),
    ← sum_sub_distrib, hparts, smul_add, smul_sub _ (b n • C n - b 0 • C 0),
    smul_sub _ (b n • C n), inv_smul_smul₀ (hm n hn).ne']
  abel

/-- **Kronecker's lemma** for real sequences. If `b` is monotone and tends to infinity, and the
series `∑ x i / b i` converges, then `(∑ i < n, x i) / b n → 0`. -/
theorem tendsto_sum_div_of_tendsto_sum_div {x b : ℕ → ℝ} (hb : Monotone b)
    (hb_top : Tendsto b atTop atTop) {s : ℝ}
    (hs : Tendsto (fun n ↦ ∑ i ∈ range n, x i / b i) atTop (𝓝 s)) :
    Tendsto (fun n ↦ (∑ i ∈ range n, x i) / b n) atTop (𝓝 0) := by
  simpa only [smul_eq_mul, inv_mul_eq_div, ← div_eq_inv_mul] using
    tendsto_inv_smul_sum_range_of_tendsto_sum_range_inv_smul hb hb_top
      (s := s) (by simpa only [smul_eq_mul, ← div_eq_inv_mul] using hs)

end TauCeti
