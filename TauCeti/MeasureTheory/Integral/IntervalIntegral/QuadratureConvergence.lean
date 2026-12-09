/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Topology.ContinuousMap.Bounded.EvalCLM

/-!
# Convergence of a sequence of quadrature rules

A quadrature rule on `[a, b]` with weights `w i` and nodes `x i` replaces `∫_a^b f` by
`∑ i, w i * f (x i)`. This file proves the Pólya–Steklov criterion for a sequence of rules
`(w n, x n)`: when the nodes of each rule lie in `[a, b]` and are distinct, the rules converge to
`∫_a^b f` for every function `f` continuous on `[a, b]` if and only if they converge for every
polynomial and the sums `∑ i, |w n i|` are bounded in `n`.

The two directions use different hypotheses, and each has its own statement.

* Sufficiency needs the nodes in `[a, b]`, but not distinct nodes. Weierstrass' theorem gives a
  polynomial `p` with `|f - p| < ε` on `[a, b]`; the errors on `f` and on `p` then differ by at
  most `(C + (b - a)) ε`, where `C` bounds `∑ i, |w n i|`.
* Necessity needs distinct nodes, but not nodes in `[a, b]`. The rules are continuous linear
  functionals on the bounded continuous functions `ℝ →ᵇ ℝ`, and they converge at each of them, so
  the Banach–Steinhaus theorem bounds their norms. The norm of the `n`-th functional is
  `∑ i, |w n i|` (`BoundedContinuousFunction.norm_sum_smul_evalCLM`), so these sums are bounded
  (`BoundedContinuousFunction.exists_sum_abs_le_of_forall_bounded`).

## Main statements

* `TauCeti.tendsto_sum_mul_integral_of_tendsto_polynomial`: for nodes in `[a, b]`, convergence
  on polynomials and bounded sums `∑ i, |w n i|` give convergence for every `f` continuous on
  `[a, b]`.
* `TauCeti.tendsto_sum_mul_integral_iff`: the Pólya–Steklov criterion, for distinct nodes in
  `[a, b]`.

## References

* G. Pólya, *Über die Konvergenz von Quadraturverfahren*, Mathematische Zeitschrift 37 (1933),
  264–286.
-/

public section

open Filter Set Topology Polynomial

namespace TauCeti

variable {a b : ℝ}

/-- For `a ≤ b`, nodes in `[a, b]` and `|g - f| ≤ ε` on `[a, b]`, the error of a rule on `f` is
at most `(∑ i, |w i| + (b - a)) * ε` plus the absolute value of its error on `g`. -/
private lemma abs_sum_mul_sub_integral_le {ι : Type*} [Fintype ι] {w x : ι → ℝ} (hab : a ≤ b)
    (hx : ∀ i, x i ∈ Icc a b) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) {ε : ℝ} (hfg : ∀ y ∈ Icc a b, |g y - f y| ≤ ε) :
    |∑ i, w i * f (x i) - ∫ y in a..b, f y| ≤
      (∑ i, |w i| + (b - a)) * ε + |∑ i, w i * g (x i) - ∫ y in a..b, g y| := by
  have hsum : |∑ i, w i * f (x i) - ∑ i, w i * g (x i)| ≤ (∑ i, |w i|) * ε := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hfg _ (hx i)) (abs_nonneg _)
  have hint : ‖∫ y in a..b, f y - g y‖ ≤ ε * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hfg y (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hy))
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hab)
    (hg.intervalIntegrable_of_Icc hab), abs_of_nonneg (sub_nonneg.2 hab)] at hint
  have htri := abs_sub (∑ i, w i * f (x i) - ∑ i, w i * g (x i))
    ((∫ y in a..b, f y) - ∫ y in a..b, g y)
  have habs := abs_sub_abs_le_abs_sub (∑ i, w i * f (x i) - ∫ y in a..b, f y)
    (∑ i, w i * g (x i) - ∫ y in a..b, g y)
  have heq : ∑ i, w i * f (x i) - (∫ y in a..b, f y) - (∑ i, w i * g (x i) - ∫ y in a..b, g y) =
      (∑ i, w i * f (x i) - ∑ i, w i * g (x i)) - ((∫ y in a..b, f y) - ∫ y in a..b, g y) := by
    ring
  have hmul : (∑ i, |w i| + (b - a)) * ε = (∑ i, |w i|) * ε + ε * (b - a) := by ring
  rw [heq] at habs
  linarith

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {w x : (n : ℕ) → ι n → ℝ}

/-- **Sufficiency in the Pólya–Steklov criterion.** A sequence of rules with nodes in `[a, b]` that
converges to the integral for every polynomial, and whose sums `∑ i, |w n i|` are bounded,
converges to `∫_a^b f` for every `f` continuous on `[a, b]`. -/
theorem tendsto_sum_mul_integral_of_tendsto_polynomial (hx : ∀ n i, x n i ∈ Icc a b)
    (hp : ∀ p : ℝ[X], Tendsto (fun n ↦ ∑ i, w n i * p.eval (x n i)) atTop
      (𝓝 (∫ y in a..b, p.eval y)))
    {C : ℝ} (hC : ∀ n, ∑ i, |w n i| ≤ C) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n ↦ ∑ i, w n i * f (x n i)) atTop (𝓝 (∫ y in a..b, f y)) := by
  rcases lt_or_ge b a with hba | hab
  · -- `[a, b]` is empty, so the rules have no nodes, and the polynomial `1` gives `0 → b - a`.
    have hk (n : ℕ) : IsEmpty (ι n) :=
      ⟨fun i ↦ by simpa [Icc_eq_empty_of_lt hba] using hx n i⟩
    have h1 := hp 1
    simp only [eval_one, mul_one, Finset.univ_eq_empty, Finset.sum_empty,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith [tendsto_nhds_unique tendsto_const_nhds h1]
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun i _ ↦ abs_nonneg (w 0 i)).trans (hC 0)
  set D := C + (b - a) + 1
  have hDpos : 0 < D := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hpf⟩ := exists_polynomial_near_of_continuousOn a b f hf (ε / (2 * D)) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hp p) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := abs_sum_mul_sub_integral_le (w := w n) hab (hx n) hf p.continuousOn
    (fun y hy ↦ (hpf y hy).le)
  have h2 := hN n hn
  have h3 : (∑ i, |w n i| + (b - a)) * (ε / (2 * D)) ≤ ε / 2 := by
    calc (∑ i, |w n i| + (b - a)) * (ε / (2 * D)) ≤ D * (ε / (2 * D)) :=
          mul_le_mul_of_nonneg_right (by linarith [hC n]) (by positivity)
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq] at h2 ⊢
  linarith

/-- **The Pólya–Steklov criterion.** A sequence of rules on `[a, b]`, each with distinct nodes in
`[a, b]`, converges to `∫_a^b f` for every `f` continuous on `[a, b]` if and only if it converges
for every polynomial and the sums `∑ i, |w n i|` are bounded. -/
theorem tendsto_sum_mul_integral_iff (hx : ∀ n i, x n i ∈ Icc a b)
    (hinj : ∀ n, Function.Injective (x n)) :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) →
      Tendsto (fun n ↦ ∑ i, w n i * f (x n i)) atTop (𝓝 (∫ y in a..b, f y))) ↔
    ((∀ p : ℝ[X], Tendsto (fun n ↦ ∑ i, w n i * p.eval (x n i)) atTop
        (𝓝 (∫ y in a..b, p.eval y))) ∧
      ∃ C, ∀ n, ∑ i, |w n i| ≤ C) := by
  refine ⟨fun h ↦ ⟨fun p ↦ h _ p.continuousOn,
    BoundedContinuousFunction.exists_sum_abs_le_of_forall_bounded hinj fun g ↦ ?_⟩,
    fun ⟨hp, _, hC⟩ _ hf ↦ tendsto_sum_mul_integral_of_tendsto_polynomial hx hp hC hf⟩
  -- A convergent sequence is bounded.
  obtain ⟨C, hC⟩ := (h g g.continuous.continuousOn).abs.bddAbove_range
  exact ⟨C, fun n ↦ hC (mem_range_self n)⟩

end TauCeti
