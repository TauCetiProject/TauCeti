/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Uniform approximation of martingales

Doob's weak maximal inequality converts a terminal L¹ error into a uniform path-error
probability. Consequently, martingale approximants which are L¹-Cauchy at each time of a
nondecreasing sequence of horizons have a single subsequence with summable uniform increment-error
probabilities on every interval `(-∞, s]` bounded by one of these horizons. These bounds are the
probabilistic input to selecting limits with regular paths, for instance of elementary stochastic
integrals.

The time index is any linear order whose order topology is second countable: `ℕ`, `ℝ≥0`, intervals
of `ℝ` and finite chains are covered. The paths of the approximants need only be almost surely
right-continuous before each horizon. No completion or right continuity of the filtration is
assumed. The path-error events are measured by outer measure, so no literal measurability of an
uncountable supremum is asserted. The imported norm estimate uses Mathlib's conditional Jensen
inequality `norm_condExp_le`.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §§1.3 and 3.2.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Let `T` be a nondecreasing sequence of times and `M n` martingales, Cauchy in L¹ at each time
`T k`, whose paths are almost surely right-continuous before each `T k`. There is a subsequence
whose uniform increment errors up to time `T n` exceed `2⁻ⁿ` with outer probability at most `2⁻ⁿ`.
The same subsequence has summable error probabilities up to every time which is at most some
`T k`. -/
theorem exists_strictMono_summable_uniform_errors {ℱ : Filtration ι mΩ}
    {M : ℕ → ι → Ω → E} {T : ℕ → ι} (hM : ∀ n, Martingale (M n) ℱ μ) (hT : Monotone T)
    (hcont : ∀ n k, ∀ᵐ ω ∂μ, ∀ t < T k, ContinuousWithinAt (fun u ↦ M n u ω) (Ioi t) t)
    (hCauchy : ∀ k, CauchySeq (fun n ↦ ((hM n).integrable (T k)).toL1 (M n (T k)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ n, μ {ω | ∃ t ≤ T n, (2 : ℝ)⁻¹ ^ n < ‖M (φ (n + 1)) t ω - M (φ n) t ω‖} ≤
        (2 : ℝ≥0∞)⁻¹ ^ n) ∧
      ∀ s k, s ≤ T k →
        (∑' n, μ {ω | ∃ t ≤ s, (2 : ℝ)⁻¹ ^ n < ‖M (φ (n + 1)) t ω - M (φ n) t ω‖}) < ∞ := by
  -- Select terminal errors smaller than the product of the desired path threshold
  -- and probability bound. Mathlib's extraction lemma handles all horizons `T k`.
  have hsmall (k : ℕ) := Metric.cauchySeq_iff.1 (hCauchy k)
    ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ k) (by positivity)
  choose N hN using hsmall
  obtain ⟨φ, hφmono, hφN⟩ :=
    Filter.extraction_forall_of_eventually fun n ↦ eventually_ge_atTop (N n)
  have hbound (n : ℕ) : μ {ω | ∃ t ≤ T n,
      (2 : ℝ)⁻¹ ^ n < ‖M (φ (n + 1)) t ω - M (φ n) t ω‖} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    have hdist := hN n (φ (n + 1)) ((hφN n).trans (hφmono.monotone (Nat.le_succ n)))
      (φ n) (hφN n)
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm] at hdist
    simpa only [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, Pi.sub_apply] using
      ((hM (φ (n + 1))).sub (hM (φ n))).measure_exists_le_norm_lt_le
        (T := T n) (by
          filter_upwards [hcont (φ (n + 1)) n, hcont (φ n) n] with ω h₁ h₂ t ht
          exact (h₁ t ht).sub (h₂ t ht))
        (ε := (2 : ℝ≥0)⁻¹ ^ n) (δ := (2 : ℝ≥0)⁻¹ ^ n)
        (by simpa using hdist.le)
  refine ⟨φ, hφmono, hbound, fun s k hsk ↦ ?_⟩
  -- Up to time `s`, only the finitely many indices before `k` escape the bound.
  refine Filter.EventuallyLE.ennreal_tsum_lt_top (b := fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ n) ?_
    (fun _ ↦ measure_ne_top _ _) (by simp)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop k] with n hn
  refine (measure_mono ?_).trans (hbound n)
  exact fun ω ⟨t, ht, hω⟩ ↦ ⟨t, ht.trans (hsk.trans (hT hn)), hω⟩

end MeasureTheory
