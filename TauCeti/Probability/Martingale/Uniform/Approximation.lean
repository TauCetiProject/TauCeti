/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.UniformCauchy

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
  -- Doob's inequality turns the terminal L¹ errors into uniform errors up to each horizon.
  have hC (k : ℕ) (ε : ℝ) (hε : 0 < ε) (δ : ℝ≥0∞) (hδ : 0 < δ) : ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      μ {ω | ∃ t ∈ Iic (T k), ε < dist (M n t ω) (M m t ω)} ≤ δ := by
    lift ε to ℝ≥0 using hε.le
    obtain ⟨d, hd, hdδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hCauchy k) (ε * d)
      (mul_pos hε (by exact_mod_cast hd))
    refine ⟨N, fun n hn m hm ↦ le_trans ?_ hdδ.le⟩
    have hdist := hN n hn m hm
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm] at hdist
    simpa only [mem_Iic, dist_eq_norm, Pi.sub_apply] using
      ((hM n).sub (hM m)).measure_exists_le_norm_lt_le (T := T k) (by
        filter_upwards [hcont n k, hcont m k] with ω h₁ h₂ t ht
        exact (h₁ t ht).sub (h₂ t ht)) hdist.le
  obtain ⟨φ, hφ, hbound, hsum⟩ :=
    TauCeti.MeasureTheory.exists_strictMono_measure_lt_dist_le_and_tsum_ne_top_of_cauchy
      (s := fun k ↦ Iic (T k)) (fun _ _ hij ↦ Iic_subset_Iic.2 (hT hij)) hC
  simp only [mem_Iic, dist_eq_norm] at hbound hsum
  exact ⟨φ, hφ, hbound, fun s k hsk ↦ (hsum (Iic s) k (Iic_subset_Iic.2 hsk)).lt_top⟩

end MeasureTheory
