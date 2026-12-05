/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Bochner.CharFun.Basic

/-!
# A zero-free criterion for characteristic functions

On a finite-dimensional real inner product space, a characteristic function has no zeros if
all its norm powers with exponents `2 / (n + 1)` are characteristic functions of probability
measures. Their limit is the indicator of the nonzero set; Lévy continuity and connectedness
force that set to be the whole space.

The argument follows `CKMA/Probability/InfinitelyDivisible/CharRoot.lean`
(`charFun_ne_zero_of_isInfinitelyDivisible`) of https://github.com/bjbraams/lean-CKMA.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Complex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- If for every `n` the function `‖charFun μ‖ ^ (2 / (n + 1))` is the characteristic function of
a probability measure, then `charFun μ` has no zeros on a finite-dimensional real inner product
space. The limit of these functions as `n → ∞` is the indicator of `{charFun μ ≠ 0}`, which is
a characteristic function by Lévy's continuity theorem, hence continuous. -/
theorem charFun_ne_zero_of_forall_exists_charFun_eq_norm_rpow {μ : Measure E}
    (h : ∀ n : ℕ, ∃ ρ : ProbabilityMeasure E,
      ∀ t, charFun (ρ : Measure E) t = ((‖charFun μ t‖ ^ (2 / (n + 1 : ℝ)) : ℝ) : ℂ)) (t : E) :
    charFun μ t ≠ 0 := by
  choose ρ hρ using h
  have h0 : charFun μ 0 ≠ 0 := fun h0 ↦ by
    simpa [h0] using hρ 0 0
  have hopen : IsOpen {s | charFun μ s ≠ 0} :=
    isOpen_ne_fun continuous_charFun_of_opensMeasurableSpace continuous_const
  set g : E → ℂ := fun s ↦ if charFun μ s = 0 then 0 else 1
  have hg : ContinuousAt g 0 :=
    (continuousAt_const (y := (1 : ℂ))).congr
      (eventually_of_mem (hopen.mem_nhds h0) fun s (hs : charFun μ s ≠ 0) ↦ by simp [g, hs])
  have hexp : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have hlim (s : E) : Tendsto (fun n ↦ charFun (ρ n : Measure E) s) atTop (𝓝 (g s)) := by
    simp only [hρ, g]
    split_ifs with hs
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [hs, norm_zero, Real.zero_rpow (by positivity), ofReal_zero]
    · have := (continuous_ofReal.tendsto _).comp
        ((Real.continuousAt_const_rpow (norm_ne_zero_iff.2 hs)).tendsto.comp hexp)
      rwa [Real.rpow_zero, ofReal_one] at this
  obtain ⟨ρ₀, ⟨hρ₀, -⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun hg hlim
  -- `{charFun μ ≠ 0} = {g = 1}` is also closed, since `g = charFun ρ₀` is continuous.
  have hclosed : IsClosed {s | charFun μ s ≠ 0} := by
    have hset : {s | charFun μ s ≠ 0} = {s | g s = 1} := by
      ext s
      by_cases hs : charFun μ s = 0 <;> simp [g, hs]
    rw [hset, ← hρ₀]
    exact isClosed_eq continuous_charFun_of_opensMeasurableSpace continuous_const
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  exact Set.eq_univ_iff_forall.1 huniv t

end TauCeti
