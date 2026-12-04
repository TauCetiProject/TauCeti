/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.Distributions.Gibbs.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Gibbs laws at low temperature

For an energy `U : S → ℝ` on a finite set, this file studies the Gibbs laws
`π_β = TauCeti.gibbs U β` as the inverse temperature `β` grows. Write `argmin U` for the set
`{x | ∀ y, U x ≤ U y}` of global minimisers.

* **Concentration.** As `β → ∞`, the mass of each point tends to its mass under the uniform law
  on `argmin U` (`TauCeti.tendsto_gibbs_real_singleton`), so `π_β` converges in total variation
  to that uniform law (`TauCeti.tendsto_tvDist_gibbs_uniformOn`). With ties, the limit spreads
  its mass evenly over all minimisers. The mean energy `∑ y, π_β{y} U y` tends to the least
  energy (`TauCeti.tendsto_sum_gibbs_real_singleton_mul`).
* **Monotonicity.** The mass of a minimiser is nondecreasing in `β` on all of `ℝ`
  (`TauCeti.monotone_gibbs_real_singleton`), and the mass of any other point is nonincreasing
  from some inverse temperature on (`TauCeti.exists_antitoneOn_gibbs_real_singleton`), because
  the derivative of the mass has the sign of the excess of the mean energy over `U x`.
* **Summable variation.** Each point mass therefore has bounded variation on every half-line
  `[a, ∞)` (`TauCeti.boundedVariationOn_gibbs_real_singleton`), and along every nondecreasing
  sequence of inverse temperatures the total variation distances between consecutive Gibbs laws
  form a summable series (`TauCeti.summable_tvDist_gibbs`).

These are the facts about the stationary laws used in the convergence theory of simulated
annealing: a time-inhomogeneous Markov chain whose kernels have stationary laws with summable
consecutive distances converges to the limit of those laws once it forgets its initial state.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Advances in Applied Probability 18 (1986), 747–771: Proposition 3.2 for
  the concentration, Proposition 3.3 for the monotonicity, and Proposition 5.1 for the summable
  variation, there for temperatures decreasing to `0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-! ### Concentration on the global minimisers -/

section Concentration

variable [Finite S]

/-- **The point masses of the Gibbs law at low temperature.** As `β → ∞`, the mass of each point
under `π_β` tends to its mass under the uniform law on the set of global minimisers of `U`:
`1 / #(argmin U)` on a minimiser and `0` elsewhere. -/
theorem tendsto_gibbs_real_singleton (U : S → ℝ) (x : S) :
    Tendsto (fun β ↦ (gibbs U β).real {x}) atTop
      (𝓝 ((uniformOn {z | ∀ y, U z ≤ U y}).real {x})) := by
  classical
  cases nonempty_fintype S
  have : Nonempty S := ⟨x⟩
  obtain ⟨z, hz⟩ := Finite.exists_min U
  set M := Finset.univ.filter fun z ↦ ∀ y, U z ≤ U y
  have hMs : {z | ∀ y, U z ≤ U y} = (M : Set S) := by ext; simp [M]
  -- After shifting the energy by its minimum, each weight `exp (-β (U y - U z))` tends to `1`
  -- on the minimisers and to `0` elsewhere.
  have he (y : S) : Tendsto (fun β ↦ exp (-(β * (U y + -U z)))) atTop
      (𝓝 (if y ∈ M then 1 else 0)) := by
    by_cases hy : y ∈ M
    · have h0 : U y + -U z = 0 := by
        have := (Finset.mem_filter.1 hy).2 z
        linarith [hz y]
      simp [hy, h0]
    · have hlt : 0 < U y + -U z := by
        simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hy
        obtain ⟨w, hw⟩ := hy
        linarith [hz w]
      simp only [hy, ↓reduceIte]
      exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hlt)
  have hsum : ∑ y, (if y ∈ M then (1 : ℝ) else 0) = M.card := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcard : (M.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨z, by simp [M, hz]⟩).ne'
  have hfun : (fun β ↦ (gibbs U β).real {x}) =
      fun β ↦ exp (-(β * (U x + -U z))) / ∑ y, exp (-(β * (U y + -U z))) := by
    ext β
    rw [← gibbs_add_const U (-U z) β, gibbs_real_singleton]
  rw [hfun, hMs]
  convert (he x).div (tendsto_finsetSum Finset.univ fun y _ ↦ he y) (hsum ▸ hcard) using 2
  rw [hsum, measureReal_def, Finset.uniformOn_coe_finset_apply_singleton]
  split_ifs <;> simp

/-- **The Gibbs law concentrates on the global minimisers.** As `β → ∞`, the Gibbs law `π_β`
converges in total variation to the uniform law on the set of global minimisers of `U`. -/
theorem tendsto_tvDist_gibbs_uniformOn (U : S → ℝ) :
    Tendsto (fun β ↦ tvDist (gibbs U β) (uniformOn {x | ∀ y, U x ≤ U y})) atTop (𝓝 0) := by
  cases nonempty_fintype S
  rcases isEmpty_or_nonempty S with hS | hS
  · simp only [Measure.eq_zero_of_isEmpty, tvDist_self]
    exact tendsto_const_nhds
  simp_rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  simpa using tendsto_finsetSum Finset.univ fun x _ ↦
    ((tendsto_gibbs_real_singleton U x).sub_const
      ((uniformOn {x | ∀ y, U x ≤ U y}).real {x})).abs

end Concentration

/-- **The mean energy at low temperature.** As `β → ∞`, the mean energy `∑ y, π_β{y} U y` of
the Gibbs law tends to the least value of the energy. -/
theorem tendsto_sum_gibbs_real_singleton_mul [Fintype S] (U : S → ℝ) :
    Tendsto (fun β ↦ ∑ y, (gibbs U β).real {y} * U y) atTop (𝓝 (⨅ y, U y)) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.iInf_of_isEmpty]
    exact tendsto_const_nhds
  obtain ⟨z, hz⟩ := Finite.exists_min U
  convert tendsto_finsetSum Finset.univ fun y _ ↦
    (tendsto_gibbs_real_singleton U y).mul_const (U y) using 2
  set u := uniformOn {z | ∀ y, U z ≤ U y}
  have : IsProbabilityMeasure u := isProbabilityMeasure_uniformOn (toFinite _) ⟨z, hz⟩
  -- The uniform law on the minimisers charges only points of least energy.
  have hterm (y : S) : u.real {y} * U y = u.real {y} * ⨅ y, U y := by
    by_cases hy : ∀ w, U y ≤ U w
    · rw [le_antisymm (le_ciInf hy) (ciInf_le (Finite.bddBelow_range U) y)]
    · have h0 : u {y} = 0 := (uniformOn_eq_zero_iff (toFinite _)).2 <| by
        ext w
        simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false,
          iff_false, not_and]
        rintro hw rfl
        exact hy hw
      simp [measureReal_def, h0]
  simp_rw [hterm, ← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ,
    one_mul]

/-! ### Monotonicity of the point masses -/

section Monotonicity

variable [Finite S] {U : S → ℝ} {x : S}

/-- **The mass of a global minimiser grows with the inverse temperature.** If `U x` is the least
value of `U`, then `β ↦ π_β{x}` is nondecreasing on all of `ℝ`. -/
theorem monotone_gibbs_real_singleton (hx : ∀ y, U x ≤ U y) :
    Monotone fun β ↦ (gibbs U β).real {x} := by
  cases nonempty_fintype S
  have : Nonempty S := ⟨x⟩
  refine monotone_of_deriv_nonneg
    (fun β ↦ (hasDerivAt_gibbs_real_singleton U β x).differentiableAt) fun β ↦ ?_
  rw [(hasDerivAt_gibbs_real_singleton U β x).deriv]
  refine mul_nonneg (gibbs_real_singleton_pos U β x).le (sub_nonneg.2 ?_)
  calc U x = ∑ y, (gibbs U β).real {y} * U x := by
        rw [← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]
    _ ≤ ∑ y, (gibbs U β).real {y} * U y :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hx y) measureReal_nonneg

/-- **The mass of a point that is not a global minimiser eventually decreases.** If `U x` is not
the least value of `U`, then `β ↦ π_β{x}` is nonincreasing on `[b, ∞)` for some `b`. -/
theorem exists_antitoneOn_gibbs_real_singleton (hx : ¬∀ y, U x ≤ U y) :
    ∃ b, AntitoneOn (fun β ↦ (gibbs U β).real {x}) (Ici b) := by
  cases nonempty_fintype S
  obtain ⟨w, hw⟩ := not_forall.1 hx
  rw [not_le] at hw
  have hlt : ⨅ y, U y < U x := (ciInf_le (Finite.bddBelow_range U) w).trans_lt hw
  -- Once the mean energy is below `U x`, the derivative of the mass of `x` is nonpositive.
  obtain ⟨b, hb⟩ := eventually_atTop.1
    ((tendsto_sum_gibbs_real_singleton_mul U).eventually (gt_mem_nhds hlt))
  have hd : Differentiable ℝ fun β ↦ (gibbs U β).real {x} :=
    fun β ↦ (hasDerivAt_gibbs_real_singleton U β x).differentiableAt
  refine ⟨b, antitoneOn_of_deriv_nonpos (convex_Ici b) hd.continuous.continuousOn
    hd.differentiableOn fun β hβ ↦ ?_⟩
  rw [interior_Ici] at hβ
  rw [(hasDerivAt_gibbs_real_singleton U β x).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (gibbs_real_singleton_pos U β x).le
    (sub_nonpos.2 (hb β (le_of_lt hβ)).le)

end Monotonicity

/-! ### Summable variation along increasing inverse temperatures -/

section Variation

variable [Finite S]

/-- **The point masses of the Gibbs law have bounded variation on half-lines.** For every `a`,
the function `β ↦ π_β{x}` has bounded variation on `[a, ∞)`: it is Lipschitz on bounded
intervals and monotone near `∞`. -/
theorem boundedVariationOn_gibbs_real_singleton (U : S → ℝ) (x : S) (a : ℝ) :
    BoundedVariationOn (fun β ↦ (gibbs U β).real {x}) (Ici a) := by
  have : Nonempty S := ⟨x⟩
  have hbd (β : ℝ) : |(gibbs U β).real {x}| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  by_cases hx : ∀ y, U x ≤ U y
  · exact ((monotone_gibbs_real_singleton hx).monotoneOn _).boundedVariationOn fun β _ ↦ hbd β
  obtain ⟨b, hb⟩ := exists_antitoneOn_gibbs_real_singleton hx
  have hac : a ≤ max a b := le_max_left a b
  -- On `[a, max a b]` the mass is Lipschitz, and on `[max a b, ∞)` it is antitone and bounded.
  have hlip : BoundedVariationOn (fun β ↦ (gibbs U β).real {x}) (Icc a (max a b)) := by
    simpa using (lipschitzWith_gibbs_real_singleton (fun y ↦ ciInf_le (Finite.bddBelow_range U) y)
      (fun y ↦ le_ciSup (Finite.bddAbove_range U) y) x).locallyBoundedVariationOn univ a
      (max a b) (mem_univ _) (mem_univ _)
  have hanti : BoundedVariationOn (fun β ↦ (gibbs U β).real {x}) (Ici (max a b)) := by
    have h := (hb.mono (Ici_subset_Ici.2 (le_max_right a b))).neg.boundedVariationOn
      (C := 1) fun β _ ↦ by simpa only [abs_neg] using hbd β
    rwa [BoundedVariationOn, ← Pi.neg_def, eVariationOn.neg] at h
  rw [BoundedVariationOn, ← Icc_union_Ici_eq_Ici hac,
    eVariationOn.union _ (isGreatest_Icc hac) isLeast_Ici]
  exact ENNReal.add_ne_top.2 ⟨hlip, hanti⟩

/-- **The Gibbs laws have summable variation along increasing inverse temperatures.** For every
nondecreasing sequence `β k`, the total variation distances between consecutive Gibbs laws
`π_(β k)` and `π_(β (k + 1))` form a summable series. -/
theorem summable_tvDist_gibbs (U : S → ℝ) {β : ℕ → ℝ} (hβ : Monotone β) :
    Summable fun k ↦ tvDist (gibbs U (β k)) (gibbs U (β (k + 1))) := by
  cases nonempty_fintype S
  rcases isEmpty_or_nonempty S with hS | hS
  · simp only [Measure.eq_zero_of_isEmpty, tvDist_self]
    exact summable_zero
  -- The partial sums are bounded by the sum over the points of the variation of their masses.
  refine summable_of_sum_range_le (c := ∑ x, (eVariationOn (fun t ↦ (gibbs U t).real {x})
    (Ici (β 0))).toReal) (fun k ↦ tvDist_nonneg) fun n ↦ ?_
  simp_rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal (boundedVariationOn_gibbs_real_singleton U x (β 0)),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ ↦ ?_)
    (eVariationOn.sum_le hβ fun k ↦ hβ (Nat.zero_le k))
  rw [edist_dist, Real.dist_eq, abs_sub_comm]

end Variation

end TauCeti
