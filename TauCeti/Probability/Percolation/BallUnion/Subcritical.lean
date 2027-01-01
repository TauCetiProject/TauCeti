/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
public import TauCeti.Probability.Percolation.BallUnion.Renormalisation.Inequality
import TauCeti.MeasureTheory.Measure.Haar.Cube
import TauCeti.Probability.Percolation.BallUnion.Covering
import TauCeti.Probability.Percolation.BallUnion.Renormalisation.Decay

/-!
# The subcritical phase of the Poisson Boolean model with random radii

Consider the Poisson Boolean model on `ℝ^d` with intensity `γ` and a finite radius law `ν`.
**Gouéré's theorem** says that it has a subcritical phase exactly when the radius has a finite
moment of order `d`: the critical intensity `γ_c(ν)` is positive if and only if
`∫ (max ρ 0) ^ d ν(dρ) < ∞`. This file proves the theorem, with an explicit bound: if
`4 * 3381 ^ (2 * d) * γ * ∫ (max ρ 0) ^ d ν(dρ) ≤ 1` then percolation has probability `0`. For a
general norm on a space of dimension `d` with an additive Haar measure `m`, the condition is
`4 * 3381 ^ d * γ * m (ball 0 100) * ∫ (max ρ 0) ^ d ν(dρ) ≤ 1`. For the bound, `ν` may be any
σ-finite measure that is finite on `(0, ∞)`, as radii `ρ ≤ 0` give empty balls.

For the bound, write `π(α)` for the renormalisation probability at the scale `α` and `ε(α)` for the
tail moment of the radius. The renormalisation inequality says that `f = 3381 ^ d π` satisfies
`f(10 α) ≤ f(α) ^ 2 + g(α)`, where `g` is a multiple of `ε`, tends to `0`, and is at most `1 / 4`
under the assumption on `γ`. As `f` is at most `1 / 2` at small scales, this inequality propagates
the bound to all scales. So the upper limit `L` of `f` at infinity satisfies `L ≤ 1 / 2` and
`L ≤ L ^ 2`, hence `L = 0`; and the probability that the cluster of the origin has diameter at least
`18 α` is at most `π(α)` plus a multiple of `ε(α)`.

Conversely, when the moment is infinite the balls cover the space at every positive intensity, so
the cluster of the origin is the whole space.

## Main definitions

* `TauCeti.booleanSubcriticalConstant d`: the constant `1 / (4 * 3381 ^ (2 * d))`.

## Main results

* `MeasureTheory.Measure.tendsto_renormProb_atTop`,
  `MeasureTheory.Measure.tendsto_renormProb_atTop_of_volume`: the renormalisation probability tends
  to `0` at large scales when the intensity is small, for a norm and its Haar measures, and for a
  Euclidean space.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_percolates_eq_zero`,
  `TauCeti.Probability.IsPoissonRandomMeasure.measure_percolates_eq_zero_of_volume`: no
  percolation at small intensity, for a norm and its Haar measures, and for a Euclidean space.
* `TauCeti.booleanLaw_setOf_percolates_eq_zero_of_mul_le`: no percolation for the model on `ℝ^d` if
  `γ * ∫ (max ρ 0) ^ d ν(dρ) ≤ booleanSubcriticalConstant d`;
  `TauCeti.booleanSubcriticalConstant_div_le_booleanCriticalIntensity`: the resulting lower bound
  for the critical intensity.
* `TauCeti.booleanCriticalIntensity_pos_iff`: **Gouéré's theorem**.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: Theorem 2.1 and Lemmas 3.7–3.8.
  The constant is not explicit there.
-/

public section

open Filter MeasureTheory Measure Metric Module ProbabilityTheory Set TauCeti.Probability

open scoped ENNReal NNReal Topology

/-! ### Decay of the renormalisation probability -/

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
  {ν : Measure ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- When the intensity is small, the multiple `γ * C * ε` of the tail moment tends to `0`. -/
private theorem tendsto_mul_radiusTail_atTop
    (h : 4 * 3381 ^ finrank ℝ E * (γ * m (ball 0 100) *
      ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν) ≤ 1) {C : ℝ≥0∞} (hC : C ≠ ∞) :
    Tendsto (fun α ↦ γ * C * ν.radiusTail (finrank ℝ E) α) atTop (𝓝 0) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp
  have hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν ≠ ∞ := fun h' ↦ by
    simp [h', hγ, (measure_ball_pos m (0 : E) (by norm_num : (0 : ℝ) < 100)).ne'] at h
  simpa using ENNReal.Tendsto.const_mul (tendsto_radiusTail_atTop hν)
    (.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hC))

/-- When `ν` is finite on `(0, ∞)`, the bound at a fixed scale makes every multiple of the
renormalisation probability small at small scales. -/
private theorem exists_forall_le_mul_renormProb_le [Nontrivial E] [SigmaFinite ν]
    [IsFiniteMeasure (ν.restrict (Ioi 0))] {C ε : ℝ≥0∞} (hC : C ≠ ∞) (hε : ε ≠ 0) :
    ∃ a > 0, ∀ α ≤ a, C * m.renormProb γ ν α ≤ ε := by
  have hK : C * γ * m (ball (0 : E) 10) * ν (Ioi 0) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) measure_ball_lt_top.ne)
      (isFiniteMeasure_restrict.1 inferInstance)
  have ht : Tendsto (fun α : ℝ ↦ C * γ * m (ball (0 : E) 10) * ν (Ioi 0) *
      ENNReal.ofReal α ^ finrank ℝ E) (𝓝 0) (𝓝 0) := by
    simpa [finrank_pos.ne', Function.comp_def] using ((ENNReal.continuous_const_mul hK).comp
      ((ENNReal.continuous_pow (finrank ℝ E)).comp ENNReal.continuous_ofReal)).tendsto 0
  obtain ⟨a, ha, hsmall⟩ := Metric.eventually_nhds_iff.1
    (ht.eventually_le_const (pos_iff_ne_zero.2 hε))
  refine ⟨a / 2, half_pos ha, fun α hα ↦ ?_⟩
  rcases le_or_gt α 0 with h0 | h0
  · rw [renormProb_of_nonpos m γ ν h0, mul_zero]
    exact zero_le
  · calc C * m.renormProb γ ν α ≤ C * (γ * m (ball 0 (α * 10)) * ν (Ioi 0)) := by
          rw [mul_comm α]
          gcongr
          exact renormProb_le m γ ν α
      _ = C * γ * m (ball (0 : E) 10) * ν (Ioi 0) * ENNReal.ofReal α ^ finrank ℝ E := by
          rw [addHaar_ball_mul_of_pos m 0 h0, ENNReal.ofReal_pow h0.le]
          ring
      _ ≤ ε := hsmall (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; linarith)

/-- **Decay of the renormalisation probability.** For a measure `ν` of the radii that is finite on
`(0, ∞)` and a small value of `γ * ∫ (max ρ 0) ^ d ν(dρ)`, the renormalisation probability tends to
`0` at large scales. -/
theorem tendsto_renormProb_atTop [SigmaFinite ν] [IsFiniteMeasure (ν.restrict (Ioi 0))]
    (h : 4 * 3381 ^ finrank ℝ E * (γ * m (ball 0 100) *
      ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν) ≤ 1) :
    Tendsto (m.renormProb γ ν) atTop (𝓝 0) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On a one-point space the renormalisation event fails at every scale.
    refine tendsto_const_nhds.congr fun α ↦ ?_
    rw [renormProb_def, measure_mono_null (t := ∅) (fun μ hμ ↦ ?_) measure_empty]
    refine renormEvent_iff.1 hμ fun y _ ↦ ?_
    rw [Subsingleton.elim y 0]
    exact mem_ball_self (by linarith [RenormEvent.pos hμ])
  obtain ⟨a, ha, hsmall⟩ := exists_forall_le_mul_renormProb_le (m := m) (γ := γ) (ν := ν)
    (C := 2 * 3381 ^ finrank ℝ E) (by finiteness) one_ne_zero
  refine tendsto_renormProb_of_forall_mem_Icc (M := a / 10) (by positivity) (fun α hα ↦ ?_) ?_
  · rw [ENNReal.le_inv_iff_mul_le, mul_comm]
    exact hsmall α (by linarith [hα.2])
  · rw [ENNReal.le_inv_iff_mul_le, mul_comm, radiusTail_def]
    refine le_trans ?_ h
    gcongr
    exact Measure.restrict_le_self

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- For Lebesgue measure on a Euclidean space, the volume of the ball of radius `100` in the
condition on the intensity is at most `3381 ^ d`. -/
private theorem mul_volume_ball_mul_le (a b : ℝ≥0∞) :
    4 * 3381 ^ finrank ℝ E * (a * volume (ball (0 : E) 100) * b) ≤
      4 * 3381 ^ (2 * finrank ℝ E) * (a * b) := by
  have hball : volume (ball (0 : E) 100) ≤ 3381 ^ finrank ℝ E :=
    (TauCeti.volume_ball_le_ofReal_two_mul_pow (0 : E) _).trans (by gcongr; norm_num)
  calc 4 * 3381 ^ finrank ℝ E * (a * volume (ball (0 : E) 100) * b)
      ≤ 4 * 3381 ^ finrank ℝ E * (a * 3381 ^ finrank ℝ E * b) := by gcongr
    _ = _ := by ring

/-- **Decay of the renormalisation probability**, for Lebesgue measure on a Euclidean space: the
condition is `4 * 3381 ^ (2 * d) * (γ * ∫ (max ρ 0) ^ d ν(dρ)) ≤ 1`. -/
theorem tendsto_renormProb_atTop_of_volume [SigmaFinite ν] [IsFiniteMeasure (ν.restrict (Ioi 0))]
    (h : 4 * 3381 ^ (2 * finrank ℝ E) * (γ * ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν) ≤ 1) :
    Tendsto ((volume : Measure E).renormProb γ ν) atTop (𝓝 0) :=
  tendsto_renormProb_atTop ((mul_volume_ball_mul_le E _ _).trans h)

end InnerProductSpace

end MeasureTheory.Measure

/-! ### No percolation at small intensity -/

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ≥0} {ν : Measure ℝ}
  [SigmaFinite ν] [IsFiniteMeasure (ν.restrict (Ioi 0))]

/-- **No percolation at small intensity**, for a norm on a space of finite dimension `d` and a Haar
measure `m`: the cluster of the origin of a Poisson Boolean model is almost surely bounded if
`4 * 3381 ^ d * (γ * m (ball 0 100) * ∫ (max ρ 0) ^ d ν(dρ)) ≤ 1`. -/
theorem IsPoissonRandomMeasure.measure_percolates_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {N : Ω → Measure (E × ℝ)} (hN : IsPoissonRandomMeasure P N (γ • m.prod ν))
    (h : 4 * 3381 ^ finrank ℝ E * (γ * m (ball 0 100) *
      ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν) ≤ 1) :
    P {ω | (N ω).Percolates} = 0 :=
  hN.measure_percolates_eq_zero_of_tendsto_renormProb (tendsto_renormProb_atTop h)
    (by simpa using tendsto_mul_radiusTail_atTop h ENNReal.one_ne_top)

/-- **No percolation at small intensity**, for Lebesgue measure on a Euclidean space: the condition
is `4 * 3381 ^ (2 * d) * (γ * ∫ (max ρ 0) ^ d ν(dρ)) ≤ 1`. -/
theorem IsPoissonRandomMeasure.measure_percolates_eq_zero_of_volume {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {N : Ω → Measure (E × ℝ)}
    (hN : IsPoissonRandomMeasure P N (γ • (volume : Measure E).prod ν))
    (h : 4 * 3381 ^ (2 * finrank ℝ E) * (γ * ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν) ≤ 1) :
    P {ω | (N ω).Percolates} = 0 :=
  hN.measure_percolates_eq_zero ((mul_volume_ball_mul_le E _ _).trans h)

end TauCeti.Probability

namespace TauCeti

/-! ### The critical intensity -/

/-- The explicit **subcritical constant** `1 / (4 * 3381 ^ (2 * d))`: the Boolean model on `ℝ^d`
with a finite radius law `ν` does not percolate when `γ * ∫ (max ρ 0) ^ d ν(dρ)` is at most this
constant. -/
noncomputable def booleanSubcriticalConstant (d : ℕ) : ℝ≥0∞ :=
  (4 * 3381 ^ (2 * d))⁻¹

theorem booleanSubcriticalConstant_def (d : ℕ) :
    booleanSubcriticalConstant d = (4 * 3381 ^ (2 * d))⁻¹ := (rfl)

@[simp]
theorem booleanSubcriticalConstant_ne_zero (d : ℕ) : booleanSubcriticalConstant d ≠ 0 := by
  rw [booleanSubcriticalConstant_def, ENNReal.inv_ne_zero]
  finiteness

@[simp]
theorem booleanSubcriticalConstant_ne_top (d : ℕ) : booleanSubcriticalConstant d ≠ ∞ := by
  simp [booleanSubcriticalConstant_def]

/-- The condition `a ≤ booleanSubcriticalConstant d` without the inverse in the constant. -/
theorem le_booleanSubcriticalConstant_iff {d : ℕ} {a : ℝ≥0∞} :
    a ≤ booleanSubcriticalConstant d ↔ 4 * 3381 ^ (2 * d) * a ≤ 1 := by
  rw [booleanSubcriticalConstant_def, ENNReal.le_inv_iff_mul_le, mul_comm]

/-- When the radius has a finite moment of order `d`, all sufficiently small intensities satisfy
the condition `γ * ∫ (max ρ 0) ^ d ν(dρ) < booleanSubcriticalConstant d`. -/
theorem eventually_mul_lt_booleanSubcriticalConstant {d : ℕ} {ν : Measure ℝ}
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν ≠ ∞) :
    ∀ᶠ γ : ℝ≥0 in 𝓝 0,
      (γ : ℝ≥0∞) * ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν < booleanSubcriticalConstant d := by
  have ht : Tendsto (fun γ : ℝ≥0 ↦ (γ : ℝ≥0∞) * ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν) (𝓝 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 (tendsto_id (x := 𝓝 (0 : ℝ≥0))))
      (.inr hν)
  exact ht.eventually_lt_const (pos_iff_ne_zero.2 (booleanSubcriticalConstant_ne_zero d))

variable {d : ℕ} {γ : ℝ≥0} {ν : Measure ℝ}

section FiniteOnPositiveRadii

variable [SigmaFinite ν] [IsFiniteMeasure (ν.restrict (Ioi 0))]

/-- **No percolation up to the explicit constant**: if `γ * ∫ (max ρ 0) ^ d ν(dρ)` is at most
`booleanSubcriticalConstant d`, then percolation has probability `0` in the Boolean model on
`ℝ^d`. -/
theorem booleanLaw_setOf_percolates_eq_zero_of_mul_le
    (h : (γ : ℝ≥0∞) * ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν ≤ booleanSubcriticalConstant d) :
    booleanLaw d γ ν {μ | μ.Percolates} = 0 := by
  refine (isPoissonRandomMeasure_booleanLaw d γ ν).measure_percolates_eq_zero_of_volume ?_
  simpa using le_booleanSubcriticalConstant_iff.1 h

variable (d ν) in
/-- **A lower bound for the critical intensity**: it is at least
`booleanSubcriticalConstant d / ∫ (max ρ 0) ^ d ν(dρ)`. -/
theorem booleanSubcriticalConstant_div_le_booleanCriticalIntensity :
    booleanSubcriticalConstant d / ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν ≤ booleanCriticalIntensity d ν :=
  ENNReal.le_of_forall_nnreal_lt fun _ hγ ↦ le_booleanCriticalIntensity <|
    booleanLaw_setOf_percolates_eq_zero_of_mul_le (ENNReal.mul_lt_of_lt_div hγ).le

end FiniteOnPositiveRadii

variable [IsFiniteMeasure ν]

/-- When the moment of order `d` of the radius is infinite, the Boolean model on `ℝ^d` percolates
almost surely at every positive intensity. -/
theorem booleanLaw_setOf_percolates_eq_one (hγ : γ ≠ 0)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν = ∞) :
    booleanLaw d γ ν {μ | μ.Percolates} = 1 := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at hν
  have := NeZero.mk hd
  refine le_antisymm prob_le_one ?_
  calc 1 = booleanLaw d γ ν {μ | μ.ballUnion = univ} := by
        rw [booleanLaw_setOf_ballUnion_eq_univ hd, ite_eq_left ⟨pos_iff_ne_zero.2 hγ, hν⟩]
    _ ≤ _ := measure_mono fun μ hμ ↦ Measure.percolates_of_ballUnion_eq_univ hμ

variable (d ν) in
/-- **Gouéré's theorem**: the Boolean model on `ℝ^d` has a subcritical phase, `γ_c(ν) > 0`, if and
only if the radius has a finite moment of order `d`. -/
theorem booleanCriticalIntensity_pos_iff :
    0 < booleanCriticalIntensity d ν ↔ ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν < ∞ := by
  refine ⟨fun h ↦ lt_top_iff_ne_top.2 fun hν ↦ h.not_ge ?_, fun h ↦ ?_⟩
  · refine booleanCriticalIntensity_le fun γ hγ ↦ ?_
    by_contra! h0
    rw [booleanLaw_setOf_percolates_eq_one (ENNReal.coe_pos.1 h0).ne' hν] at hγ
    exact one_ne_zero hγ
  · exact (ENNReal.div_pos (by simp) h.ne).trans_le
      (booleanSubcriticalConstant_div_le_booleanCriticalIntensity d ν)

end TauCeti
