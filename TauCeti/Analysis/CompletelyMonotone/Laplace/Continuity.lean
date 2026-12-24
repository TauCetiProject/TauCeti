/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Analysis.CompletelyMonotone.Laplace.MassFunction
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.Limits
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Tight.Basic

/-!
# Continuity theorem for Laplace transforms on `ℝ≥0`

Pointwise convergence of the Laplace transforms of finite or probability measures on `ℝ≥0`
implies tightness (through the Markov tail bound
`TauCeti.measure_compl_closedBall_le_sub_laplaceTransform_div`) and hence weak convergence (through
Prokhorov's theorem and Laplace determinacy
`TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq`).

For possibly infinite measures `μ k` on `ℝ≥0` whose exponential kernels are integrable at every
`t > 0` and whose Laplace transforms converge pointwise to `F` on `(0, ∞)`, the limit `F` is
completely monotone on `(0, ∞)` and is therefore represented by a measure `ν` on `ℝ≥0`. Applying
weak convergence to the exponentially tilted finite measures `e^{-ap} μ k` and letting `a ↓ 0`
gives convergence of the cumulative mass functions `massFunction (μ k) v → massFunction ν v` at
every continuity point `v` of `ν`.

## Main results

* `TauCeti.isTightMeasureSet_of_tendsto_laplaceTransform`: pointwise convergence of Laplace
  transforms of finite measures on `[0, ∞)` to a function right-continuous at `0` implies tightness.
* `TauCeti.tendsto_laplaceTransform_of_tendsto_finiteMeasure`: weak convergence of finite measures
  implies pointwise convergence of their Laplace transforms on `[0, ∞)`.
* `TauCeti.tendsto_probabilityMeasure_iff_tendsto_laplaceTransform`: weak convergence of
  probability measures on `ℝ≥0` is equivalent to pointwise convergence of their Laplace transforms
  on `(0, ∞)`.
* `TauCeti.tendsto_finiteMeasure_iff_tendsto_laplaceTransform`: weak convergence of finite measures
  on `ℝ≥0` is equivalent to pointwise convergence of their Laplace transforms on `[0, ∞)`.
* `TauCeti.RepresentsLaplaceOnIoi.tendsto_massFunction`: if `ν` represents the pointwise limit `F`
  of the Laplace transforms on `(0, ∞)`, then `massFunction (μ k) v → massFunction ν v` at every
  point `v` with `ν {p | (p : ℝ) = v} = 0`.
* `TauCeti.tendsto_massFunction_of_tendsto_laplaceTransform`: existence of the representing limit
  measure `ν` together with convergence of the mass functions at its continuity points.

## References

* J. Korevaar, *Tauberian Theory: A Century of Developments*, Grundlehren der mathematischen
  Wissenschaften 329, Springer, 2004, Theorem IV.7.1, p. 192.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

/-! ## Tightness and weak convergence of finite measures -/

/-- Pointwise convergence of the Laplace transforms of finite measures on `ℝ≥0` at every `t ≥ 0`
to a function right-continuous at `0` implies tightness. -/
theorem isTightMeasureSet_of_tendsto_laplaceTransform {μ : ℕ → Measure ℝ≥0}
    [∀ n, IsFiniteMeasure (μ n)] {f : ℝ → ℝ} (hf : ContinuousWithinAt f (Ici 0) 0)
    (h : ∀ t ≥ 0, Tendsto (fun n ↦ laplaceTransform (μ n) t) atTop (𝓝 (f t))) :
    IsTightMeasureSet (range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε_top : ε = ∞
  · exact ⟨∅, isCompact_empty, fun ν _ ↦ by simp [hε_top]⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  have hc_pos : 0 < 1 - Real.exp (-1 : ℝ) := by
    have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  set c : ℝ := 1 - Real.exp (-1 : ℝ) with hc_def
  -- Choose `x > 0` where `f` has dropped from `f 0` by less than `ε.toReal * c / 2`.
  have hcw : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    hf.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  obtain ⟨x, hx, hx_pos⟩ :=
    ((hcw.eventually (eventually_gt_nhds (by linarith [mul_pos hε_pos hc_pos] :
      f 0 - ε.toReal * c / 2 < f 0))).and self_mem_nhdsWithin).exists
  have hgap : Tendsto (fun n ↦ laplaceTransform (μ n) 0 - laplaceTransform (μ n) x) atTop
      (𝓝 (f 0 - f x)) :=
    (h 0 le_rfl).sub (h x hx_pos.le)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hgap.eventually (eventually_lt_nhds (by linarith [mul_pos hε_pos hc_pos] :
      f 0 - f x < ε.toReal * c)))
  -- Handle the finitely many initial measures directly, and the tail by the Markov bound.
  obtain ⟨K, hK_compact, hK_tail⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_range_of_finite fun n : {n : ℕ // n < N} ↦ μ n) ε hε
  refine ⟨K ∪ Metric.closedBall (0 : ℝ≥0) x⁻¹,
    hK_compact.union (isCompact_closedBall _ _), ?_⟩
  rintro ν ⟨n, rfl⟩
  by_cases hn : n < N
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans
      (hK_tail (μ n) ⟨⟨n, hn⟩, rfl⟩)
  have hnum : (μ n).real univ - laplaceTransform (μ n) x ≤ ε.toReal * c := by
    simpa only [laplaceTransform_zero] using (hN n (le_of_not_gt hn)).le
  calc
    μ n (K ∪ Metric.closedBall (0 : ℝ≥0) x⁻¹)ᶜ
        ≤ μ n (Metric.closedBall (0 : ℝ≥0) x⁻¹)ᶜ :=
      measure_mono (compl_subset_compl.mpr subset_union_right)
    _ ≤ ENNReal.ofReal (((μ n).real univ - laplaceTransform (μ n) x) /
          (1 - Real.exp (-(x * x⁻¹)))) :=
      measure_compl_closedBall_le_sub_laplaceTransform_div (μ n) hx_pos (inv_pos.mpr hx_pos)
    _ ≤ ENNReal.ofReal ε.toReal := by
      rw [mul_inv_cancel₀ hx_pos.ne', ← hc_def]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hc_pos).2 hnum)
    _ ≤ ε := ENNReal.ofReal_le_of_le_toReal le_rfl

/-- Weak convergence of finite measures on `ℝ≥0` implies pointwise convergence of their Laplace
transforms at every nonnegative parameter. -/
theorem tendsto_laplaceTransform_of_tendsto_finiteMeasure {ι : Type*} {L : Filter ι}
    {μ : ι → FiniteMeasure ℝ≥0} {μ₀ : FiniteMeasure ℝ≥0} (h : Tendsto μ L (𝓝 μ₀))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i ↦ laplaceTransform (μ i : Measure ℝ≥0) t) L
      (𝓝 (laplaceTransform (μ₀ : Measure ℝ≥0) t)) := by
  have hw := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (laplaceKernelBoundedContinuous ht)
  simpa only [laplaceTransform_apply, laplaceKernelBoundedContinuous_apply] using hw

/-- **Continuity theorem for probability measures on `ℝ≥0`.** A sequence of probability measures on
`ℝ≥0` converges weakly if and only if their Laplace transforms converge pointwise on `(0, ∞)`. -/
theorem tendsto_probabilityMeasure_iff_tendsto_laplaceTransform
    {μ : ℕ → ProbabilityMeasure ℝ≥0} {μ₀ : ProbabilityMeasure ℝ≥0} :
    Tendsto μ atTop (𝓝 μ₀) ↔
      ∀ t > 0, Tendsto (fun n ↦ laplaceTransform (μ n : Measure ℝ≥0) t) atTop
        (𝓝 (laplaceTransform (μ₀ : Measure ℝ≥0) t)) := by
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ?_⟩
  · have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
      (laplaceKernelBoundedContinuous ht.le)
    simpa only [laplaceTransform_apply, laplaceKernelBoundedContinuous_apply] using hw
  · have h0 : ∀ t ≥ 0, Tendsto (fun n ↦ laplaceTransform (μ n : Measure ℝ≥0) t) atTop
        (𝓝 (laplaceTransform (μ₀ : Measure ℝ≥0) t)) := by
      intro t ht
      rcases ht.eq_or_lt with rfl | ht
      · simpa only [laplaceTransform_zero, probReal_univ] using tendsto_const_nhds
      · exact h t ht
    have htight : IsTightMeasureSet (range fun n ↦ (μ n : Measure ℝ≥0)) :=
      isTightMeasureSet_of_tendsto_laplaceTransform
        ((continuousOn_Ici_laplaceTransform (μ₀ : Measure ℝ≥0)).continuousWithinAt
          (mem_Ici.mpr le_rfl)) h0
    have hcompact : IsCompact (closure (range μ)) :=
      isCompact_closure_of_isTightMeasureSet (htight.subset (by
        rintro - ⟨ν, ⟨n, rfl⟩, rfl⟩
        exact mem_range_self n))
    refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
    obtain ⟨μ', -, hμ'⟩ := hcompact.ultrafilter_le_nhds (U.map μ)
      (.trans (by simp) (monotone_principal subset_closure))
    suffices (μ' : Measure ℝ≥0) = (μ₀ : Measure ℝ≥0) by
      have hμeq : μ' = μ₀ := ProbabilityMeasure.toMeasure_injective this
      exact hμeq ▸ hμ'
    refine Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ ?_
    have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ'
      (laplaceKernelBoundedContinuous (Nat.cast_nonneg n))
    simp only [laplaceKernelBoundedContinuous_apply] at hw
    exact tendsto_nhds_unique (by simpa only [laplaceTransform_apply] using hw)
      ((h0 n (Nat.cast_nonneg n)).mono_left hU)

/-- **Continuity theorem for finite measures on `ℝ≥0`.** A sequence of finite measures on `ℝ≥0`
converges weakly if and only if their Laplace transforms converge pointwise on `[0, ∞)`. -/
theorem tendsto_finiteMeasure_iff_tendsto_laplaceTransform
    {μ : ℕ → FiniteMeasure ℝ≥0} {μ₀ : FiniteMeasure ℝ≥0} :
    Tendsto μ atTop (𝓝 μ₀) ↔
      ∀ t ≥ 0, Tendsto (fun n ↦ laplaceTransform (μ n : Measure ℝ≥0) t) atTop
        (𝓝 (laplaceTransform (μ₀ : Measure ℝ≥0) t)) := by
  refine ⟨fun h t ht ↦ tendsto_laplaceTransform_of_tendsto_finiteMeasure h ht, fun h ↦ ?_⟩
  have hreal (ν : FiniteMeasure ℝ≥0) : (ν : Measure ℝ≥0).real univ = ν.mass := by
    simp [measureReal_def, ← FiniteMeasure.ennreal_mass]
  have hmass : Tendsto (fun n ↦ (μ n).mass) atTop (𝓝 μ₀.mass) :=
    NNReal.tendsto_coe.1 (by simpa only [laplaceTransform_zero, hreal] using h 0 le_rfl)
  by_cases hμ₀ : μ₀ = 0
  · subst hμ₀
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa using hmass)
  have hm : 0 < μ₀.mass := pos_iff_ne_zero.mpr (by rwa [ne_eq, FiniteMeasure.mass_zero_iff])
  have hne : ∀ᶠ n in atTop, μ n ≠ 0 := by
    filter_upwards [hmass.eventually (lt_mem_nhds hm)] with n hn h0
    simp [h0] at hn
  have hnorm_lap {ν : FiniteMeasure ℝ≥0} (hν : ν ≠ 0) (t : ℝ) :
      laplaceTransform (ν.normalize : Measure ℝ≥0) t =
        (ν.mass : ℝ)⁻¹ * laplaceTransform (ν : Measure ℝ≥0) t := by
    rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hν, laplaceTransform_apply,
      laplaceTransform_apply, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
      NNReal.coe_inv]
  have hnorm : Tendsto (fun n ↦ (μ n).normalize) atTop (𝓝 μ₀.normalize) := by
    refine tendsto_probabilityMeasure_iff_tendsto_laplaceTransform.mpr fun t ht ↦ ?_
    have hlim := (((NNReal.continuous_coe.tendsto _).comp hmass).inv₀
      (NNReal.coe_ne_zero.mpr hm.ne')).mul (h t ht.le)
    rw [← hnorm_lap hμ₀ t] at hlim
    refine hlim.congr' ?_
    filter_upwards [hne] with n hn
    exact (hnorm_lap hn t).symm
  exact FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass hnorm hmass

/-! ## Exponential tilts and convergence of mass functions -/

/-- Tilting a measure on `ℝ≥0` by an integrable exponential density `p ↦ e^{-ap}` produces a
finite measure. -/
private theorem isFiniteMeasure_withDensity_exp_neg_mul {μ : Measure ℝ≥0} {a : ℝ}
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(a * (p : ℝ)))) μ) :
    IsFiniteMeasure (μ.withDensity fun p : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * (p : ℝ))))) :=
  isFiniteMeasure_withDensity_ofReal hμ.hasFiniteIntegral

/-- Tilting a measure on `ℝ≥0` by `p ↦ e^{-ap}` shifts its Laplace transform by `a`. -/
private theorem laplaceTransform_withDensity_exp_neg_mul (μ : Measure ℝ≥0) (a t : ℝ) :
    laplaceTransform (μ.withDensity fun p : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * (p : ℝ))))) t =
      laplaceTransform μ (t + a) := by
  rw [laplaceTransform_apply, laplaceTransform_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1 with p
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
  congr 1
  ring

/-- For `a ≥ 0`, the mass of `[0, v]` under the tilted measure `e^{-ap} μ` is sandwiched between
`e^{-av} μ [0, v]` and `μ [0, v]`. -/
private theorem withDensity_exp_neg_mul_real_Iic_bounds {μ : Measure ℝ≥0} {a : ℝ} (ha : 0 ≤ a)
    (v : ℝ≥0)
    [IsFiniteMeasure (μ.withDensity fun p : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * (p : ℝ)))))] :
    Real.exp (-(a * (v : ℝ))) * massFunction μ v ≤
        (μ.withDensity fun p : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * (p : ℝ))))).real (Iic v) ∧
      (μ.withDensity fun p : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * (p : ℝ))))).real (Iic v) ≤
        massFunction μ v := by
  set τ : Measure ℝ≥0 := μ.withDensity fun p : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * (p : ℝ))))
  have hlow_enn : ENNReal.ofReal (Real.exp (-(a * (v : ℝ)))) * μ (Iic v) ≤ τ (Iic v) := by
    rw [withDensity_apply _ measurableSet_Iic, ← setLIntegral_const (Iic v)]
    refine setLIntegral_mono' measurableSet_Iic fun p hp ↦ ENNReal.ofReal_le_ofReal ?_
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hp) ha))
  have hhigh_enn : τ (Iic v) ≤ μ (Iic v) := by
    rw [withDensity_apply _ measurableSet_Iic, ← setLIntegral_one (Iic v)]
    refine setLIntegral_mono' measurableSet_Iic fun p _ ↦ ENNReal.ofReal_le_one.mpr ?_
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha p.coe_nonneg))
  have hμ_fin : μ (Iic v) ≠ ∞ := by
    have hlt : ENNReal.ofReal (Real.exp (-(a * (v : ℝ)))) * μ (Iic v) < ∞ :=
      hlow_enn.trans_lt (measure_lt_top τ (Iic v))
    have hpos : ENNReal.ofReal (Real.exp (-(a * (v : ℝ)))) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
    intro htop
    rw [htop, ENNReal.mul_top hpos] at hlt
    exact lt_irrefl _ hlt
  have hτ_fin : τ (Iic v) ≠ ∞ := measure_ne_top τ (Iic v)
  rw [massFunction_coe, measureReal_def, measureReal_def]
  refine ⟨?_, ENNReal.toReal_mono hμ_fin hhigh_enn⟩
  have htr := ENNReal.toReal_mono hτ_fin hlow_enn
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr

/-- At a positive tilt `a > 0`, the tilted measures `e^{-ap} μ k` converge weakly to `e^{-ap} ν`,
so their masses of `[0, v₀]` converge whenever `ν {v₀} = 0`. -/
private theorem tendsto_withDensity_exp_neg_mul_real_Iic {μ : ℕ → Measure ℝ≥0} {ν : Measure ℝ≥0}
    {F : ℝ → ℝ} (hν : RepresentsLaplaceOnIoi ν F)
    (hμ : ∀ k, ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) (μ k))
    (hF : ∀ t > (0 : ℝ), Tendsto (fun k ↦ laplaceTransform (μ k) t) atTop (𝓝 (F t)))
    {a : ℝ} (ha : 0 < a) {v₀ : ℝ≥0} (hv : ν {v₀} = 0) :
    Tendsto (fun k ↦
      (μ k |>.withDensity fun p : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * (p : ℝ))))).real (Iic v₀))
      atTop
      (𝓝 ((ν.withDensity fun p : ℝ≥0 ↦
        ENNReal.ofReal (Real.exp (-(a * (p : ℝ))))).real (Iic v₀))) := by
  let τ : ℕ → FiniteMeasure ℝ≥0 := fun k ↦
    ⟨(μ k).withDensity fun p : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * (p : ℝ)))),
      isFiniteMeasure_withDensity_exp_neg_mul (hμ k a ha)⟩
  let τ₀ : FiniteMeasure ℝ≥0 :=
    ⟨ν.withDensity fun p : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(a * (p : ℝ)))),
      isFiniteMeasure_withDensity_exp_neg_mul (hν.integrable ha)⟩
  have hweak : Tendsto τ atTop (𝓝 τ₀) := by
    refine tendsto_finiteMeasure_iff_tendsto_laplaceTransform.mpr fun t ht ↦ ?_
    have hta : 0 < t + a := by linarith
    simpa only [τ, τ₀, FiniteMeasure.toMeasure_mk, laplaceTransform_withDensity_exp_neg_mul,
      hν.eq_laplaceTransform hta] using hF (t + a) hta
  have hfr : (τ₀ : Measure ℝ≥0) (frontier (Iic v₀)) = 0 := by
    have hsub : frontier (Iic v₀) ⊆ {v₀} := by
      rw [frontier, closure_Iic, interior_Iic]
      intro p hp
      exact le_antisymm hp.1 (not_lt.mp hp.2)
    refine measure_mono_null hsub ?_
    rw [FiniteMeasure.toMeasure_mk, withDensity_apply _ (measurableSet_singleton v₀),
      setLIntegral_measure_zero _ _ hv]
  have hmeas := FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto hweak hfr
  exact (ENNReal.tendsto_toReal (measure_ne_top (τ₀ : Measure ℝ≥0) (Iic v₀))).comp hmeas

/-! ## Continuity theorem for mass functions -/

/-- **Continuity theorem for mass functions.** Let `μ k` be measures on `ℝ≥0` with integrable
exponential kernels at every `t > 0`, whose Laplace transforms converge pointwise to `F` on
`(0, ∞)`. If a measure `ν` represents `F` on `(0, ∞)`, then the mass functions of `μ k` converge
to that of `ν` at every point `v` that `ν` does not charge. -/
theorem RepresentsLaplaceOnIoi.tendsto_massFunction {μ : ℕ → Measure ℝ≥0} {ν : Measure ℝ≥0}
    {F : ℝ → ℝ} (hν : RepresentsLaplaceOnIoi ν F)
    (hμ : ∀ k, ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) (μ k))
    (hF : ∀ t > (0 : ℝ), Tendsto (fun k ↦ laplaceTransform (μ k) t) atTop (𝓝 (F t)))
    {v : ℝ} (hv : ν {p : ℝ≥0 | (p : ℝ) = v} = 0) :
    Tendsto (fun k ↦ massFunction (μ k) v) atTop (𝓝 (massFunction ν v)) := by
  by_cases hv0 : v < 0
  · simp only [massFunction_of_neg _ hv0]
    exact tendsto_const_nhds
  push Not at hv0
  let v₀ : ℝ≥0 := ⟨v, hv0⟩
  have hv_sing : ν {v₀} = 0 := by
    convert hv using 2
    ext p
    exact ⟨fun hp ↦ congrArg NNReal.toReal (mem_singleton_iff.mp hp),
      fun hp ↦ mem_singleton_iff.mpr (NNReal.coe_injective hp)⟩
  have hv_coe : (v₀ : ℝ) = v := rfl
  have hc (c : ℝ) : Tendsto (fun a : ℝ ↦ Real.exp (c * (a * v)) * massFunction ν v) (𝓝[>] 0)
      (𝓝 (massFunction ν v)) := by
    have hcont : Continuous fun a : ℝ ↦ Real.exp (c * (a * v)) * massFunction ν v := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun B hB ↦ ?_⟩
  · -- Lower bound: pick `a > 0` with `b < e^{-av} U₀ ≤ τ₀ [0, v₀]`.
    obtain ⟨a, ha_lt, ha_pos⟩ :=
      (((hc (-1)).eventually (eventually_gt_nhds hb)).and self_mem_nhdsWithin).exists
    rw [neg_one_mul] at ha_lt
    have := isFiniteMeasure_withDensity_exp_neg_mul (hν.integrable ha_pos)
    have hτ₀ := (withDensity_exp_neg_mul_real_Iic_bounds (μ := ν) ha_pos.le v₀).1
    have hlim := tendsto_withDensity_exp_neg_mul_real_Iic hν hμ hF ha_pos hv_sing
    filter_upwards [hlim.eventually (eventually_gt_nhds (ha_lt.trans_le (hv_coe ▸ hτ₀)))] with k hk
    have := isFiniteMeasure_withDensity_exp_neg_mul (hμ k a ha_pos)
    exact hk.trans_le (withDensity_exp_neg_mul_real_Iic_bounds (μ := μ k) ha_pos.le v₀).2
  · -- Upper bound: pick `a > 0` with `e^{av} τ₀ [0, v₀] ≤ e^{av} U₀ < B`.
    obtain ⟨a, ha_lt, ha_pos⟩ :=
      (((hc 1).eventually (eventually_lt_nhds hB)).and self_mem_nhdsWithin).exists
    rw [one_mul] at ha_lt
    have := isFiniteMeasure_withDensity_exp_neg_mul (hν.integrable ha_pos)
    have hτ₀ := mul_le_mul_of_nonneg_left
      (withDensity_exp_neg_mul_real_Iic_bounds (μ := ν) ha_pos.le v₀).2 (Real.exp_pos (a * v)).le
    have hlim := (tendsto_withDensity_exp_neg_mul_real_Iic hν hμ hF ha_pos hv_sing).const_mul
      (Real.exp (a * v))
    filter_upwards [hlim.eventually (eventually_lt_nhds (hτ₀.trans_lt ha_lt))] with k hk
    have := isFiniteMeasure_withDensity_exp_neg_mul (hμ k a ha_pos)
    have hlow := (withDensity_exp_neg_mul_real_Iic_bounds (μ := μ k) ha_pos.le v₀).1
    have hmul := mul_le_mul_of_nonneg_left (hv_coe ▸ hlow) (Real.exp_pos (a * v)).le
    have hcancel : Real.exp (a * v) * (Real.exp (-(a * v)) * massFunction (μ k) v) =
        massFunction (μ k) v := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    exact (hcancel ▸ hmul).trans_lt hk

/-- **Continuity theorem for Laplace transforms on `ℝ≥0`** (Korevaar, Theorem IV.7.1). If the
Laplace transforms of measures `μ k` on `ℝ≥0`, each with integrable exponential kernel at every
positive parameter, converge pointwise to `F t` at every `t > 0`, then there is a measure `ν` on
`ℝ≥0` representing `F` on `(0, ∞)` in the sense of `TauCeti.RepresentsLaplaceOnIoi`, and the mass
functions of `μ k` converge to that of `ν` at every point `v` that `ν` does not charge. -/
theorem tendsto_massFunction_of_tendsto_laplaceTransform {μ : ℕ → Measure ℝ≥0} {F : ℝ → ℝ}
    (hμ : ∀ k, ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * p))) (μ k))
    (hF : ∀ t > (0 : ℝ), Tendsto (fun k ↦ laplaceTransform (μ k) t) atTop (𝓝 (F t))) :
    ∃ ν : Measure ℝ≥0, RepresentsLaplaceOnIoi ν F ∧
      ∀ v : ℝ, ν {p : ℝ≥0 | (p : ℝ) = v} = 0 →
        Tendsto (fun k ↦ massFunction (μ k) v) atTop (𝓝 (massFunction ν v)) := by
  have hcm : IsCompletelyMonotoneOnIoi F :=
    isCompletelyMonotoneOnIoi_of_tendsto
      (.of_forall fun k ↦
        (representsLaplaceOnIoi_iff.mpr ⟨hμ k, fun _ _ ↦ rfl⟩).isCompletelyMonotoneOnIoi)
      hF
  obtain ⟨ν, hν⟩ := exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hcm
  exact ⟨ν, hν, fun _ hv ↦ hν.tendsto_massFunction hμ hF hv⟩

end TauCeti
