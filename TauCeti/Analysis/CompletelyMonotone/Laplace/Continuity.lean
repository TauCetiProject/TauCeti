/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.MassFunction
import TauCeti.Analysis.Polynomial.OneSidedApproximation
import TauCeti.Analysis.SpecialFunctions.Ramp
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# The continuity theorem for Laplace transforms of measures on `[0, ∞)`

Let `μᵢ` and `ν` be measures on `ℝ≥0`, possibly of infinite total mass, whose exponential kernel
`e^{-p}` is integrable. If the Laplace transforms of the `μᵢ` converge to that of `ν` at the
integers `1, 2, 3, …`, then the mass functions `μᵢ [0, v]` converge to `ν [0, v]` at every `v` at
which the mass function of `ν` is continuous.

The proof is Karamata's. For every `v` and `δ, ε > 0` there is a polynomial `P` such that
`e^{-p} P(e^{-p})` lies between the indicator of `[0, v]` and that of `[0, v + δ]` plus
`ε e^{-p}`. The integral of `e^{-p} P(e^{-p})` is a linear combination, independent of the
measure, of the values of the Laplace transform at `1, …, deg P + 1`, and it squeezes the mass
function.

## Main results

* `TauCeti.exists_polynomial_massFunction_le`: the squeeze of the mass function between linear
  combinations of values of the Laplace transform, with coefficients independent of the measure.
* `TauCeti.tendsto_massFunction_of_tendsto_laplaceTransform_nat`: the continuity theorem.

## References

* J. Karamata, *Über die Hardy–Littlewoodschen Umkehrungen des Abelschen Stetigkeitssatzes*,
  Math. Z. **32** (1930), 319–320.
* J. Korevaar, *Tauberian Theory: A Century of Developments* (2004), Theorem IV.7.1, p. 192.
-/

public section

open Filter Finset MeasureTheory Polynomial Set Topology
open scoped NNReal

namespace TauCeti

/-- For every `v` and `δ, ε > 0`, some `e^{-p} P(e^{-p})` with a polynomial `P` lies on `[0, ∞)`
between the indicator of `p ≤ v` and that of `p ≤ v + δ` plus `ε e^{-p}`. -/
private theorem exists_polynomial_exp_neg (v : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ P : ℝ[X], ∀ p : ℝ, 0 ≤ p →
      (Iic v).indicator 1 p ≤ Real.exp (-p) * P.eval (Real.exp (-p)) ∧
        Real.exp (-p) * P.eval (Real.exp (-p)) ≤
          (Iic (v + δ)).indicator 1 p + ε * Real.exp (-p) := by
  set b := Real.exp (-(v + δ))
  set w := Real.exp (-v) - b
  have hb : 0 < b := Real.exp_pos _
  have hw : 0 < w := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  -- approximate the ramp from `b` to `e^{-v}`, divided by `u`
  obtain ⟨P, hP⟩ := exists_polynomial_ge_of_continuousOn (a := 0) (b := 1)
    (f := fun u ↦ ramp b w u / max u b)
    (by fun_prop (disch := exact fun u _ ↦ (lt_max_of_lt_right hb).ne')) hε
  refine ⟨P, fun p hp ↦ ?_⟩
  set u := Real.exp (-p) with hu
  have hu0 : 0 < u := Real.exp_pos _
  obtain ⟨h₁, h₂⟩ := hP u ⟨hu0.le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hf : u * (ramp b w u / max u b) = ramp b w u := by
    rcases le_total b u with h | h
    · rw [max_eq_left h, mul_div_cancel₀ _ hu0.ne']
    · simp [ramp_eq_zero hw.le h]
  have hlow : (Iic v).indicator 1 p ≤ ramp b w u := by
    by_cases h : p ≤ v
    · rw [ramp_eq_one hw (by simpa [w, hu] using h)]
      exact indicator_le_self' (fun _ _ ↦ zero_le_one) p
    · rw [indicator_of_notMem (by simpa using h)]
      exact ramp_nonneg _ _ _
  have hupp : ramp b w u ≤ (Iic (v + δ)).indicator 1 p := by
    by_cases h : p ≤ v + δ
    · rw [indicator_of_mem (by simpa using h)]
      exact ramp_le_one _ _ _
    · rw [ramp_eq_zero hw.le (Real.exp_le_exp.2 (by linarith))]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) p
  have h₁' := mul_le_mul_of_nonneg_left h₁ hu0.le
  have h₂' := mul_le_mul_of_nonneg_left h₂ hu0.le
  rw [hf] at h₁'
  rw [mul_add, hf, mul_comm u ε] at h₂'
  exact ⟨hlow.trans h₁', h₂'.trans (by gcongr)⟩

/-- The integral of `e^{-p} P(e^{-p})` is a linear combination of values of the Laplace transform
at positive integers. -/
private theorem hasIntegral_exp_neg_mul_eval {μ : Measure ℝ≥0}
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(p : ℝ))) μ) (P : ℝ[X]) :
    Integrable (fun p : ℝ≥0 ↦ Real.exp (-(p : ℝ)) * P.eval (Real.exp (-(p : ℝ)))) μ ∧
      ∫ p : ℝ≥0, Real.exp (-(p : ℝ)) * P.eval (Real.exp (-(p : ℝ))) ∂μ =
        ∑ k ∈ range (P.natDegree + 1), P.coeff k * laplaceTransform μ (k + 1) := by
  have he : (fun p : ℝ≥0 ↦ Real.exp (-(p : ℝ)) * P.eval (Real.exp (-(p : ℝ)))) =
      fun p : ℝ≥0 ↦
        ∑ k ∈ range (P.natDegree + 1), P.coeff k * Real.exp (-((k + 1) * (p : ℝ))) := by
    funext p
    rw [eval_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
    ring_nf
  have hi (k : ℕ) : Integrable
      (fun p : ℝ≥0 ↦ P.coeff k * Real.exp (-((k + 1) * (p : ℝ)))) μ :=
    (integrable_exp_neg_mul_of_le (s := 1) (by simpa using hμ)
      (le_add_of_nonneg_left k.cast_nonneg)).const_mul _
  rw [he]
  refine ⟨integrable_finsetSum _ fun k _ ↦ hi k, ?_⟩
  simp_rw [integral_finsetSum _ fun k _ ↦ hi k, integral_const_mul, laplaceTransform_apply]

/-- **The squeeze of a mass function by Laplace transforms.** For every `v` and `δ, ε > 0` there
is a polynomial `P` such that, for every measure `μ` on `ℝ≥0` with integrable exponential kernel,
the linear combination `∑ₖ Pₖ ∫ e^{-(k+1)p} dμ` of values of its Laplace transform lies between
`μ [0, v]` and `μ [0, v + δ] + ε ∫ e^{-p} dμ`. -/
theorem exists_polynomial_massFunction_le (v : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ P : ℝ[X], ∀ μ : Measure ℝ≥0, Integrable (fun p : ℝ≥0 ↦ Real.exp (-(p : ℝ))) μ →
      massFunction μ v ≤
          ∑ k ∈ range (P.natDegree + 1), P.coeff k * laplaceTransform μ (k + 1) ∧
        ∑ k ∈ range (P.natDegree + 1), P.coeff k * laplaceTransform μ (k + 1) ≤
          massFunction μ (v + δ) + ε * laplaceTransform μ 1 := by
  obtain ⟨P, hP⟩ := exists_polynomial_exp_neg v hδ hε
  refine ⟨P, fun μ hμ ↦ ?_⟩
  obtain ⟨hi, hint⟩ := hasIntegral_exp_neg_mul_eval hμ P
  have : IsLocallyFiniteMeasure μ := Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    (by fun_prop) (fun p : ℝ≥0 ↦ Real.exp_pos (-(p : ℝ))) hμ
  have hmeas (x : ℝ) : MeasurableSet {p : ℝ≥0 | (p : ℝ) ≤ x} :=
    measurableSet_le (by fun_prop) measurable_const
  have hmass (x : ℝ) : Integrable (fun p : ℝ≥0 ↦ (Iic x).indicator (1 : ℝ → ℝ) p) μ ∧
      ∫ p : ℝ≥0, (Iic x).indicator (1 : ℝ → ℝ) p ∂μ = massFunction μ x := by
    have he : (fun p : ℝ≥0 ↦ (Iic x).indicator (1 : ℝ → ℝ) p) =
        {p : ℝ≥0 | (p : ℝ) ≤ x}.indicator 1 := by
      ext p
      simp [indicator_apply]
    rw [he, integral_indicator_one (hmeas x), massFunction_def]
    refine ⟨(integrable_indicator_iff (hmeas x)).2 (integrableOn_const ?_), rfl⟩
    have h := μ.map_coe_nnreal_Iic_ne_top x
    rwa [Measure.map_apply measurable_coe_nnreal_real measurableSet_Iic] at h
  rw [← hint, ← (hmass v).2, ← (hmass (v + δ)).2, laplaceTransform_apply, ← integral_const_mul]
  simp_rw [one_mul]
  rw [← integral_add (hmass _).1 (hμ.const_mul ε)]
  exact ⟨integral_mono (hmass v).1 hi fun p ↦ (hP p p.coe_nonneg).1,
    integral_mono hi ((hmass _).1.add (hμ.const_mul ε)) fun p ↦ (hP p p.coe_nonneg).2⟩

/-- **The continuity theorem for Laplace transforms.** Let `μ i` and `ν` be measures on `ℝ≥0` with
integrable exponential kernel `e^{-p}`. If the Laplace transforms of the `μ i` converge to that of
`ν` at `1, 2, 3, …`, then the mass functions converge at every point of continuity of the mass
function of `ν`. -/
theorem tendsto_massFunction_of_tendsto_laplaceTransform_nat {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℝ≥0} {ν : Measure ℝ≥0}
    (hμ : ∀ᶠ i in l, Integrable (fun p : ℝ≥0 ↦ Real.exp (-(p : ℝ))) (μ i))
    (hν : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(p : ℝ))) ν)
    (h : ∀ k : ℕ, Tendsto (fun i ↦ laplaceTransform (μ i) (k + 1)) l
      (𝓝 (laplaceTransform ν (k + 1)))) {v : ℝ} (hv : ContinuousAt (massFunction ν) v) :
    Tendsto (fun i ↦ massFunction (μ i) v) l (𝓝 (massFunction ν v)) := by
  set F := laplaceTransform ν 1
  have hF : 0 ≤ F := laplaceTransform_nonneg ν 1
  have hone : Tendsto (fun i ↦ laplaceTransform (μ i) 1) l (𝓝 F) := by simpa using h 0
  have hcomb (P : ℝ[X]) :=
    tendsto_finsetSum (range (P.natDegree + 1)) fun k _ ↦ (h k).const_mul (P.coeff k)
  -- a small step `δ` and a small `ε` change the bounds by less than a given amount
  have hsmall {d : ℝ} (hd : 0 < d) : ∃ ε > 0, ε * F < d :=
    ⟨d / (F + 1), by positivity, by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨δ, hδ, hδa⟩ : ∃ δ > 0, a < massFunction ν (v - δ) := by
      have ht : Tendsto (fun δ ↦ v - δ) (𝓝[>] 0) (𝓝 v) :=
        ((continuous_const.sub continuous_id).tendsto' 0 v (by simp)).mono_left nhdsWithin_le_nhds
      exact (eventually_mem_nhdsWithin.and ((hv.tendsto.comp ht).eventually_const_lt ha)).exists
    obtain ⟨ε, hε, hεd⟩ := hsmall (sub_pos.2 hδa)
    obtain ⟨P, hP⟩ := exists_polynomial_massFunction_le (v - δ) hδ hε
    have hlim := (hcomb P).sub (hone.const_mul ε)
    filter_upwards [hμ, hlim.eventually_const_lt (u := a) (by linarith [(hP ν hν).1])] with i hi ha
    have := (hP (μ i) hi).2
    rw [sub_add_cancel] at this
    linarith
  · obtain ⟨δ, hδ, hδa⟩ : ∃ δ > 0, massFunction ν (v + δ) < a := by
      have ht : Tendsto (fun δ ↦ v + δ) (𝓝[>] 0) (𝓝 v) :=
        ((continuous_const.add continuous_id).tendsto' 0 v (by simp)).mono_left nhdsWithin_le_nhds
      exact (eventually_mem_nhdsWithin.and ((hv.tendsto.comp ht).eventually_lt_const ha)).exists
    obtain ⟨ε, hε, hεd⟩ := hsmall (sub_pos.2 hδa)
    obtain ⟨P, hP⟩ := exists_polynomial_massFunction_le v hδ hε
    filter_upwards [hμ, (hcomb P).eventually_lt_const (u := a) (by linarith [(hP ν hν).2])]
      with i hi ha using (hP (μ i) hi).1.trans_lt ha

end TauCeti
