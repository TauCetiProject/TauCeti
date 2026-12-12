/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Integrals of bounded functions under setwise convergence of measures

A family of finite measures `μ i` converges *setwise* to a finite measure `ν` along a filter when
`μ i s → ν s` for every measurable set `s`. Then the integrals of every bounded measurable real
function converge (`MeasureTheory.tendsto_integral_of_forall_tendsto_measureReal`).

The function is a uniform limit of simple functions
(`MeasureTheory.SimpleFunc.tendstoUniformly_approxOn`), the integral of a simple function is a
finite combination of masses of measurable sets, and the total masses `μ i univ` are eventually
bounded, so the uniform error of the approximation is uniformly small in `i`.

This is the statement used for the topology of local convergence on measures on configurations,
where the masses of cylinder events, and hence the integrals of bounded measurable functions of
finitely many coordinates, are continuous.
-/

public section

open Filter Set Topology

namespace MeasureTheory

variable {ι Y : Type*} [MeasurableSpace Y]

/-- **Integrals under setwise convergence.** If finite measures `μ i` converge to a finite
measure `ν` on every measurable set, then the integrals of a bounded measurable real function
against `μ i` converge to its integral against `ν`. -/
theorem tendsto_integral_of_forall_tendsto_measureReal {l : Filter ι} {μ : ι → Measure Y}
    {ν : Measure Y} [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (h : ∀ s, MeasurableSet s → Tendsto (fun i ↦ (μ i).real s) l (𝓝 (ν.real s)))
    {g : Y → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    Tendsto (fun i ↦ ∫ y, g y ∂μ i) l (𝓝 (∫ y, g y ∂ν)) := by
  -- The simple approximants `a n` of `g` with values in `[-C', C']` converge uniformly.
  set C' := max C 0
  have h0 : (0 : ℝ) ∈ Icc (-C') C' := ⟨by simp [C'], le_max_right C 0⟩
  have hgC : ∀ y, g y ∈ closure (Icc (-C') C') := fun y ↦ subset_closure
    (abs_le.1 ((hC y).trans (le_max_left C 0)))
  set a := SimpleFunc.approxOn g hg (Icc (-C') C') 0 h0
  have hunif : TendstoUniformly (fun n ↦ ⇑(a n)) g atTop :=
    SimpleFunc.tendstoUniformly_approxOn hg h0 isCompact_Icc.totallyBounded hgC
  -- The integral of each approximant is a finite combination of masses, so it converges.
  have hconv (n : ℕ) : Tendsto (fun i ↦ ∫ y, a n y ∂μ i) l (𝓝 (∫ y, a n y ∂ν)) := by
    simp_rw [← SimpleFunc.integral_eq_integral _ (SimpleFunc.integrable_of_isFiniteMeasure _),
      SimpleFunc.integral_eq]
    exact tendsto_finsetSum _ fun x _ ↦ (h _ ((a n).measurableSet_fiber x)).smul_const x
  -- Integrating a uniform error `δ` costs at most `δ` times the total mass.
  have herr (m : Measure Y) [IsFiniteMeasure m] (n : ℕ) {δ : ℝ}
      (hδ : ∀ y, dist (g y) (a n y) < δ) :
      dist (∫ y, g y ∂m) (∫ y, a n y ∂m) ≤ δ * m.real univ := by
    rw [dist_eq_norm, ← integral_sub
      (.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun y ↦ by simpa using hC y))
      (SimpleFunc.integrable_of_isFiniteMeasure _)]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ (hδ y).le)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set M := ν.real univ + 1
  have hM : 0 < M := by positivity
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hunif (ε / (3 * M)) (by positivity)).exists
  have hνM : ν.real univ < M := lt_add_one _
  filter_upwards [(h univ MeasurableSet.univ).eventually (gt_mem_nhds hνM),
    Metric.tendsto_nhds.1 (hconv n) (ε / 3) (by positivity)] with i hiM hi
  have hδM : ε / (3 * M) * M = ε / 3 := by field_simp
  calc dist (∫ y, g y ∂μ i) (∫ y, g y ∂ν)
      ≤ dist (∫ y, g y ∂μ i) (∫ y, a n y ∂μ i) + dist (∫ y, a n y ∂μ i) (∫ y, a n y ∂ν) +
          dist (∫ y, a n y ∂ν) (∫ y, g y ∂ν) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm (∫ y, a n y ∂ν)]
        have h₁ := (herr (μ i) n hn).trans
          (mul_le_mul_of_nonneg_left hiM.le (by positivity))
        have h₂ := (herr ν n hn).trans (mul_le_mul_of_nonneg_left hνM.le (by positivity))
        rw [hδM] at h₁ h₂
        linarith
    _ = ε := by ring

end MeasureTheory
