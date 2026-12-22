/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Convergence of integrals under uniform approximation and setwise convergence of measures

A family of finite measures `μ i` converges *setwise* to a finite measure `ν` along a filter when
`μ i s → ν s` for every measurable set `s`. Then the integrals of every bounded measurable real
function converge (`MeasureTheory.tendsto_integral_of_forall_tendsto_measureReal`).

The bounded measurable function is a uniform limit of simple functions
(`MeasureTheory.SimpleFunc.tendstoUniformly_approxOn`), the integral of a simple function is a
finite combination of masses of measurable sets, and the total masses `μ i univ` are eventually
bounded, so the uniform error of the approximation is uniformly small in `i`.

More generally, if the total masses `μ i univ` converge to `ν univ` and a real function `g` is,
for every `δ > 0`, uniformly within `δ` of a measurable function whose integrals converge, then
the integrals of `g` converge
(`MeasureTheory.tendsto_integral_of_forall_exists_dist_le`). The measures `μ i` need not be
finite: they are eventually finite because their total masses converge.

This is the statement used for the topology of local convergence on measures on configurations,
where the masses of cylinder events, and hence the integrals of bounded measurable functions of
finitely many coordinates, are continuous.
-/

public section

open Filter Set Topology

namespace MeasureTheory

variable {ι Y : Type*} [MeasurableSpace Y]

/-- **Integrals under uniform approximation.** Let the total masses of measures `μ i` converge to
that of a finite measure `ν` along a filter, and let `g` be a real function such that, for every
`δ > 0`, some measurable function `a` uniformly within `δ` of `g` has integrals `∫ a dμ i`
converging to `∫ a dν`. Then `∫ g dμ i` converges to `∫ g dν`. -/
theorem tendsto_integral_of_forall_exists_dist_le {l : Filter ι} {μ : ι → Measure Y}
    {ν : Measure Y} [IsFiniteMeasure ν] (hmass : Tendsto (fun i ↦ μ i univ) l (𝓝 (ν univ)))
    {g : Y → ℝ} (happrox : ∀ δ > 0, ∃ a : Y → ℝ, Measurable a ∧ (∀ y, dist (g y) (a y) ≤ δ) ∧
      Tendsto (fun i ↦ ∫ y, a y ∂μ i) l (𝓝 (∫ y, a y ∂ν))) :
    Tendsto (fun i ↦ ∫ y, g y ∂μ i) l (𝓝 (∫ y, g y ∂ν)) := by
  -- `g` is measurable, as a uniform limit of measurable functions.
  have hg : Measurable g := by
    choose a ha hga using fun n : ℕ ↦ happrox (1 / (n + 1)) Nat.one_div_pos_of_nat
    refine measurable_of_tendsto_metrizable ha (tendsto_pi_nhds.2 fun y ↦ ?_)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [dist_comm]
    exact (hga n).1 y
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set M := ν.real univ + 1
  have hM : 0 < M := by positivity
  set δ := ε / (3 * M)
  obtain ⟨a, ha, hga, hlim⟩ := happrox δ (by positivity)
  -- Integrating the uniform error `δ` against a finite measure `m` costs at most `δ m(Y)`; if
  -- `g` is not integrable, neither is `a`, and both integrals are `0`.
  have herr (m : Measure Y) [IsFiniteMeasure m] :
      dist (∫ y, g y ∂m) (∫ y, a y ∂m) ≤ δ * m.real univ := by
    have hd : Integrable (fun y ↦ g y - a y) m :=
      .of_bound (hg.sub ha).aestronglyMeasurable δ (ae_of_all _ hga)
    by_cases hgi : Integrable g m
    · have hai : Integrable a m := (hgi.sub hd).congr (ae_of_all _ fun y ↦ by simp)
      rw [dist_eq_norm, ← integral_sub hgi hai]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ hga)
    · have hai : ¬Integrable a m := fun hai ↦
        hgi ((hai.add hd).congr (ae_of_all _ fun y ↦ by simp))
      rw [integral_undef hgi, integral_undef hai, dist_self]
      positivity
  have hmass' : ∀ᶠ i in l, μ i univ < ENNReal.ofReal M :=
    hmass.eventually (gt_mem_nhds (by
      rw [← ofReal_measureReal (measure_ne_top ν univ)]
      exact ENNReal.ofReal_lt_ofReal_iff hM |>.2 (lt_add_one _)))
  filter_upwards [hmass', Metric.tendsto_nhds.1 hlim (ε / 3) (by positivity)] with i hi hia
  have : IsFiniteMeasure (μ i) := ⟨hi.trans ENNReal.ofReal_lt_top⟩
  have hiM : (μ i).real univ ≤ M := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hM.le hi.le
  have hδ : δ * M = ε / 3 := by
    simp only [δ]
    field_simp
  calc dist (∫ y, g y ∂μ i) (∫ y, g y ∂ν)
      ≤ dist (∫ y, g y ∂μ i) (∫ y, a y ∂μ i) + dist (∫ y, a y ∂μ i) (∫ y, a y ∂ν) +
        dist (∫ y, a y ∂ν) (∫ y, g y ∂ν) := dist_triangle4 _ _ _ _
    _ < δ * M + ε / 3 + δ * M := by
      rw [dist_comm (∫ y, a y ∂ν)]
      exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt
        ((herr (μ i)).trans (mul_le_mul_of_nonneg_left hiM (by positivity))) hia)
        ((herr ν).trans (mul_le_mul_of_nonneg_left (by simp [M]) (by positivity)))
    _ = ε := by rw [hδ]; ring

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
  refine tendsto_integral_of_forall_exists_dist_le ?_ fun δ hδ ↦ ?_
  · have h' := ENNReal.tendsto_ofReal (h univ MeasurableSet.univ)
    rw [ofReal_measureReal (measure_ne_top ν univ)] at h'
    exact h'.congr fun i ↦ ofReal_measureReal (measure_ne_top _ _)
  · obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hunif δ hδ).exists
    exact ⟨a n, (a n).measurable, fun y ↦ (hn y).le, hconv n⟩

end MeasureTheory
