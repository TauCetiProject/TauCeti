/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.Distributions.MarchenkoPastur.Silverstein.Basic
import TauCeti.Analysis.Complex.OneAddOfRealMul.Basic
import TauCeti.MeasureTheory.Integral.OneAddOfRealMul.WeakConvergence
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Stability of Silverstein's equation, and existence without moments

For a probability measure `ν` on `[0, ∞)`, `y ≥ 0` and `z` in the upper half-plane, Silverstein's
equation

`z = -s⁻¹ + y ∫ t / (1 + t s) dν(t)`

has exactly one solution `s` in the upper half-plane, with no moment assumption on `ν`, and the
solution depends continuously on `ν`, for weak convergence, and on `y`.

The equation is used in the form `y ∫ (1 + t s)⁻¹ dν(t) = y - 1 - z s`. For `Im s ≥ 0` the two forms
are equivalent (`TauCeti.Probability.isSilversteinSolution_iff_mul_integral_inv_one_add`), and a
point `s` of the closed half-plane which satisfies the second one is automatically in the open
half-plane. For `t ≥ 0` the kernel `(1 + t s)⁻¹` is bounded by `|z| / Im z` on the closed region
`0 ≤ Im (z s)`, which contains all solutions, and there its integral is jointly continuous in `s`
and `ν`. So cluster points of approximate solutions are solutions, and uniqueness gives convergence.
This compactness argument proves

* stability: approximate solutions for `νₙ → ν` and `yₙ → y` converge to the solution for `ν`, `y`;
* existence of a solution for every `ν` on `[0, ∞)`, by approximation with the truncations of `ν` at
  the levels `k`, which have finite second moment.

## Main results

* `TauCeti.Probability.IsSilversteinSolution.tendsto_of_tendsto_zero`: stability of the solution
  under weak convergence of `ν`, convergence of `y` and vanishing errors.
* `TauCeti.Probability.IsSilversteinSolution.tendsto`: the solutions depend continuously on `ν` and
  `y`.
* `TauCeti.Probability.existsUnique_isSilversteinSolution_of_ae_nonneg`: existence and uniqueness
  of the solution for every probability measure on `[0, ∞)`.

## References

* J. W. Silverstein, Z. D. Bai, *On the empirical distribution of eigenvalues of a class of large
  dimensional random matrices*, J. Multivariate Anal. 54 (1995), 175–192.
* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), 611–677, §3.1.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {ν : Measure ℝ} {y : ℝ≥0} {z s : ℂ}

/-! ### Stability -/

section Stability

variable {ι : Type*} {l : Filter ι} {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
  {ys : ι → ℝ≥0} {ss : ι → ℂ}

/-- Cluster points of approximate solutions of Silverstein's equation are solutions. -/
private lemma isSilversteinSolution_of_mapClusterPt (hz : 0 < z.im) (hν : Tendsto νs l (𝓝 ν))
    (hy : Tendsto ys l (𝓝 y)) (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t)
    (hss : ∀ᶠ i in l, 0 ≤ (ss i).im) (hzss : ∀ᶠ i in l, 0 ≤ (z * ss i).im)
    (herr : Tendsto (fun i ↦ (ys i : ℂ) * ∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ) -
      (ys i - 1 - z * ss i)) l (𝓝 0)) (hs : MapClusterPt s l ss) :
    IsSilversteinSolution (ν : Measure ℝ) y z s := by
  obtain ⟨U, hU, hsU⟩ := mapClusterPt_iff_ultrafilter.1 hs
  have hs₀ : 0 ≤ s.im :=
    ge_of_tendsto ((continuous_im.tendsto s).comp hsU) (hU hss)
  refine (isSilversteinSolution_iff_mul_integral_inv_one_add hz hs₀).2 (sub_eq_zero.1 ?_)
  have hyU : Tendsto (fun i ↦ ((ys i : ℝ) : ℂ)) U (𝓝 ((y : ℝ) : ℂ)) :=
    ((continuous_ofReal.comp NNReal.continuous_coe).tendsto y).comp (hy.mono_left hU)
  refine tendsto_nhds_unique (((hyU.mul (tendsto_integral_inv_one_add_ofReal_mul
    (hν.mono_left hU) hsU hz (hU hzss) (hU hνs₀))).sub
      ((hyU.sub_const 1).sub (hsU.const_mul z)))) (herr.mono_left hU)

/-- Approximate solutions of Silverstein's equation are eventually bounded. -/
private lemma exists_eventually_mem_closedBall (hz : 0 < z.im) (hy : Tendsto ys l (𝓝 y))
    (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t) (hzss : ∀ᶠ i in l, 0 ≤ (z * ss i).im)
    (herr : Tendsto (fun i ↦ (ys i : ℂ) * ∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ) -
      (ys i - 1 - z * ss i)) l (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ i in l, ss i ∈ Metric.closedBall (0 : ℂ) C := by
  have hz0 : 0 < ‖z‖ := hz.trans_le (im_le_norm z)
  refine ⟨(1 + (y + 1) * (‖z‖ / z.im) + (y + 1) + 1) / ‖z‖, ?_⟩
  have hy' : ∀ᶠ i in l, (ys i : ℝ) < y + 1 :=
    ((NNReal.continuous_coe.tendsto y).comp hy).eventually_lt_const (lt_add_one _)
  have herr' := (tendsto_zero_iff_norm_tendsto_zero.1 herr).eventually_lt_const one_pos
  filter_upwards [hy', herr', hνs₀, hzss] with i h₁ h₂ h₃ h₄
  have hI : ‖∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ)‖ ≤ ‖z‖ / z.im := by
    simpa using norm_integral_le_of_norm_le_const
      (h₃.mono fun t ht ↦ norm_inv_one_add_ofReal_mul_le hz h₄ ht)
  set I := ∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ)
  rw [mem_closedBall_zero_iff, le_div_iff₀ hz0, mul_comm, ← norm_mul]
  have he : z * ss i = ((ys i : ℂ) * I - (ys i - 1 - z * ss i)) - ys i * I + ys i - 1 := by ring
  have hyn : ‖((ys i : ℝ) : ℂ)‖ = ys i := by simp
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₂.le ?_)) ?_)) (by simp))
  · rw [norm_mul, hyn]
    exact mul_le_mul h₁.le hI (norm_nonneg _) (by positivity)
  · rw [hyn]
    exact h₁.le

/-- **Stability of Silverstein's equation.** Let `Im z > 0`, let `νᵢ → ν` weakly, all of them
probability measures on `[0, ∞)`, and let `yᵢ → y`. If points `sᵢ` with `0 ≤ Im sᵢ` and
`0 ≤ Im (z sᵢ)` satisfy the equations `yᵢ ∫ (1 + t sᵢ)⁻¹ dνᵢ = yᵢ - 1 - z sᵢ` up to an error tending
to zero, then `sᵢ` tends to the solution `s` of Silverstein's equation for `ν` and `y`. -/
theorem IsSilversteinSolution.tendsto_of_tendsto_zero
    (hs : IsSilversteinSolution (ν : Measure ℝ) y z s) (hz : 0 < z.im) (hν : Tendsto νs l (𝓝 ν))
    (hy : Tendsto ys l (𝓝 y)) (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t)
    (hss : ∀ᶠ i in l, 0 ≤ (ss i).im) (hzss : ∀ᶠ i in l, 0 ≤ (z * ss i).im)
    (herr : Tendsto (fun i ↦ (ys i : ℂ) * ∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ) -
      (ys i - 1 - z * ss i)) l (𝓝 0)) :
    Tendsto ss l (𝓝 s) := by
  obtain ⟨C, hC⟩ := exists_eventually_mem_closedBall hz hy hνs₀ hzss herr
  exact (isCompact_closedBall (0 : ℂ) C).tendsto_nhds_of_unique_mapClusterPt hC fun w _ hw ↦
    (isSilversteinSolution_of_mapClusterPt hz hν hy hνs₀ hss hzss herr hw).unique hs hz

/-- The solutions of Silverstein's equation depend continuously on `ν` and `y`: if `νᵢ → ν` weakly,
all of them probability measures on `[0, ∞)`, and `yᵢ → y`, then the solutions at a fixed `z` in the
upper half-plane converge. -/
theorem IsSilversteinSolution.tendsto (hs : IsSilversteinSolution (ν : Measure ℝ) y z s)
    (hz : 0 < z.im) (hν : Tendsto νs l (𝓝 ν)) (hy : Tendsto ys l (𝓝 y))
    (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t)
    (hss : ∀ᶠ i in l, IsSilversteinSolution (νs i : Measure ℝ) (ys i) z (ss i)) :
    Tendsto ss l (𝓝 s) := by
  refine hs.tendsto_of_tendsto_zero hz hν hy hνs₀ (hss.mono fun i hi ↦ hi.im_pos.le) ?_
    (tendsto_const_nhds.congr' (hss.mono fun i hi ↦ ?_))
  · filter_upwards [hss, hνs₀] with i hi hνi using hi.im_mul_nonneg hνi
  · exact (sub_eq_zero.2
      ((isSilversteinSolution_iff_mul_integral_inv_one_add hz hi.im_pos.le).1 hi)).symm

end Stability

/-! ### Existence -/

/-- **Solvability of Silverstein's equation on `[0, ∞)`.** For every probability measure `ν` on
`[0, ∞)`, every `y ≥ 0` and every `z` in the upper half-plane, Silverstein's equation has exactly
one solution. No moment of `ν` need be finite. -/
theorem existsUnique_isSilversteinSolution_of_ae_nonneg [IsProbabilityMeasure ν]
    (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hz : 0 < z.im) : ∃! s, IsSilversteinSolution ν y z s := by
  let ρ : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  -- The truncations of `ν` at the levels `k` have finite second moment.
  let νs (k : ℕ) : ProbabilityMeasure ℝ := ρ.map fun t ↦ min t k
  have hνs (k : ℕ) : ∀ᵐ t ∂(νs k : Measure ℝ), t ∈ Icc 0 (k : ℝ) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (by fun_prop) measurableSet_Icc).2
      (hν.mono fun t ht ↦ ⟨le_min ht k.cast_nonneg, min_le_right _ _⟩)
  have hint (k : ℕ) : Integrable (fun t : ℝ ↦ t ^ 2) (νs k : Measure ℝ) :=
    .of_bound (by fun_prop) ((k : ℝ) ^ 2) <| (hνs k).mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg t)]
      exact pow_le_pow_left₀ ht.1 ht.2 2
  choose ss hss _ using fun k ↦ existsUnique_isSilversteinSolution (y := y) (hint k) hz
  have hνs₀ (k : ℕ) : ∀ᵐ t ∂(νs k : Measure ℝ), 0 ≤ t := (hνs k).mono fun _ ht ↦ ht.1
  have h₀ := Eventually.of_forall (f := atTop) hνs₀
  have hzss := Eventually.of_forall (f := atTop) fun k ↦ (hss k).im_mul_nonneg (hνs₀ k)
  have herr := (tendsto_const_nhds (f := atTop)).congr fun k ↦ (sub_eq_zero.2
    ((isSilversteinSolution_iff_mul_integral_inv_one_add hz (hss k).im_pos.le).1 (hss k))).symm
  -- They are bounded, and every cluster point of them is a solution for `ν`.
  obtain ⟨C, hC⟩ := exists_eventually_mem_closedBall hz tendsto_const_nhds h₀ hzss herr
  obtain ⟨s, -, hs⟩ := (isCompact_closedBall (0 : ℂ) C).exists_mapClusterPt_of_frequently
    hC.frequently
  have hsν : IsSilversteinSolution ν y z s :=
    isSilversteinSolution_of_mapClusterPt (ν := ρ) hz
      (ρ.tendsto_map_min tendsto_natCast_atTop_atTop) tendsto_const_nhds h₀
      (.of_forall fun k ↦ (hss k).im_pos.le) hzss herr hs
  exact ⟨s, hsν, fun _ h ↦ h.unique hsν hz⟩

end TauCeti.Probability
