/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Renormalisation.Inequality
import TauCeti.Analysis.SpecificLimits.ENNReal

/-!
# Decay of the renormalisation probability of the Poisson Boolean model

Consider the Poisson Boolean model of intensity `γ` and radius law `ν` on a real normed space of
finite dimension `d` with an additive Haar measure `m`. Write `π_γ(α)` for its renormalisation
probability `m.renormProb γ ν α` at the scale `α`, and `ε(α)` for the tail moment
`ν.radiusTail d α`. This file proves criteria for `π_γ(α) → 0` as `α → ∞`, and that the model does
not percolate when both `π_γ` and `ε` tend to `0`.

By the renormalisation inequality, `f = 3381 ^ d π_γ` satisfies `f(10 α) ≤ f(α) ^ 2 + g(α)`, where
`g` is a multiple of `ε`. So if `f ≤ 1 / 2` on one decade `[M, 10 M]` of scales and `g(M) ≤ 1 / 4`,
then `f → 0`, because `g` decreases, and tends to `0` once it is finite. When `ε → 0`, the condition
on `g` holds for all large `M`, uniformly over bounded intensities. By superposition
`π_{γ + η}(α) ≤ π_γ(α) + η m(B(0, 10 α)) ν((0, ∞))`. So if `ν` is finite on `(0, ∞)`, then on a
bounded set of scales a small increase of `γ` raises `π_γ` by little. Hence, when `ε → 0` and `ν` is
finite on `(0, ∞)`, decay at the intensity `γ` implies decay at some larger intensity.

## Main results

* `MeasureTheory.Measure.tendsto_renormProb_of_forall_mem_Icc`: decay from a bound on one given
  decade of scales; `MeasureTheory.Measure.eventually_tendsto_renormProb_of_forall_mem_Icc`: the
  same for every decade far enough out, when the tail moment tends to `0`.
* `MeasureTheory.Measure.exists_gt_tendsto_renormProb`: when the tail moment tends to `0` and `ν` is
  finite on `(0, ∞)`, decay of the renormalisation probability persists at some larger intensity.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_percolates_eq_zero_of_tendsto_renormProb`: no
  percolation when the renormalisation probability and the tail moment tend to `0`.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: Lemmas 3.7 and 3.8.
* J.-B. Gouéré and M. Théret, *Positivity of the time constant in a continuous model of first
  passage percolation*, Electron. J. Probab. 22 (2017): Theorem 11 and Lemma 13.
-/

public section

open Filter MeasureTheory Measure Metric Module Set TauCeti.Probability

open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
  {ν : Measure ℝ}

/-- **Decay from one decade of scales.** Let the renormalisation probability be at most
`1 / (2 * 3381 ^ d)` on the decade `[M, 10 * M]`, and let the contribution of the balls of radius at
least `M` to the renormalisation inequality be at most `1 / (4 * 3381 ^ d)`. Then the
renormalisation probability tends to `0` at large scales. -/
theorem tendsto_renormProb_of_forall_mem_Icc [SigmaFinite ν] {M : ℝ} (hM : 0 < M)
    (hπ : ∀ α ∈ Icc M (10 * M), m.renormProb γ ν α ≤ (2 * 3381 ^ finrank ℝ E)⁻¹)
    (hεM : γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) M ≤ (4 * 3381 ^ finrank ℝ E)⁻¹) :
    Tendsto (m.renormProb γ ν) atTop (𝓝 0) := by
  -- The bound at the scale `M` makes the tail moment finite there, unless the intensity is `0`.
  have hε : Tendsto (fun α ↦ γ * ν.radiusTail (finrank ℝ E) α) atTop (𝓝 0) := by
    rcases eq_or_ne γ 0 with rfl | hγ
    · simp
    have hfin : ν.radiusTail (finrank ℝ E) M ≠ ∞ := fun htop ↦ by
      rw [htop, ENNReal.mul_top (mul_ne_zero (ENNReal.coe_ne_zero.2 hγ)
        (measure_ball_pos m 0 (by norm_num)).ne'), top_le_iff, ENNReal.inv_eq_top] at hεM
      simp at hεM
    simpa using ENNReal.Tendsto.const_mul (tendsto_radiusTail_atTop_of_ne_top hfin)
      (.inr ENNReal.coe_ne_top)
  set C : ℝ≥0∞ := 3381 ^ finrank ℝ E
  have hC0 : C ≠ 0 := by simp [C]
  have hC : C ≠ ∞ := by finiteness
  have hinv {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ∞) : C * (a * C)⁻¹ = a⁻¹ := by
    rw [ENNReal.mul_inv (.inl ha0) (.inl ha), mul_left_comm, ENNReal.mul_inv_cancel hC0 hC, mul_one]
  -- The rescaled probability `C * π` satisfies the quadratic recursion with constant `1`.
  have hrec : Tendsto (fun α ↦ C * m.renormProb γ ν α) atTop (𝓝 0) := by
    refine ENNReal.tendsto_zero_of_mul_le_sq_add (b := 10) (a := M) (by norm_num) hM
      (g := fun α ↦ C * (γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) α))
      (fun α hα ↦ ?_) (fun α _ ↦ ?_) (fun α hα ↦ ?_) ?_
    · rw [← hinv two_ne_zero ENNReal.ofNat_ne_top]
      gcongr
      exact hπ α hα
    · calc C * m.renormProb γ ν (10 * α)
          ≤ C * (C * m.renormProb γ ν α ^ 2 +
              γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) α) := by
            gcongr
            exact renormProb_ten_mul_le m γ ν α
        _ = _ := by ring
    · rw [← hinv four_ne_zero ENNReal.ofNat_ne_top]
      gcongr
      refine le_trans ?_ hεM
      gcongr
      exact ν.radiusTail_antitone _ hα
    · simpa [mul_assoc, mul_left_comm] using ENNReal.Tendsto.const_mul (a := C * m (ball 0 100)) hε
        (.inr (ENNReal.mul_ne_top hC measure_ball_lt_top.ne))
  have := ENNReal.Tendsto.const_mul (a := C⁻¹) hrec (.inr (by simpa using hC0))
  simpa [← mul_assoc, ENNReal.inv_mul_cancel hC0 hC] using this

/-- **A criterion on one decade of scales.** Let the tail moment of order `d` of the radius law tend
to `0`, and let `Γ` be a bound for the intensities. For all large `M`, if the renormalisation
probability at an intensity `γ ≤ Γ` is at most `1 / (2 * 3381 ^ d)` on the decade `[M, 10 * M]`,
then it tends to `0` at large scales. -/
theorem eventually_tendsto_renormProb_of_forall_mem_Icc [SigmaFinite ν]
    (hε : Tendsto (ν.radiusTail (finrank ℝ E)) atTop (𝓝 0)) (Γ : ℝ≥0) :
    ∀ᶠ M : ℝ in atTop, ∀ γ ≤ Γ,
      (∀ α ∈ Icc M (10 * M), m.renormProb γ ν α ≤ (2 * 3381 ^ finrank ℝ E)⁻¹) →
        Tendsto (m.renormProb γ ν) atTop (𝓝 0) := by
  have hg : Tendsto (fun α ↦ Γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) α) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hε
      (.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ball_lt_top (μ := m)).ne))
  have hδ : (0 : ℝ≥0∞) < (4 * 3381 ^ finrank ℝ E)⁻¹ := ENNReal.inv_pos.2 (by finiteness)
  filter_upwards [hg.eventually_le_const hδ, eventually_gt_atTop 0] with M hM hM0 γ hγ hπ
  exact tendsto_renormProb_of_forall_mem_Icc hM0 hπ (le_trans (by gcongr) hM)

/-- **Decay of the renormalisation probability is an open condition.** Let `ν` be a measure
whose tail moment of order `d` tends to `0` and which is finite on `(0, ∞)`. If the renormalisation
probability tends to `0` at large scales at the intensity `γ`, then it does so at some larger
intensity. -/
theorem exists_gt_tendsto_renormProb [SigmaFinite ν] [IsFiniteMeasure (ν.restrict (Ioi 0))]
    (hε : Tendsto (ν.radiusTail (finrank ℝ E)) atTop (𝓝 0))
    (hπ : Tendsto (m.renormProb γ ν) atTop (𝓝 0)) :
    ∃ γ' > γ, Tendsto (m.renormProb γ' ν) atTop (𝓝 0) := by
  set δ : ℝ≥0∞ := (2 * 3381 ^ finrank ℝ E)⁻¹
  have hδ : 0 < δ / 2 := ENNReal.half_pos (ENNReal.inv_ne_zero.2 (by finiteness))
  -- On a decade `[M, 10 M]` far out, the probability at `γ` is at most half the threshold.
  obtain ⟨M, hcrit, hM⟩ := ((eventually_tendsto_renormProb_of_forall_mem_Icc (m := m) hε
    (γ + 1)).and (eventually_forall_ge_atTop.2 (hπ.eventually_le_const hδ))).exists
  have hν : ν (Ioi 0) ≠ ∞ := isFiniteMeasure_restrict.1 inferInstance
  -- A small increase `η` of the intensity adds at most the other half.
  obtain ⟨η, hη0, hη⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.mul_ne_top (measure_ball_lt_top (μ := m) (x := 0) (r := 100 * M)).ne hν) hδ.ne'
  refine ⟨γ + min η 1, lt_add_of_pos_right γ (lt_min hη0 one_pos),
    hcrit _ (by gcongr; exact min_le_right _ _) fun α hα ↦ ?_⟩
  calc m.renormProb (γ + min η 1) ν α
      ≤ m.renormProb γ ν α + (min η 1 : ℝ≥0) * m (ball 0 (10 * α)) * ν (Ioi 0) :=
        renormProb_add_le m γ _ ν α
    _ ≤ δ / 2 + δ / 2 := by
        gcongr
        · exact hM α hα.1
        · refine le_trans ?_ hη.le
          rw [mul_assoc]
          gcongr ?_ * (m ?_ * _)
          · exact_mod_cast min_le_left _ _
          · exact ball_subset_ball (by linarith [hα.2])
    _ = δ := ENNReal.add_halves δ

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- **No percolation when renormalisation events become unlikely.** If the renormalisation
probability and the tail moment of the radius law times the intensity both tend to `0` at large
scales, then the cluster of the origin in a Poisson Boolean model is almost surely bounded. -/
theorem IsPoissonRandomMeasure.measure_percolates_eq_zero_of_tendsto_renormProb {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0} {ν : Measure ℝ} [SigmaFinite ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hπ : Tendsto (m.renormProb γ ν) atTop (𝓝 0))
    (hε : Tendsto (fun α ↦ γ * ν.radiusTail (finrank ℝ E) α) atTop (𝓝 0)) :
    P {ω | (N ω).Percolates} = 0 := by
  have hlim : Tendsto (fun α ↦ m.renormProb γ ν α +
      γ * m (ball 0 10) * ν.radiusTail (finrank ℝ E) α) atTop (𝓝 0) := by
    simpa [mul_assoc, mul_left_comm] using
      hπ.add (ENNReal.Tendsto.const_mul (a := m (ball 0 10)) hε (.inr measure_ball_lt_top.ne))
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun α hα ↦ ?_))
  refine (measure_mono fun ω hω ↦ ?_).trans (h.measure_le_clusterDiam_le hα)
  rw [mem_ofPred_eq, percolates_iff_clusterDiam_eq_top.1 hω]
  exact le_top

end TauCeti.Probability
