/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.KacCounting
import TauCeti.MeasureTheory.Integral.Average.Tendsto
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.RandomField.Excursion.KacRice.UpperBound

/-!
# The Kac–Rice metatheorem

Let `F` be a random field on a finite-dimensional real inner product space `E`, with values in
`E` and almost surely `C¹` paths. Let `g` be a random mark with almost surely continuous paths.
Fix a compact set `T`, a measurable set `B` of marks and a level `u`.
As for the Kac–Rice upper bound
(`TauCeti.lintegral_encard_levelSet_le_of_abs_det_fderiv`), suppose that the weighted law of `F t`
has a kernel `q t` for almost every `t ∈ T`,

`E[φ(F t) |det DF(t)| 1_B(g t)] = ∫ φ(v) q t v dv` for every measurable `φ ≥ 0`,

and that almost surely every solution of `F t = u` in `T` is an interior point of `T` with an
invertible derivative and with its mark off the frontier of `B`. If `v ↦ ∫_T q t v dt` is
continuous at `u`, and if the numbers of marked solutions of `F t = v`, for `v` near `u`, have a
common integrable majorant, then the expected number of solutions of `F t = u` in `T` with mark in
`B` is equal to `∫_T q t u dt`.

By the area formula, the integral `N^ε` of Kac's counting formula is the average over the ball
`B(u, ε)` of the number of marked solutions of `F t = v`
(`TauCeti.lintegral_bump_abs_det_fderiv_eq_setLAverage_encard`), so the majorant bounds it for
small `ε`. Almost surely `N^ε` is the number of marked solutions of `F t = u` for small `ε`, so
`E N^ε` tends to the expected number, by dominated convergence. On the other hand `E N^ε` is the
average of `v ↦ ∫_T q t v dt` over `B(u, ε)`, which tends to `∫_T q t u dt`.

The majorant cannot be omitted: the solutions of `F t = v` may leave the level `u` as `v → u`, on
events of small probability with many solutions. On an interval in dimension one, Rolle's theorem
supplies the majorant `1 + #{t | F' t = 0}`, if its expectation is finite.

## Main results

* `Measurable.lintegral_encard_levelSet_eq_of_abs_det_fderiv`: the Kac–Rice metatheorem for a random
  self-map of a finite-dimensional real inner product space, with the Jacobian determinant
  `det DF(t)`.
* `Measurable.lintegral_encard_levelSet`: the same for random maps of `ℝⁿ`, with the determinant
  of the matrix `TauCeti.derivMatrix` of partial derivatives.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  2007, Theorem 11.2.1, (11.2.3)–(11.2.4), p. 267. The source assumes conditions (a)–(g) on
  densities and moduli of continuity; here they are replaced by the kernel identity, continuity of
  `v ↦ ∫_T q t v dt` at `u` and the majorant.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology

open TauCeti

namespace Measurable

variable {Ω E Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Y]
  [MeasurableSpace Y]

/-- **The Kac–Rice metatheorem**, for a random self-map of a finite-dimensional real inner product
space. Let `F` and the mark `g` be jointly measurable with almost surely `C¹` and continuous paths,
respectively. Let `T` be compact and `B` a measurable set of marks. Suppose that
* almost surely every solution of `F t = u` in `T` is an interior point of `T` with
  `det DF(t) ≠ 0` and with its mark off the frontier of `B`;
* for almost every `t ∈ T` the weighted law of `F t` has the kernel `q t`, that is
  `E[φ(F t) |det DF(t)| 1_B(g t)] = ∫ φ(v) q t v dv` for all measurable `φ ≥ 0`;
* for some `δ > 0` and some `M ≥ 0` with `E M < ∞`, almost surely for almost every `v` in the ball
  `B(u, δ)` the number of solutions of `F t = v` in `T` with mark in `B` is at most `M`;
* `v ↦ ∫_T q t v dt` is continuous at `u`.

Then the expected number of solutions of `F t = u` in `T` with mark in `B` is `∫_T q t u dt`. -/
theorem lintegral_encard_levelSet_eq_of_abs_det_fderiv {P : Measure Ω} [SFinite P]
    {F : E → Ω → E} {g : E → Ω → Y} (hFm : Measurable (Function.uncurry F))
    (hgm : Measurable (Function.uncurry g)) (hF : ∀ᵐ ω ∂P, ContDiff ℝ 1 fun t ↦ F t ω)
    (hg : ∀ᵐ ω ∂P, Continuous fun t ↦ g t ω) {T : Set E} (hT : IsCompact T) {B : Set Y}
    (hB : MeasurableSet B) (u : E)
    (hreg : ∀ᵐ ω ∂P, ∀ t ∈ T, F t ω = u → t ∈ interior T ∧ g t ω ∉ frontier B ∧
      (fderiv ℝ (fun s ↦ F s ω) t).det ≠ 0)
    {q : E → E → ℝ≥0∞} (hq : Measurable (Function.uncurry q))
    (hlaw : ∀ᵐ t ∂volume.restrict T, ∀ φ : E → ℝ≥0∞, Measurable φ →
      ∫⁻ ω, φ (F t ω) * ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s ω) t).det| *
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g t ω) ∂P =
        ∫⁻ v, φ v * q t v)
    {δ : ℝ} (hδ : 0 < δ) {M : Ω → ℝ≥0∞} (hM : ∫⁻ ω, M ω ∂P ≠ ∞)
    (hdom : ∀ᵐ ω ∂P, ∀ᵐ v, v ∈ ball u δ →
      ({t ∈ T | F t ω = v ∧ g t ω ∈ B}.encard : ℝ≥0∞) ≤ M ω)
    (hq_cont : ContinuousAt (fun v ↦ ∫⁻ t in T, q t v) u) :
    ∫⁻ ω, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) ∂P = ∫⁻ t in T, q t u := by
  have hF' : ∀ᵐ ω ∂P, Differentiable ℝ fun t ↦ F t ω :=
    hF.mono fun _ h ↦ h.differentiable one_ne_zero
  -- The means of the integrals `N^ε` of Kac's counting formula are averages of the kernel.
  have hball : Tendsto (closedBall u) (𝓝[>] (0 : ℝ)) (shrinkingCompactNhds u) := by
    refine tendsto_iff_eventually.2 fun p hp ↦ ?_
    obtain ⟨U, hU, h⟩ := eventually_shrinkingCompactNhds.1 hp
    have hsub := (tendsto_closedBall_smallSets u).eventually (eventually_smallSets_subset.2 hU)
    filter_upwards [hsub.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hs hε
    exact h _ hs (isCompact_closedBall u ε) (closedBall_mem_nhds u hε)
  have hmean : Tendsto (fun ε ↦ ⨍⁻ v in ball u ε, ∫⁻ t in T, q t v) (𝓝[>] 0)
      (𝓝 (∫⁻ t in T, q t u)) := by
    refine ((hq_cont.tendsto_setLAverage_shrinkingCompactNhds volume).comp hball).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact setLAverage_congr (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero u ε (ne_of_gt hε))
  simp only [← lintegral_setLIntegral_bump_eq_setLAverage hFm hgm hF'
    hB hq hlaw u] at hmean
  -- They tend to the mean count by dominated convergence.
  refine tendsto_nhds_unique (tendsto_lintegral_filter_of_dominated_convergence' M
    (.of_forall fun ε ↦ hFm.aemeasurable_setLIntegral_bump hgm hF' T hB u ε)
    ?_ hM ?_) hmean
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    filter_upwards [hdom, hF'] with ω hω hdiff
    rw [lintegral_bump_abs_det_fderiv_eq_setLAverage_encard (fun t _ ↦ hdiff t)
      hT.measurableSet.nullMeasurableSet
      (hgm.of_uncurry_right hB).nullMeasurableSet]
    refine (laverage_mono_ae ?_).trans_eq
      (setLAverage_const (measure_ball_pos _ u hε.1).ne' measure_ball_lt_top.ne (M ω))
    exact (ae_restrict_iff' measurableSet_ball).2
      (hω.mono fun v hv hvε ↦ hv (ball_subset_ball hε.2.le hvε))
  · filter_upwards [hreg, hF, hg] with ω hω hFω hgω
    exact tendsto_nhds_of_eventually_eq
      (lintegral_bump_abs_det_fderiv_eq_encard_levelSet hT
        hFω.continuous.continuousOn hFω.contDiffOn hgω.continuousOn hω)

/-- **The Kac–Rice metatheorem** on `ℝⁿ`. Let `F : ℝⁿ → ℝⁿ` and the mark `g`
be jointly measurable with almost surely `C¹` and continuous paths, respectively.
Let `T` be compact and `B` a measurable set of marks. Suppose that
* almost surely every solution of `F t = u` in `T` is an interior point of `T` at which the matrix
  `TauCeti.derivMatrix` of partial derivatives is nonsingular and whose mark lies off the frontier
  of `B`;
* for almost every `t ∈ T` the weighted law of `F t` has the kernel `q t`, that is
  `E[φ(F t) |det DF(t)| 1_B(g t)] = ∫ φ(v) q t v dv` for all measurable `φ ≥ 0`;
* for some `δ > 0` and some `M ≥ 0` with `E M < ∞`, almost surely for almost every `v` in the ball
  `B(u, δ)` the number of solutions of `F t = v` in `T` with mark in `B` is at most `M`;
* `v ↦ ∫_T q t v dt` is continuous at `u`.

Then the expected number of solutions of `F t = u` in `T` with mark in `B` is `∫_T q t u dt`. -/
theorem lintegral_encard_levelSet {n : ℕ} {P : Measure Ω} [SFinite P]
    {F : EuclideanSpace ℝ (Fin n) → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Ω → Y} (hFm : Measurable (Function.uncurry F))
    (hgm : Measurable (Function.uncurry g)) (hF : ∀ᵐ ω ∂P, ContDiff ℝ 1 fun t ↦ F t ω)
    (hg : ∀ᵐ ω ∂P, Continuous fun t ↦ g t ω) {T : Set (EuclideanSpace ℝ (Fin n))} (hT : IsCompact T)
    {B : Set Y} (hB : MeasurableSet B) (u : EuclideanSpace ℝ (Fin n))
    (hreg : ∀ᵐ ω ∂P, ∀ t ∈ T, F t ω = u → t ∈ interior T ∧ g t ω ∉ frontier B ∧
      (Matrix.of (derivMatrix (fun s ↦ F s ω) t)).det ≠ 0)
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q))
    (hlaw : ∀ᵐ t ∂volume.restrict T, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, Measurable φ →
      ∫⁻ ω, φ (F t ω) * ENNReal.ofReal |(Matrix.of (derivMatrix (fun s ↦ F s ω) t)).det| *
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g t ω) ∂P =
        ∫⁻ v, φ v * q t v)
    {δ : ℝ} (hδ : 0 < δ) {M : Ω → ℝ≥0∞} (hM : ∫⁻ ω, M ω ∂P ≠ ∞)
    (hdom : ∀ᵐ ω ∂P, ∀ᵐ v, v ∈ ball u δ →
      ({t ∈ T | F t ω = v ∧ g t ω ∈ B}.encard : ℝ≥0∞) ≤ M ω)
    (hq_cont : ContinuousAt (fun v ↦ ∫⁻ t in T, q t v) u) :
    ∫⁻ ω, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) ∂P = ∫⁻ t in T, q t u := by
  simp only [det_derivMatrix] at hreg hlaw
  exact lintegral_encard_levelSet_eq_of_abs_det_fderiv hFm hgm hF hg hT hB u hreg hq hlaw hδ hM hdom
    hq_cont

end Measurable
