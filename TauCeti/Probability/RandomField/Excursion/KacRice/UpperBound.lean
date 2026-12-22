/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.MeasureTheory.Function.AreaFormula.KacCounting
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Integral.Average.Tendsto

/-!
# The Kac–Rice upper bound

Let `F` be a random field on a finite-dimensional real inner product space `E`, with values in
`E` and `C¹` paths, and let `g` be a random mark with continuous paths. Fix a compact set `T`, an
open set `B` of marks and a level `u`. Suppose that the weighted law of `F t` has a kernel `q t`:
for every measurable `φ ≥ 0`,

`E[φ(F t) |det DF(t)| 1_B(g t)] = ∫ φ(v) q t v dv`.

In terms of densities, `q t v = p_t(v) E[|det DF(t)| 1_B(g t) | F t = v]`, the integrand of the
Kac–Rice formula. If almost surely every solution of `F t = u` in `T` is an interior point of `T`
with an invertible derivative and with its mark off the frontier of `B`, and if
`v ↦ ∫_T q t v dt` is upper semicontinuous at `u` (for instance continuous there), then the
expected number of solutions of `F t = u` in `T` with mark in `B` is at most `∫_T q t u dt`.

This is the half of the Kac–Rice formula that needs no domination of the counts. The proof is the
one of Adler and Taylor. By Kac's counting formula
(`TauCeti.integral_bump_abs_det_fderiv_eq_ncard_levelSet`), almost surely the count equals, for
every small `ε > 0`, the integral `N^ε = ∫_T δ_ε(F t − u) 1_B(g t) |det DF(t)| dt`, where
`δ_ε` is the normalized indicator of the ball of radius `ε`. Fatou's lemma bounds the expected
count by `liminf E N^ε`. By Tonelli's theorem and the kernel,
`E N^ε = |B(u, ε)|⁻¹ ∫_{B(u, ε)} ∫_T q t v dt dv`, an average over the ball, which the upper
semicontinuity bounds in the limit by `∫_T q t u dt`.

## Main results

* `TauCeti.lintegral_encard_levelSet_le_of_abs_det_fderiv`: the Kac–Rice upper bound for a random
  self-map of a finite-dimensional real inner product space, with the Jacobian determinant
  `det DF(t)`.
* `TauCeti.lintegral_encard_levelSet_le`: the same for random maps of `ℝⁿ`, with the determinant
  of the matrix `TauCeti.derivMatrix` of partial derivatives.
* `TauCeti.lintegral_setLIntegral_bump_eq_setLAverage`: the Tonelli step, which writes the mean of
  the integral `N^ε` of Kac's counting formula as the average over `B(u, ε)` of
  `v ↦ ∫_T q t v dt`.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  2007, Theorem 11.2.6, (11.2.13), p. 271, and its proof, p. 272. The source assumes the
  conditions (b)–(g) of its Theorem 11.2.1; here they are replaced by the kernel and its upper
  semicontinuity at the level.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {Ω E Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
/-- The integral of Kac's counting formula, as a lower integral: for `ε > 0`, the real integral
`∫_T |B(u, ε)|⁻¹ 1_{B(u, ε)}(F t) 1_B(g t) |det DF(t)| dt` of a `C¹` map `F` and a continuous mark
`g` is `|B(u, ε)|⁻¹ ∫⁻_T 1_{B(u, ε)}(F t) |det DF(t)| 1_B(g t) dt`. -/
private theorem ofReal_setIntegral_bump_eq {F : E → E} {g : E → Y} {T : Set E} {B : Set Y}
    {u : E} {ε : ℝ} (hF : ContDiff ℝ 1 F) (hg : Continuous g) (hT : IsCompact T) (hB : IsOpen B)
    (hε : 0 < ε) :
    ENNReal.ofReal (∫ t in T, (volume.real (ball u ε))⁻¹ *
        (ball u ε).indicator (fun _ ↦ (1 : ℝ)) (F t) * B.indicator (fun _ ↦ (1 : ℝ)) (g t) *
          |(fderiv ℝ F t).det|) =
      (volume (ball u ε))⁻¹ * ∫⁻ t in T, (ball u ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F t) *
        ENNReal.ofReal |(fderiv ℝ F t).det| * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g t) := by
  have hpos : 0 < volume (ball u ε) := measure_ball_pos volume u hε
  have hfin : volume (ball u ε) ≠ ∞ := measure_ball_lt_top.ne
  have hcinv : ENNReal.ofReal (volume.real (ball u ε))⁻¹ = (volume (ball u ε))⁻¹ := by
    rw [measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hpos.ne' hfin),
      ENNReal.ofReal_toReal hfin]
  set c := (volume.real (ball u ε))⁻¹
  have hc : 0 ≤ c := inv_nonneg.2 measureReal_nonneg
  have hdet : Continuous fun t ↦ |(fderiv ℝ F t).det| :=
    (ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).abs
  have hmF : Measurable fun t ↦ (ball u ε).indicator (fun _ ↦ (1 : ℝ)) (F t) :=
    (measurable_const.indicator measurableSet_ball).comp hF.continuous.measurable
  -- The indicator of `B` along `g` is the indicator of the open set `g ⁻¹' B`.
  have hmg : Measurable fun t ↦ B.indicator (fun _ ↦ (1 : ℝ)) (g t) :=
    measurable_const.indicator (hB.preimage hg).measurableSet
  -- The integrand is bounded by the integrable function `c |det DF|` on the compact set `T`.
  have hint : IntegrableOn (fun t ↦ c * (ball u ε).indicator (fun _ ↦ (1 : ℝ)) (F t) *
      B.indicator (fun _ ↦ (1 : ℝ)) (g t) * |(fderiv ℝ F t).det|) T := by
    refine Integrable.mono' ((hdet.continuousOn.integrableOn_compact hT).const_mul c)
      (((measurable_const.mul hmF).mul hmg).mul hdet.measurable).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    by_cases h₁ : F t ∈ ball u ε <;> by_cases h₂ : g t ∈ B <;>
      simp [h₁, h₂, abs_of_nonneg hc, mul_nonneg hc (abs_nonneg _)]
  have hnn : ∀ t, 0 ≤ c * (ball u ε).indicator (fun _ ↦ (1 : ℝ)) (F t) *
      B.indicator (fun _ ↦ (1 : ℝ)) (g t) * |(fderiv ℝ F t).det| := fun t ↦
    mul_nonneg (mul_nonneg (mul_nonneg hc (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (abs_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hpos.ne')]
  refine setLIntegral_congr_fun hT.measurableSet fun t _ ↦ ?_
  by_cases h₁ : F t ∈ ball u ε <;> by_cases h₂ : g t ∈ B <;>
    simp [h₁, h₂, ENNReal.ofReal_mul hc, hcinv]

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
/-- Kac's counting formula for a `C¹` map, in the form of a lower integral: under the regularity
hypothesis at the level `u`, for every small `ε > 0` the number of solutions of `F t = u` in `T`
with mark in `B` is `|B(u, ε)|⁻¹ ∫⁻_T 1_{B(u, ε)}(F t) |det DF(t)| 1_B(g t) dt`. -/
private theorem eventually_bump_eq_encard {F : E → E} {g : E → Y} {T : Set E} {B : Set Y} {u : E}
    (hF : ContDiff ℝ 1 F) (hg : Continuous g) (hT : IsCompact T) (hB : IsOpen B)
    (hreg : ∀ t ∈ T, F t = u → t ∈ interior T ∧ g t ∉ frontier B ∧ (fderiv ℝ F t).det ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (volume (ball u ε))⁻¹ * ∫⁻ t in T,
        (ball u ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F t) * ENNReal.ofReal |(fderiv ℝ F t).det| *
          B.indicator (fun _ ↦ 1) (g t) =
      ({t ∈ T | F t = u ∧ g t ∈ B}.encard : ℝ≥0∞) := by
  obtain ⟨hfin, hev⟩ := integral_bump_abs_det_fderiv_eq_ncard_levelSet hT hF.continuous.continuousOn
    hF.contDiffOn hg.continuousOn hreg
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0
  rw [← ofReal_setIntegral_bump_eq hF hg hT hB hε0, hε, ENNReal.ofReal_natCast,
    ← (hfin.subset (t := {t ∈ T | F t = u ∧ g t ∈ B}) fun t ht ↦ ⟨ht.1, ht.2.1⟩).cast_ncard_eq,
    ENat.toENNReal_coe]

omit [TopologicalSpace Y] [OpensMeasurableSpace Y] in
/-- Joint measurability of the integrand of Kac's counting formula in the point and the sample. -/
private theorem aemeasurable_bump_integrand {P : Measure Ω} {ν : Measure E} {F : E → Ω → E}
    {g : E → Ω → Y} (hFm : Measurable (Function.uncurry F)) (hgm : Measurable (Function.uncurry g))
    (hF : ∀ ω, Differentiable ℝ fun t ↦ F t ω) {B : Set Y} (hB : MeasurableSet B)
    {φ : E → ℝ≥0∞} (hφ : Measurable φ) :
    AEMeasurable (Function.uncurry fun ω t ↦ φ (F t ω) *
      ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s ω) t).det| *
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g t ω)) (P.prod ν) := by
  have hF' : Measurable fun p : Ω × E ↦ F p.2 p.1 := hFm.comp measurable_swap
  have hg' : Measurable fun p : Ω × E ↦ g p.2 p.1 := hgm.comp measurable_swap
  have hD := aestronglyMeasurable_fderiv_uncurry_of_ae_differentiableAt (μ := P.prod ν)
    (f := fun ω s ↦ F s ω) hF'.stronglyMeasurable (.of_forall fun p ↦ (hF p.1).differentiableAt)
  exact ((hφ.comp hF').aemeasurable.mul
    ((continuous_abs.comp ContinuousLinearMap.continuous_det).comp_aestronglyMeasurable
      hD).aemeasurable.ennreal_ofReal).mul
    ((measurable_const.indicator hB).comp hg').aemeasurable

omit [TopologicalSpace Y] [OpensMeasurableSpace Y] in
/-- The mean of the integral of Kac's counting formula is an average of the kernel: if the weighted
law of `F t` has the kernel `q t` for `t ∈ T`, that is
`E[φ(F t) |det DF(t)| 1_B(g t)] = ∫ φ(v) q t v dv` for all measurable `φ ≥ 0`, then by Tonelli's
theorem `E[|B(u, ε)|⁻¹ ∫⁻_T 1_{B(u, ε)}(F t) |det DF(t)| 1_B(g t) dt]` is the average over the
ball `B(u, ε)` of `v ↦ ∫⁻_T q t v dt`. -/
theorem lintegral_setLIntegral_bump_eq_setLAverage {P : Measure Ω} [SFinite P] {F : E → Ω → E}
    {g : E → Ω → Y} (hFm : Measurable (Function.uncurry F)) (hgm : Measurable (Function.uncurry g))
    (hF : ∀ ω, Differentiable ℝ fun t ↦ F t ω) {T : Set E} (hT : MeasurableSet T) {B : Set Y}
    (hB : MeasurableSet B) {q : E → E → ℝ≥0∞} (hq : Measurable (Function.uncurry q))
    (hlaw : ∀ t ∈ T, ∀ φ : E → ℝ≥0∞, Measurable φ →
      ∫⁻ ω, φ (F t ω) * ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s ω) t).det| *
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g t ω) ∂P =
        ∫⁻ v, φ v * q t v)
    (u : E) (ε : ℝ) :
    ∫⁻ ω, ((volume (ball u ε))⁻¹ * ∫⁻ t in T, (ball u ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F t ω) *
        ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s ω) t).det| * B.indicator (fun _ ↦ 1) (g t ω)) ∂P =
      ⨍⁻ v in ball u ε, ∫⁻ t in T, q t v := by
  have hbump := aemeasurable_bump_integrand (P := P) (ν := volume.restrict T) hFm hgm hF hB
    (φ := (ball u ε).indicator fun _ ↦ (1 : ℝ≥0∞)) (measurable_const.indicator measurableSet_ball)
  have hJ := hbump.lintegral_prod_right'
  simp only [Function.uncurry_apply_pair] at hJ
  rw [lintegral_const_mul'' _ hJ, lintegral_lintegral_swap hbump,
    setLAverage_eq, ENNReal.div_eq_inv_mul]
  congr 1
  calc ∫⁻ t in T, ∫⁻ ω, (ball u ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F t ω) *
        ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s ω) t).det| * B.indicator (fun _ ↦ 1) (g t ω) ∂P
      = ∫⁻ t in T, ∫⁻ v in ball u ε, q t v := by
        refine setLIntegral_congr_fun hT fun t ht ↦ ?_
        rw [hlaw t ht _ (measurable_const.indicator measurableSet_ball),
          ← lintegral_indicator measurableSet_ball]
        congr 1 with v
        by_cases hv : v ∈ ball u ε <;> simp [hv]
    _ = ∫⁻ v in ball u ε, ∫⁻ t in T, q t v := lintegral_lintegral_swap hq.aemeasurable

/-- **The Kac–Rice upper bound**, for a random self-map of a finite-dimensional real inner product
space. Let `F` have `C¹` paths and the mark `g` continuous paths, both jointly measurable, let `T`
be compact and `B` an open set of marks. Suppose that almost surely every solution of `F t = u` in
`T` is an interior point of `T` with `det DF(t) ≠ 0` and with its mark off the frontier of `B`;
that for `t ∈ T` the weighted law of `F t` has the kernel `q t`, that is
`E[φ(F t) |det DF(t)| 1_B(g t)] = ∫ φ(v) q t v dv` for all measurable `φ ≥ 0`; and that
`v ↦ ∫_T q t v dt` is upper semicontinuous at `u`. Then the expected number of solutions of
`F t = u` in `T` with mark in `B` is at most `∫_T q t u dt`. -/
theorem lintegral_encard_levelSet_le_of_abs_det_fderiv {P : Measure Ω} [SFinite P]
    {F : E → Ω → E} {g : E → Ω → Y} (hFm : Measurable (Function.uncurry F))
    (hgm : Measurable (Function.uncurry g)) (hF : ∀ ω, ContDiff ℝ 1 fun t ↦ F t ω)
    (hg : ∀ ω, Continuous fun t ↦ g t ω) {T : Set E} (hT : IsCompact T) {B : Set Y}
    (hB : IsOpen B) (u : E)
    (hreg : ∀ᵐ ω ∂P, ∀ t ∈ T, F t ω = u → t ∈ interior T ∧ g t ω ∉ frontier B ∧
      (fderiv ℝ (fun s ↦ F s ω) t).det ≠ 0)
    {q : E → E → ℝ≥0∞} (hq : Measurable (Function.uncurry q))
    (hlaw : ∀ t ∈ T, ∀ φ : E → ℝ≥0∞, Measurable φ →
      ∫⁻ ω, φ (F t ω) * ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s ω) t).det| *
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g t ω) ∂P =
        ∫⁻ v, φ v * q t v)
    (hq_usc : UpperSemicontinuousAt (fun v ↦ ∫⁻ t in T, q t v) u) :
    ∫⁻ ω, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) ∂P ≤ ∫⁻ t in T, q t u := by
  have hF' : ∀ ω, Differentiable ℝ fun t ↦ F t ω := fun ω ↦ (hF ω).differentiable one_ne_zero
  -- Almost surely, the count is the limit of the integrals `N^ε` of Kac's counting formula.
  have hpath : ∀ᵐ ω ∂P, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) =
      liminf (fun ε ↦ (volume (ball u ε))⁻¹ * ∫⁻ t in T,
        (ball u ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F t ω) *
          ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s ω) t).det| * B.indicator (fun _ ↦ 1) (g t ω))
        (𝓝[>] 0) := by
    filter_upwards [hreg] with ω hω
    rw [liminf_congr (eventually_bump_eq_encard (hF ω) (hg ω) hT hB hω), liminf_const]
  -- Fatou's lemma, then the means of the `N^ε` are averages of `v ↦ ∫_T q t v dt` over balls.
  calc ∫⁻ ω, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) ∂P
      = _ := lintegral_congr_ae hpath
    _ ≤ _ := lintegral_liminf_le' fun ε ↦ (aemeasurable_bump_integrand hFm hgm hF'
          hB.measurableSet (measurable_const.indicator measurableSet_ball)).lintegral_prod_right'
          |>.const_mul _
    _ = liminf (fun ε ↦ ⨍⁻ v in ball u ε, ∫⁻ t in T, q t v) (𝓝[>] 0) := by
        simp only [lintegral_setLIntegral_bump_eq_setLAverage hFm hgm hF' hT.measurableSet
          hB.measurableSet hq hlaw]
    _ ≤ limsup (fun ε ↦ ⨍⁻ v in ball u ε, ∫⁻ t in T, q t v) (𝓝[>] 0) := liminf_le_limsup
    _ ≤ ∫⁻ t in T, q t u := hq_usc.limsup_setLAverage_ball_le volume

/-- **The Kac–Rice upper bound** on `ℝⁿ`. Let `F : ℝⁿ → ℝⁿ` have `C¹` paths and the mark `g`
continuous paths, both jointly measurable, let `T` be compact and `B` an open set of marks.
Suppose that almost surely every solution of `F t = u` in `T` is an interior point of `T` at which
the matrix `TauCeti.derivMatrix` of partial derivatives is nonsingular and whose mark lies off the
frontier of `B`; that for `t ∈ T` the weighted law of `F t` has the kernel `q t`, that is
`E[φ(F t) |det DF(t)| 1_B(g t)] = ∫ φ(v) q t v dv` for all measurable `φ ≥ 0`; and that
`v ↦ ∫_T q t v dt` is upper semicontinuous at `u`. Then the expected number of solutions of
`F t = u` in `T` with mark in `B` is at most `∫_T q t u dt`. -/
theorem lintegral_encard_levelSet_le {n : ℕ} {P : Measure Ω} [SFinite P]
    {F : EuclideanSpace ℝ (Fin n) → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Ω → Y} (hFm : Measurable (Function.uncurry F))
    (hgm : Measurable (Function.uncurry g)) (hF : ∀ ω, ContDiff ℝ 1 fun t ↦ F t ω)
    (hg : ∀ ω, Continuous fun t ↦ g t ω) {T : Set (EuclideanSpace ℝ (Fin n))} (hT : IsCompact T)
    {B : Set Y} (hB : IsOpen B) (u : EuclideanSpace ℝ (Fin n))
    (hreg : ∀ᵐ ω ∂P, ∀ t ∈ T, F t ω = u → t ∈ interior T ∧ g t ω ∉ frontier B ∧
      (Matrix.of (derivMatrix (fun s ↦ F s ω) t)).det ≠ 0)
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q))
    (hlaw : ∀ t ∈ T, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, Measurable φ →
      ∫⁻ ω, φ (F t ω) * ENNReal.ofReal |(Matrix.of (derivMatrix (fun s ↦ F s ω) t)).det| *
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g t ω) ∂P =
        ∫⁻ v, φ v * q t v)
    (hq_usc : UpperSemicontinuousAt (fun v ↦ ∫⁻ t in T, q t v) u) :
    ∫⁻ ω, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) ∂P ≤ ∫⁻ t in T, q t u := by
  simp only [det_derivMatrix] at hreg hlaw
  exact lintegral_encard_levelSet_le_of_abs_det_fderiv hFm hgm hF hg hT hB u hreg hq hlaw hq_usc

end TauCeti
