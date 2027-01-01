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
`E` and almost surely `C¹` paths. Let `g` be a random mark with almost surely continuous paths.
Fix a compact set `T`, a measurable set `B` of marks and a level `u`.
Suppose that the weighted law of `F t` has a kernel
`q t` for almost every `t ∈ T`: for every measurable `φ ≥ 0`,

`E[φ(F t) |det DF(t)| 1_B(g t)] = ∫ φ(v) q t v dv`.

In terms of densities, `q t v = p_t(v) E[|det DF(t)| 1_B(g t) | F t = v]`, the integrand of the
Kac–Rice formula. If almost surely every solution of `F t = u` in `T` is an interior point of `T`
with an invertible derivative and with its mark off the frontier of `B`, and if
`v ↦ ∫_T q t v dt` is upper semicontinuous at `u` (for instance continuous there), then the
expected number of solutions of `F t = u` in `T` with mark in `B` is at most `∫_T q t u dt`.

This is the half of the Kac–Rice formula that needs no domination of the counts. The proof is the
one of Adler and Taylor. By Kac's counting formula in its lower-integral form
(`TauCeti.lintegral_bump_abs_det_fderiv_eq_encard_levelSet`), almost surely the count equals, for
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
* `Measurable.aemeasurable_setLIntegral_bump`: the integral `N^ε` is almost everywhere measurable in
  the sample.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  2007, Theorem 11.2.6, (11.2.13), p. 271, and its proof, p. 272. The source assumes the
  conditions (b)–(g) of its Theorem 11.2.1; here they are replaced by the kernel identity and upper
  semicontinuity of `v ↦ ∫_T q t v dt` at `u`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {Ω E Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Y]
  [MeasurableSpace Y]

omit [TopologicalSpace Y] in
/-- Joint measurability of the integrand of Kac's counting formula in the point and the sample. -/
private theorem aemeasurable_bump_integrand {P : Measure Ω} {ν : Measure E} {F : E → Ω → E}
    {g : E → Ω → Y} (hFm : Measurable (Function.uncurry F)) (hgm : Measurable (Function.uncurry g))
    (hF : ∀ᵐ ω ∂P, Differentiable ℝ fun t ↦ F t ω) {B : Set Y} (hB : MeasurableSet B)
    {φ : E → ℝ≥0∞} (hφ : Measurable φ) :
    AEMeasurable (Function.uncurry fun ω t ↦ φ (F t ω) *
      ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s ω) t).det| *
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g t ω)) (P.prod ν) := by
  have hF' : Measurable fun p : Ω × E ↦ F p.2 p.1 := hFm.comp measurable_swap
  have hg' : Measurable fun p : Ω × E ↦ g p.2 p.1 := hgm.comp measurable_swap
  have hD := aestronglyMeasurable_uncurry_fderiv_of_ae_differentiableAt (μ := P.prod ν)
    (f := fun ω s ↦ F s ω) hF'.stronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst.ae hF).mono fun _ h ↦ h.differentiableAt)
  exact ((hφ.comp hF').aemeasurable.mul
    ((continuous_abs.comp ContinuousLinearMap.continuous_det).comp_aestronglyMeasurable
      hD).aemeasurable.ennreal_ofReal).mul
    ((measurable_const.indicator hB).comp hg').aemeasurable

omit [TopologicalSpace Y] in
/-- The normalized integral `|B(u, ε)|⁻¹ ∫⁻_T 1_{B(u, ε)}(F t) |det DF(t)| 1_B(g t) dt` of Kac's
counting formula is almost everywhere measurable in the sample. -/
theorem _root_.Measurable.aemeasurable_setLIntegral_bump {P : Measure Ω} {F : E → Ω → E}
    {g : E → Ω → Y}
    (hFm : Measurable (Function.uncurry F)) (hgm : Measurable (Function.uncurry g))
    (hF : ∀ᵐ ω ∂P, Differentiable ℝ fun t ↦ F t ω) (T : Set E) {B : Set Y} (hB : MeasurableSet B)
    (u : E) (ε : ℝ) :
    AEMeasurable (fun ω ↦ (volume (ball u ε))⁻¹ * ∫⁻ t in T,
      (ball u ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F t ω) *
        ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s ω) t).det| *
          B.indicator (fun _ ↦ 1) (g t ω)) P :=
  (aemeasurable_bump_integrand hFm hgm hF hB
    (measurable_const.indicator measurableSet_ball)).lintegral_prod_right'.const_mul _

omit [TopologicalSpace Y] in
/-- The mean of the integral of Kac's counting formula is an average of the kernel: if the weighted
law of `F t` has the kernel `q t` for almost every `t ∈ T`, that is
`E[φ(F t) |det DF(t)| 1_B(g t)] = ∫ φ(v) q t v dv` for all measurable `φ ≥ 0`, then by Tonelli's
theorem `E[|B(u, ε)|⁻¹ ∫⁻_T 1_{B(u, ε)}(F t) |det DF(t)| 1_B(g t) dt]` is the average over the
ball `B(u, ε)` of `v ↦ ∫⁻_T q t v dt`. -/
theorem lintegral_setLIntegral_bump_eq_setLAverage {P : Measure Ω} [SFinite P] {F : E → Ω → E}
    {g : E → Ω → Y} (hFm : Measurable (Function.uncurry F)) (hgm : Measurable (Function.uncurry g))
    (hF : ∀ᵐ ω ∂P, Differentiable ℝ fun t ↦ F t ω) {T : Set E} {B : Set Y}
    (hB : MeasurableSet B) {q : E → E → ℝ≥0∞} (hq : Measurable (Function.uncurry q))
    (hlaw : ∀ᵐ t ∂volume.restrict T, ∀ φ : E → ℝ≥0∞, Measurable φ →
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
        refine lintegral_congr_ae (hlaw.mono fun t ht ↦ ?_)
        dsimp only
        rw [ht _ (measurable_const.indicator measurableSet_ball),
          ← lintegral_indicator measurableSet_ball]
        congr 1 with v
        by_cases hv : v ∈ ball u ε <;> simp [hv]
    _ = ∫⁻ v in ball u ε, ∫⁻ t in T, q t v := lintegral_lintegral_swap hq.aemeasurable

/-- **The Kac–Rice upper bound**, for a random self-map of a finite-dimensional real inner product
space. Let `F` and the mark `g` be jointly measurable with almost surely `C¹` and continuous paths,
respectively. Let `T` be compact and `B` a measurable set of marks.
Suppose that almost surely every solution of
`F t = u` in `T` is an interior point of `T` with `det DF(t) ≠ 0` and with its mark off the
frontier of `B`;
that for almost every `t ∈ T` the weighted law of `F t` has the kernel `q t`, that is
`E[φ(F t) |det DF(t)| 1_B(g t)] = ∫ φ(v) q t v dv` for all measurable `φ ≥ 0`; and that
`v ↦ ∫_T q t v dt` is upper semicontinuous at `u`. Then the expected number of solutions of
`F t = u` in `T` with mark in `B` is at most `∫_T q t u dt`. -/
theorem lintegral_encard_levelSet_le_of_abs_det_fderiv {P : Measure Ω} [SFinite P]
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
    (hq_usc : UpperSemicontinuousAt (fun v ↦ ∫⁻ t in T, q t v) u) :
    ∫⁻ ω, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) ∂P ≤ ∫⁻ t in T, q t u := by
  have hF' : ∀ᵐ ω ∂P, Differentiable ℝ fun t ↦ F t ω :=
    hF.mono fun _ h ↦ h.differentiable one_ne_zero
  -- Almost surely, the count is the limit of the integrals `N^ε` of Kac's counting formula.
  have hpath : ∀ᵐ ω ∂P, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) =
      liminf (fun ε ↦ (volume (ball u ε))⁻¹ * ∫⁻ t in T,
        (ball u ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F t ω) *
          ENNReal.ofReal |(fderiv ℝ (fun s ↦ F s ω) t).det| * B.indicator (fun _ ↦ 1) (g t ω))
        (𝓝[>] 0) := by
    filter_upwards [hreg, hF, hg] with ω hω hFω hgω
    rw [liminf_congr (lintegral_bump_abs_det_fderiv_eq_encard_levelSet hT
      hFω.continuous.continuousOn hFω.contDiffOn hgω.continuousOn hω),
      liminf_const]
  -- Fatou's lemma, then the means of the `N^ε` are averages of `v ↦ ∫_T q t v dt` over balls.
  calc ∫⁻ ω, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) ∂P
      = _ := lintegral_congr_ae hpath
    _ ≤ _ := lintegral_liminf_le' fun ε ↦
        hFm.aemeasurable_setLIntegral_bump hgm hF' T hB u ε
    _ = liminf (fun ε ↦ ⨍⁻ v in ball u ε, ∫⁻ t in T, q t v) (𝓝[>] 0) := by
        simp only [lintegral_setLIntegral_bump_eq_setLAverage hFm hgm hF'
          hB hq hlaw]
    _ ≤ limsup (fun ε ↦ ⨍⁻ v in ball u ε, ∫⁻ t in T, q t v) (𝓝[>] 0) := liminf_le_limsup
    _ ≤ ∫⁻ t in T, q t u := hq_usc.limsup_setLAverage_ball_le volume

/-- **The Kac–Rice upper bound** on `ℝⁿ`. Let `F : ℝⁿ → ℝⁿ` and the mark `g`
be jointly measurable with almost surely `C¹` and continuous paths, respectively.
Let `T` be compact and `B` a measurable set of marks.
Suppose that almost surely every solution of `F t = u` in `T` is an interior point of `T`
at which the matrix `TauCeti.derivMatrix` of partial derivatives is nonsingular and whose mark
lies off the frontier of `B`; that for almost every `t ∈ T` the weighted law of `F t` has kernel
`q t`, namely
`E[φ(F t) |det DF(t)| 1_B(g t)] = ∫ φ(v) q t v dv` for all measurable `φ ≥ 0`; and that
`v ↦ ∫_T q t v dt` is upper semicontinuous at `u`. Then the expected number of solutions of
`F t = u` in `T` with mark in `B` is at most `∫_T q t u dt`. -/
theorem lintegral_encard_levelSet_le {n : ℕ} {P : Measure Ω} [SFinite P]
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
    (hq_usc : UpperSemicontinuousAt (fun v ↦ ∫⁻ t in T, q t v) u) :
    ∫⁻ ω, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) ∂P ≤ ∫⁻ t in T, q t u := by
  simp only [det_derivMatrix] at hreg hlaw
  exact lintegral_encard_levelSet_le_of_abs_det_fderiv hFm hgm hF hg hT hB u hreg hq hlaw hq_usc

end TauCeti
