/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Convergence
import TauCeti.Analysis.Sobolev.GraphStep.Derivative
import TauCeti.Analysis.Sobolev.WeakDeriv.ParametricIntegral
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.Lp.AverageProduct
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Mollification with a variable radius

For a profile `ζ` supported in the closed unit ball and a radius function `r`, the mollification of
variable radius of a function `u` is

`x ↦ ∫ y, ζ y • u (x - r x • y)`.

At a point with `r x ≠ 0` it averages `u` over the ball of radius `|r x|`, and it is smooth near
such points if `r` and `ζ` are. At a point with `r x = 0` it is `u x`, if `ζ` has integral one.
A radius that vanishes on a set therefore smooths `u` off this set and keeps its values there, with
no cutoff and no loss of regularity in between: for a smooth `h` vanishing off a bounded open `W`,
the mollifications with the radius `δ h` converge to `u` in `W^{k,p}(W)` as `δ → 0`, for
`1 ≤ p < ∞`.

## Proof of the convergence

For fixed `y` in the unit ball the shift `x ↦ x - δ h(x) y` is a small perturbation of the identity
that maps `W` into itself, so that composition with it is bounded on `Lᵖ(W)`, uniformly in small
`δ`, and converges to the identity as `δ → 0`. The weak derivative of the mollification is
obtained from the change of variables for the shifts and weak differentiation under the integral
(`TauCeti.hasWeakLineDerivOn_integral_prod_left`). It is a sum of averages of `u` and of its
derivatives against other smooth kernels `κ(δ, x, y)`. The convergence is therefore proved for all
such kernels, by induction on the order.

## Main declarations

* `TauCeti.variableMollification`: the mollification of variable radius.
* `TauCeti.variableMollification_eq_self`, `TauCeti.variableMollification_eq_integral_smul`: its
  value where the radius vanishes and where it does not.
* `TauCeti.variableMollification_congr`: the value at a point depends only on the function on the
  ball of radius `|r x|` around it.
* `TauCeti.variableMollification_add`, `TauCeti.variableMollification_sub`,
  `TauCeti.variableMollification_const_smul`, `TauCeti.variableMollification_clm_comp`,
  `TauCeti.variableMollification_const`: linearity in the function, and constants.
* `TauCeti.contDiffOn_variableMollification`: smoothness where the radius does not vanish, for a
  function that is locally integrable near the balls that are used.
* `TauCeti.MemWkp.variableMollification`, `TauCeti.MemWkp.tendstoWkp_variableMollification`:
  stability of `W^{k,p}(W)` and convergence there.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 3.2.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {W : Opens E} {h : E → ℝ} {L : ℝ≥0}

/-- **Mollification with a variable radius.** For a profile `ζ` and a radius function `r`, this is
`x ↦ ∫ y, ζ y • u (x - r x • y) ∂μ`. Where `r x ≠ 0` it averages `u` against the profile rescaled
to radius `|r x|` around `x` (`TauCeti.variableMollification_eq_integral_smul`), and where
`r x = 0` it is the value `u x` if `ζ` has integral one
(`TauCeti.variableMollification_eq_self`). -/
def variableMollification (ζ r : E → ℝ) (u : E → X) (μ : Measure E) (x : E) : X :=
  ∫ y, ζ y • u (x - r x • y) ∂μ

/-! ### The shifts `x ↦ x - δ h(x) y` -/

section Shift

/-- The shift `(x, y) ↦ x - δ h(x) y`. -/
private def shift (h : E → ℝ) (δ : ℝ) (z : E × E) : E := z.1 - (δ * h z.1) • z.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem shift_zero (z : E × E) : shift h 0 z = z.1 := by simp [shift]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_shift (hL : LipschitzWith L h) (δ : ℝ) : Continuous (shift h δ) :=
  continuous_fst.sub ((continuous_const.mul (hL.continuous.comp continuous_fst)).smul
    continuous_snd)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `|δ| L ≤ 1/2` and `y` in the unit ball, a factor `δ y` halves an `L`-Lipschitz bound. -/
private theorem abs_mul_mul_norm_le_half {δ t : ℝ} (hδ : |δ| * L ≤ 1 / 2) {y : E} (hy : ‖y‖ ≤ 1)
    (ht : 0 ≤ t) : |δ| * (L * t) * ‖y‖ ≤ 1 / 2 * t := by
  calc |δ| * (L * t) * ‖y‖ ≤ |δ| * (L * t) * 1 := by gcongr
    _ = |δ| * L * t := by ring
    _ ≤ 1 / 2 * t := by gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `|δ| Lip(h) ≤ 1/2` the shifts by vectors of the unit ball map `W` into itself, if `h`
vanishes off `W`. -/
private theorem shift_mem (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0) {δ : ℝ}
    (hδ : |δ| * L ≤ 1 / 2) {x y : E} (hx : x ∈ W) (hy : ‖y‖ ≤ 1) : shift h δ (x, y) ∈ W := by
  by_contra hsh
  have h1 : |h x| ≤ L * (|δ| * |h x| * ‖y‖) := by
    have := hL.norm_sub_le x (shift h δ (x, y))
    rw [h0 _ hsh, sub_zero] at this
    simpa [shift, norm_smul, abs_mul] using this
  have h2 := abs_mul_mul_norm_le_half hδ hy (abs_nonneg (h x))
  have h3 : h x = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
  exact hsh (by simpa [shift, h3] using hx)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem antilipschitzWith_shift (hL : LipschitzWith L h) {δ : ℝ} (hδ : |δ| * L ≤ 1 / 2)
    {y : E} (hy : ‖y‖ ≤ 1) : AntilipschitzWith 2 fun x => shift h δ (x, y) := by
  refine AntilipschitzWith.of_le_mul_dist fun a b => ?_
  have h1 : ‖(δ * h a - δ * h b) • y‖ ≤ 1 / 2 * ‖a - b‖ := by
    rw [norm_smul, ← mul_sub, norm_mul, Real.norm_eq_abs δ]
    refine le_trans ?_ (abs_mul_mul_norm_le_half hδ hy (norm_nonneg (a - b)))
    gcongr
    exact hL.norm_sub_le a b
  have h2 : a - b = shift h δ (a, y) - shift h δ (b, y) + (δ * h a - δ * h b) • y := by
    simp only [shift, sub_smul]
    abel
  have h3 : ‖a - b‖ ≤ ‖shift h δ (a, y) - shift h δ (b, y)‖ + ‖(δ * h a - δ * h b) • y‖ :=
    (congrArg norm h2).trans_le (norm_add_le _ _)
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  linarith

/-- The product of the measure on `W` and of the measure on the closed unit ball. -/
private abbrev shiftMeasure (μ : Measure E) (W : Opens E) : Measure (E × E) :=
  (μ.restrict W).prod (μ.restrict (closedBall 0 1))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private theorem ae_shiftMeasure [SFinite μ] :
    ∀ᵐ z ∂shiftMeasure μ W, z.1 ∈ W ∧ ‖z.2‖ ≤ 1 := by
  rw [shiftMeasure, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (W.isOpen.measurableSet.prod measurableSet_closedBall)]
    with z hz using ⟨hz.1, mem_closedBall_zero_iff.1 hz.2⟩

private theorem map_shift_le (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0) {δ : ℝ}
    (hδ : |δ| * L ≤ 1 / 2) : (shiftMeasure μ W).map (shift h δ) ≤
      (2 ^ finrank ℝ E * μ (closedBall 0 1)) • μ.restrict W := by
  have hm := (continuous_shift hL δ).measurable
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hm hs, shiftMeasure, Measure.prod_apply_symm (hm hs)]
  calc ∫⁻ y in closedBall 0 1, μ.restrict W ((fun x => (x, y)) ⁻¹' (shift h δ ⁻¹' s)) ∂μ
      ≤ ∫⁻ _ in closedBall (0 : E) 1, 2 ^ finrank ℝ E * μ.restrict W s ∂μ := by
        refine setLIntegral_mono measurable_const fun y hy => ?_
        rw [mem_closedBall_zero_iff] at hy
        have hsub : (fun x => (x, y)) ⁻¹' (shift h δ ⁻¹' s) ∩ W ⊆
            (fun x => shift h δ (x, y)) ⁻¹' (s ∩ W) :=
          fun x hx => ⟨hx.1, shift_mem hL h0 hδ hx.2 hy⟩
        rw [Measure.restrict_apply (measurable_prodMk_right (hm hs)), Measure.restrict_apply hs]
        exact (measure_mono hsub).trans (by
          simpa using (antilipschitzWith_shift hL hδ hy).addHaar_preimage_le μ (s ∩ W))
    _ = _ := by simp [mul_comm, mul_left_comm]

/-- The constant of the change of variables by the shifts. -/
private def shiftConst (μ : Measure E) (p : ℝ≥0∞) : ℝ≥0∞ :=
  (2 ^ finrank ℝ E * μ (closedBall 0 1)) ^ (1 / p).toReal

omit [BorelSpace E] in
private theorem shiftConst_ne_top : shiftConst μ p ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.mul_ne_top (by simp) (isCompact_closedBall _ _).measure_ne_top)

omit [NormedSpace ℝ X] in
private theorem eLpNorm_comp_shift_le (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0) {δ : ℝ}
    (hδ : |δ| * L ≤ 1 / 2) (u : E → X) :
    eLpNorm (fun z => u (shift h δ z)) p (shiftMeasure μ W) ≤
      shiftConst μ p * eLpNorm u p (μ.restrict W) :=
  eLpNorm_comp_le_of_map_le_smul (continuous_shift hL δ).measurable.aemeasurable
    (map_shift_le hL h0 hδ) p

omit [NormedSpace ℝ X] in
private theorem memLp_comp_shift (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0) {δ : ℝ}
    (hδ : |δ| * L ≤ 1 / 2) (hp : p ≠ 0) {u : E → X} (hu : MemLp u p (μ.restrict W)) :
    MemLp (fun z => u (shift h δ z)) p (shiftMeasure μ W) :=
  (memLp_iff_eLpNorm_of_ne_zero hp).2 ((eLpNorm_comp_shift_le hL h0 hδ u).trans_lt
    (ENNReal.mul_lt_top shiftConst_ne_top.lt_top hu.eLpNorm_lt_top))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem eventually_abs_mul_le (L : ℝ≥0) : ∀ᶠ δ : ℝ in 𝓝 0, |δ| * L ≤ 1 / 2 ∧ |δ| ≤ 1 := by
  have : Tendsto (fun δ : ℝ => |δ| * L) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs (G := ℝ)).tendsto 0 |>.mul_const (L : ℝ)
  filter_upwards [this.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    closedBall_mem_nhds (0 : ℝ) one_pos] with δ hδ hδ1 using ⟨hδ, by simpa using hδ1⟩

omit [NormedSpace ℝ X] in
/-- For a continuous function with compact support, composition with the shifts is continuous at
`δ = 0` in `Lᵖ`. -/
private theorem eventually_eLpNorm_comp_shift_sub_le {H : ℝ} (hL : LipschitzWith L h)
    (hH : ∀ x, |h x| ≤ H) (hW : IsBounded (W : Set E)) {g : E → X} (hg : Continuous g)
    (hgc : HasCompactSupport g) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝 0,
      eLpNorm (fun z => g (shift h δ z) - g z.1) p (shiftMeasure μ W) ≤ η := by
  have : IsFiniteMeasure (μ.restrict (W : Set E)) := isFiniteMeasure_restrict.2 hW.measure_lt_top.ne
  have : IsFiniteMeasure (μ.restrict (closedBall (0 : E) 1)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  obtain ⟨ε, hε, hεη⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := shiftMeasure μ W univ ^ p.toReal⁻¹) (by finiteness) hη
  obtain ⟨ρ, hρ, hgρ⟩ := Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous
    hg) ε (NNReal.coe_pos.2 hε)
  have hlim : Tendsto (fun δ : ℝ => |δ| * H) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs (G := ℝ)).tendsto 0 |>.mul_const H
  filter_upwards [hlim.eventually (gt_mem_nhds hρ)] with δ hδ
  have hm : AEStronglyMeasurable (fun z => g (shift h δ z) - g z.1) (shiftMeasure μ W) :=
    ((hg.comp (continuous_shift hL δ)).sub (hg.comp continuous_fst)).aestronglyMeasurable
  refine (eLpNorm_le_of_ae_bound hm (C := ε) ?_).trans
    (le_trans (by rw [mul_comm, ENNReal.ofReal_coe_nnreal]) hεη.le)
  filter_upwards [ae_shiftMeasure (μ := μ) (W := W)] with z hz
  rw [← dist_eq_norm]
  refine (hgρ ?_).le
  calc dist (shift h δ z) z.1 = |δ| * |h z.1| * ‖z.2‖ := by simp [shift, norm_smul]
    _ ≤ |δ| * H * 1 := by
        gcongr
        exacts [mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hH z.1)), hH _, hz.2]
    _ < ρ := by rwa [mul_one]

/-- Composition with the shifts is continuous at `δ = 0` in `Lᵖ`. -/
private theorem tendsto_eLpNorm_comp_shift_sub (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0)
    {H : ℝ} (hH : ∀ x, |h x| ≤ H) (hW : IsBounded (W : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {u : E → X} (hu : MemLp u p (μ.restrict W)) :
    Tendsto (fun δ => eLpNorm (fun z => u (shift h δ z) - u z.1) p (shiftMeasure μ W)) (𝓝 0)
      (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  -- Approximate `u` by a uniformly continuous `g`.
  have hC := shiftConst_ne_top (μ := μ) (p := p)
  obtain ⟨ε, hε, hεη⟩ := ENNReal.exists_nnreal_pos_mul_lt hC
    (ENNReal.div_pos hη.ne' (by norm_num : (3 : ℝ≥0∞) ≠ ∞)).ne'
  obtain ⟨g, hgc, hug, hg, -⟩ := hu.exists_hasCompactSupport_eLpNorm_sub_le hp
    (ENNReal.coe_ne_zero.2 hε.ne')
  have hug' {δ : ℝ} (hδ : |δ| * L ≤ 1 / 2) :
      eLpNorm (fun z => (u - g) (shift h δ z)) p (shiftMeasure μ W) ≤ η / 3 := by
    refine (eLpNorm_comp_shift_le hL h0 hδ _).trans (le_trans ?_ hεη.le)
    rw [mul_comm]
    gcongr
  filter_upwards [eventually_abs_mul_le L, eventually_eLpNorm_comp_shift_sub_le (μ := μ) (p := p) hL
    hH hW hg hgc (ENNReal.div_pos hη.ne' (by norm_num : (3 : ℝ≥0∞) ≠ ∞)).ne'] with δ ⟨hδ, _⟩ hmid
  have h1 := hug' hδ
  have h2 := hug' (δ := 0) (by simp)
  simp only [shift_zero] at h2
  calc eLpNorm (fun z => u (shift h δ z) - u z.1) p (shiftMeasure μ W)
      = eLpNorm ((fun z => (u - g) (shift h δ z)) + (fun z => g (shift h δ z) - g z.1) -
          fun z => (u - g) z.1) p (shiftMeasure μ W) := by
        congr 1
        ext z
        simp only [Pi.sub_apply, Pi.add_apply]
        abel
    _ ≤ η / 3 + η / 3 + η / 3 := (eLpNorm_sub_le hp1).trans
        (add_le_add ((eLpNorm_add_le hp1).trans (add_le_add h1 hmid)) h2)
    _ = η := ENNReal.add_thirds η

end Shift

/-! ### Averages of the shifts against a smooth kernel -/

section Average

/-- The average of the shifts of `u` over the closed unit ball against the kernel `κ`. -/
private def shiftAverage (μ : Measure E) (h : E → ℝ) (κ : ℝ × E × E → ℝ) (u : E → X) (δ : ℝ)
    (x : E) : X :=
  ∫ y in closedBall 0 1, κ (δ, x, y) • u (shift h δ (x, y)) ∂μ

variable {κ : ℝ × E × E → ℝ}

omit [μ.IsAddHaarMeasure] in
private theorem exists_ae_norm_le [SFinite μ] (hκ : Continuous κ) (hW : IsBounded (W : Set E))
    (R : ℝ) : ∃ M : ℝ, ∀ δ : ℝ, |δ| ≤ R → ∀ᵐ z ∂shiftMeasure μ W, ‖κ (δ, z)‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) R).prod (hW.isCompact_closure.prod
    (isCompact_closedBall (0 : E) 1))).exists_bound_of_continuousOn hκ.continuousOn
  exact ⟨M, fun δ hδ => (ae_shiftMeasure (μ := μ) (W := W)).mono fun z hz =>
    hM _ ⟨by simpa using hδ, subset_closure hz.1, by simpa using hz.2⟩⟩

omit [μ.IsAddHaarMeasure] in
private theorem eventually_ae_norm_sub_le [SFinite μ] (hκ : Continuous κ)
    (hW : IsBounded (W : Set E)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ᵐ z ∂shiftMeasure μ W, ‖κ (δ, z) - κ (0, z)‖ ≤ ε := by
  obtain ⟨ρ, hρ, hκρ⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_closedBall (0 : ℝ) 1).prod (hW.isCompact_closure.prod
      (isCompact_closedBall (0 : E) 1))).uniformContinuousOn_of_continuous hκ.continuousOn) ε hε
  filter_upwards [ball_mem_nhds (0 : ℝ) hρ, closedBall_mem_nhds (0 : ℝ) one_pos] with δ hδ hδ1
  filter_upwards [ae_shiftMeasure (μ := μ) (W := W)] with z hz
  have hzQ : z ∈ closure (W : Set E) ×ˢ closedBall (0 : E) 1 :=
    ⟨subset_closure hz.1, by simpa using hz.2⟩
  rw [← dist_eq_norm]
  exact (hκρ (δ, z) ⟨hδ1, hzQ⟩ (0, z) ⟨by simp, hzQ⟩ (by simpa [Prod.dist_eq, hρ] using hδ)).le

private theorem memLp_kernel_smul (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0)
    (hκ : Continuous κ) (hW : IsBounded (W : Set E)) (hp1 : 1 ≤ p) {δ : ℝ} (hδ : |δ| * L ≤ 1 / 2)
    {u : E → X} (hu : MemLp u p (μ.restrict W)) :
    MemLp (fun z => κ (δ, z) • u (shift h δ z)) p (shiftMeasure μ W) := by
  obtain ⟨M, hM⟩ := exists_ae_norm_le (μ := μ) hκ hW |δ|
  have hm := memLp_comp_shift hL h0 hδ (one_pos.trans_le hp1).ne' hu
  refine hm.of_le_mul (c := M) ((hκ.comp (Continuous.prodMk_right δ)).aestronglyMeasurable.smul
    hm.aestronglyMeasurable) ((hM δ le_rfl).mono fun z hz => ?_)
  rw [norm_smul]
  gcongr

omit [BorelSpace E] in
private theorem isFiniteMeasure_shiftMeasure (hW : IsBounded (W : Set E)) :
    IsFiniteMeasure (μ.restrict (W : Set E)) ∧
      IsFiniteMeasure (μ.restrict (closedBall (0 : E) 1)) :=
  ⟨isFiniteMeasure_restrict.2 hW.measure_lt_top.ne,
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne⟩

private theorem memLp_shiftAverage (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0)
    (hκ : Continuous κ) (hW : IsBounded (W : Set E)) (hp1 : 1 ≤ p) {δ : ℝ} (hδ : |δ| * L ≤ 1 / 2)
    {u : E → X} (hu : MemLp u p (μ.restrict W)) :
    MemLp (shiftAverage μ h κ u δ) p (μ.restrict W) := by
  obtain ⟨_, _⟩ := isFiniteMeasure_shiftMeasure (μ := μ) hW
  exact (memLp_kernel_smul hL h0 hκ hW hp1 hδ hu).integral_prod_left hp1

/-- Replacing the kernel by its value at `δ = 0` changes little in `Lᵖ`. -/
private theorem tendsto_eLpNorm_kernel_sub_smul (hκ : Continuous κ) (hW : IsBounded (W : Set E))
    {w : E × E → X} (hw : MemLp w p (shiftMeasure μ W)) :
    Tendsto (fun δ => eLpNorm (fun z => (κ (δ, z) - κ (0, z)) • w z) p (shiftMeasure μ W)) (𝓝 0)
      (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨ε, hε, hεη⟩ := ENNReal.exists_nnreal_pos_mul_lt hw.eLpNorm_ne_top hη.ne'
  filter_upwards [eventually_ae_norm_sub_le (μ := μ) hκ hW (NNReal.coe_pos.2 hε)] with δ hδ
  refine le_trans ?_ hεη.le
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ?_ (hδ.mono fun z hz => ?_) p
  · exact ((hκ.comp (Continuous.prodMk_right δ)).sub
      (hκ.comp (Continuous.prodMk_right 0))).aestronglyMeasurable.smul hw.aestronglyMeasurable
  · rw [nnNorm_smul]
    gcongr
    exact_mod_cast hz

/-- The averages are continuous at `δ = 0` in `Lᵖ`. -/
private theorem tendsto_eLpNorm_shiftAverage_sub (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0)
    {H : ℝ} (hH : ∀ x, |h x| ≤ H) (hκ : Continuous κ) (hW : IsBounded (W : Set E)) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {u : E → X} (hu : MemLp u p (μ.restrict W)) :
    Tendsto (fun δ => eLpNorm (shiftAverage μ h κ u δ - shiftAverage μ h κ u 0) p (μ.restrict W))
      (𝓝 0) (𝓝 0) := by
  obtain ⟨_, _⟩ := isFiniteMeasure_shiftMeasure (μ := μ) hW
  obtain ⟨M, hM⟩ := exists_ae_norm_le (μ := μ) hκ hW 1
  have hu₀ : MemLp (fun z : E × E => u z.1) p (shiftMeasure μ W) := by
    simpa only [shift_zero] using
      memLp_comp_shift hL h0 (δ := 0) (by simp) (one_pos.trans_le hp1).ne' hu
  have hker := tendsto_eLpNorm_kernel_sub_smul hκ hW hu₀
  have hshift := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
    (tendsto_eLpNorm_comp_shift_sub (μ := μ) hL h0 hH hW hp1 hp hu) (.inr ENNReal.ofReal_ne_top)
  have hlim := ENNReal.Tendsto.const_mul
    (a := μ.restrict (closedBall (0 : E) 1) univ ^ (1 - p.toReal⁻¹)) (hshift.add hker)
    (.inr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀
      ((ENNReal.toReal_mono hp hp1).trans' (by simp)))) (measure_ne_top _ _)))
  rw [mul_zero, zero_add, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_abs_mul_le L] with δ hδ
  have hF := memLp_kernel_smul hL h0 hκ hW hp1 hδ.1 hu
  have hF₀ := memLp_kernel_smul hL h0 hκ hW hp1 (δ := 0) (by simp) hu
  have hae : shiftAverage μ h κ u δ - shiftAverage μ h κ u 0 =ᵐ[μ.restrict W] fun x =>
      ∫ y in closedBall 0 1, (κ (δ, x, y) • u (shift h δ (x, y)) -
        κ (0, x, y) • u (shift h 0 (x, y))) ∂μ := by
    filter_upwards [(hF.integrable hp1).prod_right_ae, (hF₀.integrable hp1).prod_right_ae]
      with x hx hx₀
    exact (integral_sub hx hx₀).symm
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_integral_prod_left_le' hp1 (fun z : E × E => κ (δ, z) • u (shift h δ z) -
    κ (0, z) • u (shift h 0 z))).trans ?_
  gcongr
  calc eLpNorm (fun z : E × E => κ (δ, z) • u (shift h δ z) - κ (0, z) • u (shift h 0 z)) p
        (shiftMeasure μ W)
      = eLpNorm ((fun z : E × E => κ (δ, z) • (u (shift h δ z) - u z.1)) +
          fun z => (κ (δ, z) - κ (0, z)) • u z.1) p (shiftMeasure μ W) := by
        congr 1
        ext z
        simp only [shift_zero, Pi.add_apply, smul_sub, sub_smul]
        abel
    _ ≤ _ := (eLpNorm_add_le hp1).trans (by
        gcongr
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ ((hM δ hδ.2).mono fun z hz => ?_) p
        · exact (hκ.comp (Continuous.prodMk_right δ)).aestronglyMeasurable.smul
            ((memLp_comp_shift hL h0 hδ.1 (one_pos.trans_le hp1).ne' hu).sub
              hu₀).aestronglyMeasurable
        · rw [norm_smul]
          gcongr)

end Average

/-! ### Weak derivatives of the averages -/

section Derivative

variable {κ : ℝ × E × E → ℝ} {v : E}

/-- The derivative of the kernel in the space variable. -/
private def kernelDeriv (κ : ℝ × E × E → ℝ) (v : E) (q : ℝ × E × E) : ℝ :=
  fderiv ℝ κ q (0, v, 0)

/-- The kernel multiplied by a coordinate of the derivative of the shift. -/
private def kernelCoord (h : E → ℝ) (κ : ℝ × E × E → ℝ) (v : E) (j : Fin (finrank ℝ E))
    (q : ℝ × E × E) : ℝ :=
  κ q * ((finBasis ℝ E).coord j).toContinuousLinearMap
    (v - (q.1 * fderiv ℝ h q.2.1 v) • q.2.2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem contDiff_kernelDeriv (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) :
    ContDiff ℝ (⊤ : ℕ∞) (kernelDeriv κ v) :=
  (hκ.fderiv_right (by simp)).clm_apply contDiff_const

omit [MeasurableSpace E] [BorelSpace E] in
private theorem contDiff_kernelCoord (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (j : Fin (finrank ℝ E)) : ContDiff ℝ (⊤ : ℕ∞) (kernelCoord h κ v j) := by
  have hdh : ContDiff ℝ (⊤ : ℕ∞) fun x => fderiv ℝ h x v :=
    (hh.fderiv_right (by simp)).clm_apply contDiff_const
  exact hκ.mul (ContinuousLinearMap.contDiff _ |>.comp (contDiff_const.sub
    ((contDiff_fst.mul (hdh.comp (contDiff_fst.comp contDiff_snd))).smul
      (contDiff_snd.comp contDiff_snd))))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_shift (hh : ContDiff ℝ (⊤ : ℕ∞) h) (δ : ℝ) (x y : E) :
    HasFDerivAt (fun x => shift h δ (x, y))
      (ContinuousLinearMap.id ℝ E - (δ • fderiv ℝ h x).smulRight y) x :=
  (hasFDerivAt_id x).sub ((((hh.differentiable (by simp)) x).hasFDerivAt.const_mul δ).smul_const y)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- For `|δ| Lip(h) ≤ 1/2` the shifts by vectors of the unit ball are local diffeomorphisms. -/
private theorem det_fderiv_shift_ne_zero (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hL : LipschitzWith L h)
    {δ : ℝ} (hδ : |δ| * L ≤ 1 / 2) (x : E) {y : E} (hy : ‖y‖ ≤ 1) :
    (fderiv ℝ (fun x => shift h δ (x, y)) x).det ≠ 0 := fun hdet => by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero hdet).ne'
  rw [(hasFDerivAt_shift hh δ x y).fderiv] at hw
  have h1 : w = (δ * fderiv ℝ h x w) • y := by simpa [sub_eq_zero] using hw
  have h2 : ‖w‖ ≤ 1 / 2 * ‖w‖ := by
    calc ‖w‖ = |δ| * ‖fderiv ℝ h x w‖ * ‖y‖ := by
          conv_lhs => rw [h1]
          rw [norm_smul, norm_mul, Real.norm_eq_abs δ]
      _ ≤ |δ| * (L * ‖w‖) * ‖y‖ := by
          gcongr
          exact (fderiv ℝ h x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hL) w
      _ ≤ 1 / 2 * ‖w‖ := abs_mul_mul_norm_le_half hδ hy (norm_nonneg w)
  exact hw0 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg w)))

/-- The weak derivative of one shift of `u` times the kernel. -/
private theorem hasWeakLineDerivOn_kernel_smul (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) {δ : ℝ}
    (hδ : |δ| * L ≤ 1 / 2) {u : E → X} {D : Fin (finrank ℝ E) → E → X}
    (hu : LocallyIntegrableOn u W μ)
    (hD : ∀ j, HasWeakLineDerivOn μ W u (D j) (finBasis ℝ E j)) [CompleteSpace X] {y : E}
    (hy : ‖y‖ ≤ 1) :
    HasWeakLineDerivOn μ W (fun x => κ (δ, x, y) • u (shift h δ (x, y)))
      (fun x => kernelDeriv κ v (δ, x, y) • u (shift h δ (x, y)) +
        ∑ j, kernelCoord h κ v j (δ, x, y) • D j (shift h δ (x, y))) v := by
  have hκy : ContDiff ℝ (⊤ : ℕ∞) fun x => κ (δ, x, y) :=
    hκ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have hsh : ContDiff ℝ 1 fun x => shift h δ (x, y) :=
    contDiff_id.sub ((contDiff_const.mul (hh.of_le (by simp))).smul contDiff_const)
  have key := ((((finBasis ℝ E).hasWeakFDerivOn_sum_smulRight hu hD).comp_contDiffOn_diffeo
    (U := W) hsh.contDiffOn (fun x _ => det_fderiv_shift_ne_zero hh hL hδ x hy)
    fun x hx => shift_mem hL h0 hδ hx hy).hasWeakLineDerivOn v).contDiff_smul hκy
  refine key.congr_ae_deriv (.of_forall fun x => ?_)
  have hd : fderiv ℝ (fun x => κ (δ, x, y)) x v = fderiv ℝ κ (δ, x, y) (0, v, 0) := by
    have h1 : HasFDerivAt (fun x : E => (δ, x, y))
        ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod 0)) x :=
      (hasFDerivAt_const δ x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
    rw [fderiv_fun_comp x (hκ.differentiable (by simp) _) h1.differentiableAt, h1.fderiv]
    simp
  simp only [(hasFDerivAt_shift hh δ x y).fderiv, hd, kernelDeriv, kernelCoord,
    ContinuousLinearMap.comp_apply]
  rw [add_comm]
  simp [Finset.smul_sum, smul_smul]

/-- The weak derivative of an average is a sum of averages. -/
private theorem hasWeakLineDerivOn_shiftAverage (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hW : IsBounded (W : Set E)) (hp1 : 1 ≤ p) {δ : ℝ} (hδ : |δ| * L ≤ 1 / 2)
    {u : E → X} {D : Fin (finrank ℝ E) → E → X} (hu : MemLp u p (μ.restrict W))
    (hD : ∀ j, HasWeakLineDerivOn μ W u (D j) (finBasis ℝ E j))
    (hDp : ∀ j, MemLp (D j) p (μ.restrict W)) [CompleteSpace X] :
    HasWeakLineDerivOn μ W (shiftAverage μ h κ u δ)
      (shiftAverage μ h (kernelDeriv κ v) u δ +
        ∑ j, shiftAverage μ h (kernelCoord h κ v j) (D j) δ) v := by
  obtain ⟨_, _⟩ := isFiniteMeasure_shiftMeasure (μ := μ) hW
  have hint {κ' : ℝ × E × E → ℝ} (hκ' : ContDiff ℝ (⊤ : ℕ∞) κ') {w : E → X}
      (hw : MemLp w p (μ.restrict W)) :
      Integrable (fun z => κ' (δ, z) • w (shift h δ z)) (shiftMeasure μ W) :=
    (memLp_kernel_smul hL h0 hκ'.continuous hW hp1 hδ hw).integrable hp1
  have hint₁ := hint (contDiff_kernelDeriv (v := v) hκ) hu
  have hint₂ j := hint (contDiff_kernelCoord (v := v) hκ hh j) (hDp j)
  have hmono {f : E × E → X} (hf : Integrable f (shiftMeasure μ W)) (K : Set E)
      (hK : K ⊆ (W : Set E)) :
      Integrable f ((μ.restrict K).prod (μ.restrict (closedBall 0 1))) :=
    hf.mono_measure (Measure.prod_mono (Measure.restrict_mono hK le_rfl) le_rfl)
  have key := hasWeakLineDerivOn_integral_prod_left (v := v)
    (fun K hK _ => hmono (hint hκ hu) K hK)
    (fun K hK _ => hmono (hint₁.add (integrable_finsetSum Finset.univ fun j _ => hint₂ j)) K hK)
    <| by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      simpa only [Pi.add_apply, Finset.sum_apply] using
        hasWeakLineDerivOn_kernel_smul (v := v) hh hL h0 hκ hδ
          (IntegrableOn.locallyIntegrableOn (hu.integrable hp1)) hD (mem_closedBall_zero_iff.1 hy)
  refine key.congr_ae_deriv ?_
  filter_upwards [hint₁.prod_right_ae, ae_all_iff.2 fun j => (hint₂ j).prod_right_ae] with x hx hx'
  simp only [Pi.add_apply, Finset.sum_apply, shiftAverage]
  rw [integral_add hx (integrable_finsetSum _ fun j _ => hx' j),
    integral_finsetSum _ fun j _ => hx' j]

/-- The averages preserve `W^{k,p}`. -/
private theorem memWkp_shiftAverage {k : ℕ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hW : IsBounded (W : Set E)) (hp1 : 1 ≤ p) {δ : ℝ} (hδ : |δ| * L ≤ 1 / 2)
    {u : E → X} (hu : MemWkp k p W u μ) : MemWkp k p W (shiftAverage μ h κ u δ) μ := by
  have hc := hu.completeSpace
  obtain ⟨_, _⟩ := isFiniteMeasure_shiftMeasure (μ := μ) hW
  induction k generalizing u κ with
  | zero =>
    have hm := memLp_shiftAverage hL h0 hκ.continuous hW hp1 hδ hu.memLp
    refine memWkp_iff.2 ⟨hm, fun n hn v => ?_⟩
    obtain rfl := Nat.le_zero.1 hn
    exact ⟨_, hm, hasWeakIteratedLineDerivOn_self
      (IntegrableOn.locallyIntegrableOn (hm.integrable hp1)) v⟩
  | succ k ih =>
    refine memWkp_succ_iff_forall_hasWeakLineDerivOn.2
      ⟨memLp_shiftAverage hL h0 hκ.continuous hW hp1 hδ hu.memLp, fun e => ?_⟩
    choose D hD hDk using fun j =>
      (memWkp_succ_iff_forall_hasWeakLineDerivOn.1 hu).2 (finBasis ℝ E j)
    exact ⟨_, hasWeakLineDerivOn_shiftAverage hh hL h0 hκ hW hp1 hδ hu.memLp hD
      fun j => (hDk j).memLp, (ih (contDiff_kernelDeriv hκ) (hu.of_le k.le_succ)).add
        (memWkp_finsetSum _ fun j _ => ih (contDiff_kernelCoord hκ hh j) (hDk j))⟩

/-- The averages are continuous at `δ = 0` in `W^{k,p}`. -/
private theorem tendstoWkp_shiftAverage {k : ℕ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0) {H : ℝ} (hH : ∀ x, |h x| ≤ H)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hW : IsBounded (W : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {u : E → X} (hu : MemWkp k p W u μ) :
    TendstoWkp k p W (fun δ => shiftAverage μ h κ u δ) (shiftAverage μ h κ u 0) (𝓝 0) μ := by
  have hc := hu.completeSpace
  obtain ⟨_, _⟩ := isFiniteMeasure_shiftMeasure (μ := μ) hW
  have h0' : |(0 : ℝ)| * L ≤ 1 / 2 := by simp
  have hLp := tendsto_eLpNorm_shiftAverage_sub (μ := μ) hL h0 hH hκ.continuous hW hp1 hp hu.memLp
  induction k generalizing u κ with
  | zero =>
    refine tendstoWkp_zero_of_tendsto_eLpNorm ?_ hLp
    filter_upwards [eventually_abs_mul_le L] with δ hδ
    exact IntegrableOn.locallyIntegrableOn <|
      ((memLp_shiftAverage hL h0 hκ.continuous hW hp1 hδ.1 hu.memLp).sub
        (memLp_shiftAverage hL h0 hκ.continuous hW hp1 h0' hu.memLp)).integrable hp1
  | succ k ih =>
    refine tendstoWkp_succ hLp fun e => ?_
    choose D hD hDk using fun j =>
      (memWkp_succ_iff_forall_hasWeakLineDerivOn.1 hu).2 (finBasis ℝ E j)
    have hDp j := (hDk j).memLp
    have hd := contDiff_kernelDeriv (v := e) hκ
    have hco j := contDiff_kernelCoord (v := e) hκ hh j
    refine ⟨_, _, ?_, hasWeakLineDerivOn_shiftAverage hh hL h0 hκ hW hp1 h0' hu.memLp hD hDp,
      (ih hd (hu.of_le k.le_succ) (tendsto_eLpNorm_shiftAverage_sub hL h0 hH hd.continuous hW
        hp1 hp hu.memLp)).add (TendstoWkp.sum _ fun j _ => ih (hco j) (hDk j)
          (tendsto_eLpNorm_shiftAverage_sub hL h0 hH (hco j).continuous hW hp1 hp (hDp j)))⟩
    filter_upwards [eventually_abs_mul_le L] with δ hδ
    exact hasWeakLineDerivOn_shiftAverage hh hL h0 hκ hW hp1 hδ.1 hu.memLp hD hDp

end Derivative

/-! ### The mollification -/

section Mollification

variable {ζ r : E → ℝ} {u w : E → X} {x : E}

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The defining formula of the mollification of variable radius. -/
theorem variableMollification_apply (ζ r : E → ℝ) (u : E → X) (μ : Measure E) (x : E) :
    variableMollification ζ r u μ x = ∫ y, ζ y • u (x - r x • y) ∂μ := by
  rw [variableMollification]

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **Where the radius vanishes the function is unchanged**, for a profile of integral one and a
function with values in a Banach space. -/
theorem variableMollification_eq_self [CompleteSpace X] (hζ : ∫ y, ζ y ∂μ = 1) (hr : r x = 0) :
    variableMollification ζ r u μ x = u x := by
  simp [variableMollification_apply, hr, integral_smul_const, hζ]

/-- **Where the radius does not vanish** the mollification is the average of `u` against the
rescaled profile `y ↦ |r x|⁻ᵈ ζ ((x - y) / r x)`. -/
theorem variableMollification_eq_integral_smul (hr : r x ≠ 0) :
    variableMollification ζ r u μ x =
      ∫ y, ((|r x| ^ finrank ℝ E)⁻¹ * ζ ((r x)⁻¹ • (x - y))) • u y ∂μ := by
  have h1 := Measure.integral_comp_smul μ (fun y => ζ ((r x)⁻¹ • y) • u (x - y)) (r x)
  simp only [inv_smul_smul₀ hr] at h1
  rw [variableMollification_apply, h1, ← integral_sub_left_eq_self _ μ x]
  simp only [sub_sub_cancel, mul_smul, integral_smul, abs_inv, abs_pow]

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **Locality.** For a profile supported in the closed unit ball, the mollification at `x` depends
only on the values of the function on `closedBall x |r x|`. -/
theorem variableMollification_congr (hζs : ∀ y, 1 < ‖y‖ → ζ y = 0)
    (h : EqOn u w (closedBall x |r x|)) :
    variableMollification ζ r u μ x = variableMollification ζ r w μ x := by
  rw [variableMollification_apply, variableMollification_apply]
  refine integral_congr_ae (.of_forall fun y => ?_)
  rcases lt_or_ge 1 ‖y‖ with hy | hy
  · simp [hζs y hy]
  · have hmem : x - r x • y ∈ closedBall x |r x| := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hy
    simp only [h hmem]

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The mollification of a constant function with values in a Banach space is the constant times the
integral of the profile. -/
theorem variableMollification_const [CompleteSpace X] (ζ r : E → ℝ) (c : X) (μ : Measure E)
    (x : E) : variableMollification ζ r (fun _ => c) μ x = (∫ y, ζ y ∂μ) • c := by
  rw [variableMollification_apply, integral_smul_const]

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The mollification of variable radius is additive in the function. -/
theorem variableMollification_add (hu : Integrable (fun y => ζ y • u (x - r x • y)) μ)
    (hw : Integrable (fun y => ζ y • w (x - r x • y)) μ) :
    variableMollification ζ r (u + w) μ x =
      variableMollification ζ r u μ x + variableMollification ζ r w μ x := by
  simp only [variableMollification_apply, Pi.add_apply, smul_add]
  exact integral_add hu hw

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The mollification of variable radius is compatible with subtraction of functions. -/
theorem variableMollification_sub (hu : Integrable (fun y => ζ y • u (x - r x • y)) μ)
    (hw : Integrable (fun y => ζ y • w (x - r x • y)) μ) :
    variableMollification ζ r (u - w) μ x =
      variableMollification ζ r u μ x - variableMollification ζ r w μ x := by
  simp only [variableMollification_apply, Pi.sub_apply, smul_sub]
  exact integral_sub hu hw

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The mollification of variable radius is homogeneous in the function. -/
theorem variableMollification_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 X]
    [NormSMulClass 𝕜 X] [SMulCommClass ℝ 𝕜 X] (c : 𝕜) (ζ r : E → ℝ) (u : E → X) (μ : Measure E)
    (x : E) : variableMollification ζ r (c • u) μ x = c • variableMollification ζ r u μ x := by
  simp only [variableMollification_apply, Pi.smul_apply, smul_comm _ c]
  exact integral_smul c _

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The mollification of variable radius commutes with continuous linear maps of the fibres. -/
theorem variableMollification_clm_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace X] [CompleteSpace Y] (A : X →L[ℝ] Y)
    (hu : Integrable (fun y => ζ y • u (x - r x • y)) μ) :
    variableMollification ζ r (fun z => A (u z)) μ x = A (variableMollification ζ r u μ x) := by
  simp only [variableMollification_apply, ← map_smul]
  exact A.integral_comp_comm hu

/-- Smoothness of the mollification for a function that is locally integrable on the whole space. -/
private theorem contDiffOn_variableMollification_of_locallyIntegrable {n : ℕ∞} {S : Set E}
    (hS : IsOpen S) (hu : LocallyIntegrable u μ) (hζ : ContDiff ℝ n ζ)
    (hζs : ∀ y, 1 < ‖y‖ → ζ y = 0)
    (hr : ContDiffOn ℝ n r S) (hr0 : ∀ x ∈ S, r x ≠ 0) :
    ContDiffOn ℝ n (variableMollification ζ r u μ) S := by
  intro x hx
  -- Near `x` the radius is bounded.
  set R := |r x| + 1
  obtain ⟨T, hTS, hT, hxT⟩ : ∃ T ⊆ S, IsOpen T ∧ x ∈ T ∧ ∀ z ∈ T, |r z| < R := by
    have hc : ∀ᶠ z in 𝓝 x, |r z| < R :=
      ((hr.continuousOn.continuousAt (hS.mem_nhds hx)).abs).eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨T, hT, hTo, hxT⟩ := _root_.mem_nhds_iff.1 (hc.and (hS.mem_nhds hx))
    exact ⟨T, fun z hz => (hT hz).2, hTo, hxT, fun z hz => (hT hz).1⟩
  have hr' := hr.mono hTS
  have key := contDiffOn_convolution_left_with_param_comp (μ := μ)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] X →L[ℝ] X) (s := T) (n := n)
    (v := fun z => z) contDiffOn_id (f := u)
    (g := fun z y => (|r z| ^ finrank ℝ E)⁻¹ * ζ ((r z)⁻¹ • y)) (k := closedBall 0 R) hT
    (isCompact_closedBall 0 R) (fun z y hz hy => ?_) hu ?_
  · refine ((key.congr fun z hz => ?_).contDiffAt (hT.mem_nhds hxT.1)).contDiffWithinAt
    rw [variableMollification_eq_integral_smul (hr0 z (hTS hz)),
      ← integral_sub_left_eq_self _ μ z, convolution_def]
    simp
  · have hrz := hr0 z (hTS hz)
    rw [hζs, mul_zero]
    rw [mem_closedBall_zero_iff, not_le] at hy
    rw [norm_smul, norm_inv, Real.norm_eq_abs, ← div_eq_inv_mul, one_lt_div (abs_pos.2 hrz)]
    exact (hxT.2 z hz).trans hy
  · have h1 : ContDiffOn ℝ n (fun q : E × E => r q.1) (T ×ˢ univ) :=
      hr'.comp contDiffOn_fst fun q hq => hq.1
    have h2 : ∀ q ∈ T ×ˢ (univ : Set E), r q.1 ≠ 0 := fun q hq => hr0 _ (hTS hq.1)
    exact (((h1.abs h2).pow _).inv fun q hq => pow_ne_zero _ (abs_ne_zero.2 (h2 q hq))).mul
      (hζ.comp_contDiffOn ((h1.inv h2).smul contDiffOn_snd))

/-- **The mollification is smooth where the radius does not vanish.** Let the profile `ζ` be `C^n`
with support in the closed unit ball, and let the radius `r` be `C^n` on an open set `S` on which it
has no zeros. If `u` is locally integrable on an open set `V` that contains the balls
`closedBall x |r x|` with centre `x ∈ S`, then the mollification of variable radius is `C^n` on `S`.
Nothing is assumed about `u` off `V`. -/
theorem contDiffOn_variableMollification {n : ℕ∞} {S V : Set E} (hS : IsOpen S) (hV : IsOpen V)
    (hu : LocallyIntegrableOn u V μ) (hζ : ContDiff ℝ n ζ) (hζs : ∀ y, 1 < ‖y‖ → ζ y = 0)
    (hr : ContDiffOn ℝ n r S) (hr0 : ∀ x ∈ S, r x ≠ 0) (hrV : ∀ x ∈ S, closedBall x |r x| ⊆ V) :
    ContDiffOn ℝ n (variableMollification ζ r u μ) S := by
  intro x hx
  -- Near `x` only the values of `u` on one compact ball `B ⊆ V` matter.
  obtain ⟨ρ, hρ, hρV⟩ := (isCompact_closedBall x |r x|).exists_cthickening_subset_open hV (hrV x hx)
  rw [cthickening_closedBall hρ.le (abs_nonneg _)] at hρV
  set B := closedBall x (ρ + |r x|)
  have hc : ∀ᶠ z in 𝓝 x, |r z| + dist z x < ρ + |r x| := by
    have hcont : ContinuousAt (fun z => |r z| + dist z x) x :=
      (hr.continuousOn.continuousAt (hS.mem_nhds hx)).abs.add (by fun_prop)
    exact hcont.eventually (gt_mem_nhds (by simpa using hρ))
  obtain ⟨T, hT, hTo, hxT⟩ := _root_.mem_nhds_iff.1 (hc.and (hS.mem_nhds hx))
  have hTS : T ⊆ S := fun z hz => (hT hz).2
  have hB : Integrable (B.indicator u) μ := (integrable_indicator_iff measurableSet_closedBall).2
    (hu.integrableOn_compact_subset hρV (isCompact_closedBall _ _))
  refine (((contDiffOn_variableMollification_of_locallyIntegrable hTo hB.locallyIntegrable hζ hζs
    (hr.mono hTS) fun z hz => hr0 z (hTS hz)).congr fun z hz => ?_).contDiffAt
      (hTo.mem_nhds hxT)).contDiffWithinAt
  exact variableMollification_congr hζs fun y hy =>
    (indicator_of_mem (closedBall_subset_closedBall' (hT hz).1.le hy) u).symm

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The mollification of variable radius `δ h` is an average of shifts. -/
private theorem variableMollification_smul_eq_shiftAverage (hζs : ∀ y, 1 < ‖y‖ → ζ y = 0) (δ : ℝ) :
    variableMollification ζ (δ • h) u μ = shiftAverage μ h (fun q => ζ q.2.2) u δ :=
  funext fun x => by
    rw [variableMollification_apply]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hζs y (by simpa using hy), zero_smul]).symm

/-- **Mollifications of variable radius preserve `W^{k,p}`.** Let `W` be a bounded open set, let `h`
be a smooth function with Lipschitz constant `L` that vanishes off `W`, and let `ζ` be a smooth
profile with support in the closed unit ball. For `u ∈ W^{k,p}(W; X)`, `1 ≤ p`, and
`|δ| L ≤ 1 / 2` the mollification of `u` with the variable radius `δ h` lies in `W^{k,p}(W; X)`. No
integrability of `u` off `W` is needed. -/
theorem MemWkp.variableMollification {k : ℕ} (hu : MemWkp k p W u μ) (hp1 : 1 ≤ p)
    (hW : IsBounded (W : Set E)) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζs : ∀ y, 1 < ‖y‖ → ζ y = 0)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hL : LipschitzWith L h) (h0 : ∀ x ∉ W, h x = 0) {δ : ℝ}
    (hδ : |δ| * L ≤ 1 / 2) : MemWkp k p W (variableMollification ζ (δ • h) u μ) μ := by
  rw [variableMollification_smul_eq_shiftAverage hζs]
  exact memWkp_shiftAverage hh hL h0 (hζ.comp (contDiff_snd.comp contDiff_snd)) hW hp1 hδ hu

/-- **Mollifications of variable radius converge in `W^{k,p}`.** Let `W` be a bounded open set, let
`h` be a smooth function that vanishes off `W`, and let `ζ` be a smooth profile with support in the
closed unit ball and integral one. For `u ∈ W^{k,p}(W; X)` with `1 ≤ p < ∞`, the mollifications of
`u` with the variable radius `δ h` converge to `u` in `W^{k,p}(W; X)` as `δ → 0`. The radius may
have zeros in `W`. -/
theorem MemWkp.tendstoWkp_variableMollification {k : ℕ} (hu : MemWkp k p W u μ)
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hW : IsBounded (W : Set E)) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζs : ∀ y, 1 < ‖y‖ → ζ y = 0) (hζ1 : ∫ y, ζ y ∂μ = 1) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (h0 : ∀ x ∉ W, h x = 0) :
    TendstoWkp k p W (fun δ : ℝ => TauCeti.variableMollification ζ (δ • h) u μ) u (𝓝 0) μ := by
  have := hu.completeSpace
  have hhc : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact
    hW.isCompact_closure fun x hx => subset_closure (by_contra fun hxW => hx (h0 x hxW))
  obtain ⟨L, hL⟩ := hh.lipschitzWith_of_hasCompactSupport hhc (by simp)
  obtain ⟨H, hH⟩ := hh.continuous.bounded_above_of_compact_support hhc
  have heq0 : shiftAverage μ h (fun q => ζ q.2.2) u 0 = u := by
    rw [← variableMollification_smul_eq_shiftAverage hζs]
    exact funext fun x => variableMollification_eq_self hζ1 (by simp)
  have hκ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × E × E => ζ q.2.2 :=
    hζ.comp (contDiff_snd.comp contDiff_snd)
  simpa only [variableMollification_smul_eq_shiftAverage hζs, heq0] using
    tendstoWkp_shiftAverage hh hL h0 hH hκ hW hp1 hp hu

end Mollification

end TauCeti
