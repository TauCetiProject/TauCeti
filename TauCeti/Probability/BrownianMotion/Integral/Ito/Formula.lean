/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.BrownianMotion.Integral.Ito.RiemannSum
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.BrownianMotion.Taylor.Basic
import TauCeti.Probability.BrownianMotion.WeightedQuadraticVariation.Limit
import TauCeti.Probability.Process.ContinuousAE

/-!
# Itô's formula for Brownian motion

For a `C²` function `f : ℝ → ℝ` and a pre-Brownian motion `W` relative to a filtration with
almost surely continuous paths, every Itô integral `I` of `f' (W)` against `W` satisfies, almost
surely and simultaneously for all times `t`,

`f (W t) = f 0 + I t + 1/2 ∫_(0,t] f'' (W s) ds`

(`TauCeti.Probability.IsItoIntegral.ito_formula`). If `f' (W)` is predictable, such an integral
exists, is strongly progressive and is a local martingale on the raw filtration
(`TauCeti.Probability.IsFilteredPreBrownianReal.exists_isItoIntegral_ito_formula`). No growth
bound or moment assumption on `f` or its derivatives, and no usual conditions on the filtration,
are needed. For `f x = x²` this reads `W t ^ 2 = 2 ∫_0^t W dW + t`.

For a second primitive the formula expresses the time integral `∫_(0,t] f (W s) ds` of a continuous
function `f` through the stochastic integral of a primitive of `f`
(`TauCeti.Probability.IsItoIntegral.ae_integral_comp_eq`). If this primitive is bounded, it follows
that the time integral has a second moment of order `t`
(`TauCeti.Probability.IsFilteredPreBrownianReal.lintegral_eNorm_integral_comp_sq_le`).

At a fixed time the proof splits the increment of `f (W)` over the uniform grids of `[0, t]` by
second-order Taylor expansion. The Taylor remainder vanishes in probability
(`ProbabilityTheory.IsBrownianReal.tendstoInMeasure_sub_sum_taylor_two`), the left-point sums of
`f' (W)` converge in probability to `I t`
(`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_mul_sub`), and the sums of `f'' (W)`
against squared increments converge in probability to the time integral of `f'' (W)`
(`TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_sum_comp_mul_sq_sub`). Both
sides have almost surely continuous paths, so equality at each fixed time gives equality at all
times outside one null set.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open Finset hiding Iic mem_Iic
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W I : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ}

namespace IsItoIntegral

/-- Itô's formula at a fixed time, with the initial value `f (W 0)`. -/
private theorem ito_formula_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hf : ContDiff ℝ 2 f)
    (hI : IsItoIntegral ℱ P W (fun s ω ↦ deriv f (W s ω)) I) (t : ℝ≥0) :
    (fun ω ↦ f (W t ω)) =ᵐ[P] fun ω ↦
      f (W 0 ω) + I t ω + 1 / 2 * ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv one_le_two
  have hf'' : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  have h2 : iteratedDeriv 2 f = deriv (deriv f) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  -- The uniform grids of `[0, t]` with `k + 1` steps.
  let grid (k j : ℕ) : ℝ≥0 := j / (k + 1) * t
  have hgrid (k : ℕ) : MonotoneOn (grid k) (Iic (k + 1)) := fun i _ j _ hij ↦ by
    dsimp only [grid]
    gcongr
  have hzero (k : ℕ) : grid k 0 = 0 := by simp [grid]
  have hlast (k : ℕ) : grid k (k + 1) = t := by
    simp only [grid, Nat.cast_add, Nat.cast_one]
    rw [div_self (by positivity), one_mul]
  let δ (k : ℕ) : ℝ := t * (1 / ((k : ℝ) + 1))
  have hmesh (k j : ℕ) (_ : j < k + 1) : (grid k (j + 1) : ℝ) - grid k j ≤ δ k := by
    simp only [grid, δ, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add,
      NNReal.coe_one, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by field_simp; ring)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
  -- Second-order Taylor expansion along the grids.
  have hT := IsBrownianReal.tendstoInMeasure_sub_sum_taylor_two ⟨hW.toIsPreBrownianReal, hcont⟩ hf
    (l := atTop) (N := fun k ↦ k + 1) (grid := grid) (a := 0) (b := t)
    (.of_forall hgrid) (.of_forall hzero) (.of_forall hlast) (.of_forall hmesh) hδ
  -- The first-order sums converge to the Itô integral.
  have hL := hI.tendstoInMeasure_sum_mul_sub hW hgrid hzero hlast hmesh hδ
    (hcont.mono fun ω hω s _ ↦ (hf'.comp hω).continuousWithinAt)
    (hcont.mono fun ω hω ↦ isCompact_Icc.bddAbove_image (hf'.comp hω).norm.continuousOn)
  -- The second-order sums converge to the time integral.
  have hQ := hW.tendstoInMeasure_sum_comp_mul_sq_sub hcont hf'' (fun k ↦ hgrid k) hzero hlast
    hmesh hδ
  have hsum := (hT.add hL).add (hQ.const_smul (1 / 2 : ℝ))
  have hconst : TendstoInMeasure P (fun (_ : ℕ) ω ↦ f (W t ω) - f (W 0 ω)) atTop
      (fun ω ↦ (0 + I t ω) + (1 / 2 : ℝ) • ∫ u in (0 : ℝ)..t,
        iteratedDeriv 2 f (W u.toNNReal ω)) := by
    refine hsum.congr_left fun k ↦ ae_of_all _ fun ω ↦ ?_
    simp only [h2, smul_eq_mul]
    ring
  filter_upwards [tendstoInMeasure_ae_unique (tendstoInMeasure_const _) hconst] with ω hω
  rw [integral_timeMeasure]
  simp only [zero_add, smul_eq_mul] at hω
  linarith

/-- **Itô's formula for Brownian motion.** Let `W` be a pre-Brownian motion relative to the
filtration with almost surely continuous paths and let `f` be `C²`. Every Itô integral `I` of
`f' (W)` against `W` satisfies, outside one null set and simultaneously for all times `t`,
`f (W t) = f 0 + I t + 1/2 ∫_(0,t] f'' (W s) ds`. No growth or moment condition on `f` is
needed. -/
theorem ito_formula (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hf : ContDiff ℝ 2 f)
    (hI : IsItoIntegral ℱ P W (fun s ω ↦ deriv f (W s ω)) I) :
    ∀ᵐ ω ∂P, ∀ t, f (W t ω) = f 0 + I t ω +
      1 / 2 * ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t := by
  have hf'' : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  have hindist := TauCeti.indist_of_forall_ae_eq (X := fun t ω ↦ f (W t ω))
    (X' := fun t ω ↦ f (W 0 ω) + I t ω + 1 / 2 * ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t)
    (hcont.mono fun ω hω ↦ hf.continuous.comp hω) ?_ (ito_formula_ae_eq hW hcont hf hI)
  · filter_upwards [hindist, hW.eval_zero_ae_eq_zero] with ω hω h0 t
    simpa only [h0] using hω t
  -- The time integral is continuous in its horizon along every continuous path.
  filter_upwards [hcont, hI.ae_continuous] with ω hω hIω
  have hc : Continuous fun t : ℝ≥0 ↦ ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t :=
    continuous_integral_timeMeasure fun T ↦
      memLp_one_iff_integrable.1 ((hf''.comp hω).memLp_timeMeasure 1 T)
  exact (continuous_const.add hIω).add (continuous_const.mul hc)

/-- **Itô's formula for a second primitive.** Along a pre-Brownian motion `W` with almost surely
continuous paths, the time integral of `f (W)` for a continuous `f` is expressed by an Itô integral
of a primitive of `f`. -/
theorem ae_integral_comp_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hf : Continuous f) (c : ℝ)
    (hI : IsItoIntegral ℱ P W (fun s ω ↦ ∫ y in c..W s ω, f y) I) :
    ∀ᵐ ω ∂P, ∀ t, ∫ s, f (W s ω) ∂timeMeasure t =
      2 * ((∫ x in (0 : ℝ)..W t ω, ∫ y in c..x, f y) - I t ω) := by
  let G : ℝ → ℝ := fun x ↦ ∫ y in c..x, f y
  let F : ℝ → ℝ := fun x ↦ ∫ z in (0 : ℝ)..x, G z
  have hG : Continuous G := intervalIntegral.continuous_primitive hf.intervalIntegrable c
  have hG' : deriv G = f := funext fun x ↦ hf.deriv_integral f c x
  have hF' : deriv F = G := funext fun x ↦ hG.deriv_integral G 0 x
  have hF : ContDiff ℝ 2 F := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hG.integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt, by simp, ?_⟩
    rw [hF', contDiff_one_iff_deriv, hG']
    exact ⟨fun x ↦ (hf.integral_hasStrictDerivAt c x).hasDerivAt.differentiableAt, hf⟩
  have hF2 : iteratedDeriv 2 F = f := by rw [iteratedDeriv_succ, iteratedDeriv_one, hF', hG']
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  filter_upwards [ito_formula hW hcont hF (I := I) (by simpa only [hF'] using hI)] with ω hω t
  have h := hω t
  rw [hF2, hF0] at h
  linarith

end IsItoIntegral

/-- The elementary bound `(2 (F - y)) ^ 2 ≤ 8 K ^ 2 w ^ 2 + 8 y ^ 2` for `|F| ≤ K |w|`, in extended
nonnegative reals. -/
private theorem eNorm_two_mul_sub_sq_le {F K w : ℝ} (hF : |F| ≤ K * |w|) (y : ℝ) :
    ‖2 * (F - y)‖ₑ ^ 2 ≤ ENNReal.ofReal (8 * K ^ 2) * ‖w‖ₑ ^ 2 + ENNReal.ofReal 8 * ‖y‖ₑ ^ 2 := by
  have hF2 : F ^ 2 ≤ K ^ 2 * w ^ 2 := by
    simpa only [mul_pow, sq_abs] using sq_le_sq' (abs_le.1 hF).1 (abs_le.1 hF).2
  simp only [Real.enorm_sq_eq_ofReal_sq]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (F + y)])

/-- **Second moment of a time integral.** Let `W` be a pre-Brownian motion relative to the
filtration, with almost surely continuous paths, and let `f` be continuous with a primitive bounded
by `K`. Then the second moment of `∫_(0,T] f (W s) ds` is at most `16 K ^ 2 T`. -/
theorem IsFilteredPreBrownianReal.lintegral_eNorm_integral_comp_sq_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hf : Continuous f) (c : ℝ) {K : ℝ} (hK : ∀ x, |∫ y in c..x, f y| ≤ K) (T : ℝ≥0) :
    ∫⁻ ω, ‖∫ s, f (W s ω) ∂timeMeasure T‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (16 * K ^ 2 * T) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  -- The time integral depends only on the path, so `W` may be taken predictable.
  obtain ⟨V, hp, hVB, hV, hVW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_indist hcont
  obtain ⟨I, hI, -⟩ := (hp.brownianIntegrable_comp (P := P)
    (intervalIntegral.continuous_primitive hf.intervalIntegrable c).measurable
    hK).exists_isItoIntegral hV
  have hVV := (IsItoIntegral.one hVB.cont hV.eval_zero_ae_eq_zero).lintegral_eNorm_sq_le_of_bound hV
    (t := T) (C := 1) (ae_of_all _ fun _ ↦ by simp)
  have hII := hI.lintegral_eNorm_sq_le_of_bound hV (t := T) (ae_of_all _ fun _ ↦ hK _)
  have hpt : ∀ᵐ ω ∂P, ‖∫ s, f (W s ω) ∂timeMeasure T‖ₑ ^ 2 ≤
      ENNReal.ofReal (8 * K ^ 2) * ‖V T ω‖ₑ ^ 2 + ENNReal.ofReal 8 * ‖I T ω‖ₑ ^ 2 := by
    filter_upwards [hI.ae_integral_comp_eq hV hVB.cont hf c, hVW] with ω hω hωW
    simp only [← hωW]
    rw [hω T]
    refine eNorm_two_mul_sub_sq_le ?_ _
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := V T ω)
      (fun x _ ↦ (Real.norm_eq_abs _).trans_le (hK x))
  calc ∫⁻ ω, ‖∫ s, f (W s ω) ∂timeMeasure T‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (8 * K ^ 2) * ‖V T ω‖ₑ ^ 2 +
          ENNReal.ofReal 8 * ‖I T ω‖ₑ ^ 2) ∂P := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (8 * K ^ 2) * ∫⁻ ω, ‖V T ω‖ₑ ^ 2 ∂P +
          ENNReal.ofReal 8 * ∫⁻ ω, ‖I T ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_left' (((hV.adapted.measurable (i := T)).eNorm.pow_const 2).const_mul
          _).aemeasurable, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (8 * K ^ 2) * ENNReal.ofReal (1 ^ 2 * T) +
          ENNReal.ofReal 8 * ENNReal.ofReal (K ^ 2 * T) := by gcongr
    _ = ENNReal.ofReal (16 * K ^ 2 * T) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **Existence form of Itô's formula for Brownian motion.** Let `W` be a pre-Brownian motion
relative to the filtration with almost surely continuous paths, and let `f` be `C²` with
`f' (W)` predictable. Then `f' (W)` has a strongly progressive Itô integral `I` against `W`
which is a local martingale on the raw filtration, and outside one null set, for all times `t`,
`f (W t) = f 0 + I t + 1/2 ∫_(0,t] f'' (W s) ds`. -/
theorem IsFilteredPreBrownianReal.exists_isItoIntegral_ito_formula
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hf : ContDiff ℝ 2 f) (hpred : IsStronglyPredictable ℱ fun s ω ↦ deriv f (W s ω)) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P W (fun s ω ↦ deriv f (W s ω)) I ∧
      IsStronglyProgressive ℱ I ∧ Locally (fun X ↦ Martingale X ℱ P) ℱ I P ∧
      ∀ᵐ ω ∂P, ∀ t, f (W t ω) = f 0 + I t ω +
        1 / 2 * ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t := by
  have hloc : LocallyBrownianIntegrable ℱ P fun s ω ↦ deriv f (W s ω) :=
    ⟨hpred, hcont.mono fun ω hω T ↦ by
      simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, timeMeasure_def] using
        Continuous.memLp_timeMeasure (f := fun t ↦ deriv f (W t ω))
          ((hf.continuous_deriv one_le_two).comp hω) 2 T⟩
  obtain ⟨I, hI, hprog, hmart⟩ := hloc.exists_isItoIntegral hW
  exact ⟨I, hI, hprog, hmart, hI.ito_formula hW hcont hf⟩

end TauCeti.Probability
