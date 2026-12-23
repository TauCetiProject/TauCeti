/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Analytic.ConvergenceRadius

/-!
# Integrating an analytic function over a family of contractions

Let `f` have the power series `p` on the ball of radius `r` about `c`, and let `L t` be an
almost everywhere strongly measurable family of continuous linear maps, of norm at most one for
almost every `t` between `a` and `b`. Then `z ↦ ∫ t in a..b, f (c + L t (z - c))` has a power
series on the same ball, whose `n`-th coefficient is the integral of `p n` precomposed with `L t`
in every slot (`HasFPowerSeriesOnBall.intervalIntegral_comp`). For local analyticity at `c` only,
a uniform bound on the operator norms of the maps suffices
(`AnalyticAt.intervalIntegral_comp` and its weighted version): rescaling by a field scalar reduces
to the contraction case.

If the integral is weighted by an interval-integrable real function `g`, the corresponding
power series simply integrates the precomposed coefficients with the same weight
(`HasFPowerSeriesOnBall.intervalIntegral_smul_comp`). In particular this weighted integral is
analytic at the centre (`AnalyticAt.intervalIntegral_smul_comp`). This includes integration with
the weight `t ^ n` appearing in the holomorphic Poincaré homotopy. The weighted homogeneous
integration argument is adapted from the HodgeConjecture project, in
`HodgeConjecture/Lemmas/Analysis/Calculus/DifferentialForm/HolomorphicPoincare.lean`
(<https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713/HodgeConjecture/Lemmas/Analysis/Calculus/DifferentialForm/HolomorphicPoincare.lean>).

The scalar field `𝕜` may be any nontrivially normed field. The target space has normed-space
structures over `𝕜` and `ℝ` with commuting scalar actions; `𝕜` need not be an algebra over `ℝ`.
For `AnalyticAt.intervalIntegral_comp` neither completeness nor the commutation is assumed: the
actions commute automatically, and in a non-complete space the integral is zero.

The typical use is the integral form of Hadamard's lemma: if `G (x, y)` vanishes on `y = y₀`, then
`G (x, y) = (y - y₀) • ∫ t in 0..1, ∂G/∂y (x, y₀ + t (y - y₀))`, and this lemma, applied with
`L t (x, y) = (x, t y)`, shows that the quotient is again analytic.
-/

public section

open Set MeasureTheory intervalIntegral
open scoped ENNReal NNReal Interval

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [SMulCommClass 𝕜 ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem intervalIntegral_smul_comp_coefficients
    (p : FormalMultilinearSeries 𝕜 E F)
    {L : ℝ → E →L[𝕜] E} {a b : ℝ} (hL : AEStronglyMeasurable L (volume.restrict (Ι a b)))
    (hL1 : ∀ᵐ t, t ∈ Ι a b → ‖L t‖ ≤ 1) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    (∀ n : ℕ, IntervalIntegrable
      (fun t ↦ g t • (p n).compContinuousLinearMap fun _ ↦ L t) volume a b) ∧
    p.radius ≤ FormalMultilinearSeries.radius
      (fun n ↦ ∫ t in a..b, g t • (p n).compContinuousLinearMap fun _ ↦ L t) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun t ↦ g t • (p n).compContinuousLinearMap fun _ ↦ L t) (volume.restrict (Ι a b)) := by
    have := ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear 𝕜
      (fun _ : Fin n ↦ E) (fun _ ↦ E) F).cont.comp (continuous_pi fun _ ↦ continuous_id)).clm_apply
        (continuous_const (y := p n))
    exact hg.def'.aestronglyMeasurable.smul (by simpa using this.comp_aestronglyMeasurable hL)
  have hbound (n : ℕ) : ∀ᵐ t, t ∈ Ι a b →
      ‖g t • (p n).compContinuousLinearMap fun _ ↦ L t‖ ≤ ‖g t‖ * ‖p n‖ :=
    hL1.mono fun t ht hmem ↦ by
      rw [norm_smul]
      gcongr
      exact (p.norm_compContinuousLinearMap_le (L t) n).trans <|
        mul_le_of_le_one_right (norm_nonneg _) <| pow_le_one₀ (norm_nonneg _) (ht hmem)
  have hint (n : ℕ) : IntervalIntegrable
      (fun t ↦ g t • (p n).compContinuousLinearMap fun _ ↦ L t) volume a b :=
    (hg.norm.mul_const ‖p n‖).mono_fun (hmeas n) <|
      (ae_restrict_iff' measurableSet_uIoc).2 <| (hbound n).mono fun t ht hmem ↦ by
        simpa using ht hmem
  have hradius : p.radius ≤ FormalMultilinearSeries.radius
      fun n ↦ ∫ t in a..b, g t • (p n).compContinuousLinearMap fun _ ↦ L t := by
    have h := FormalMultilinearSeries.div_le_radius_of_isBigO
      (p := p) (q := fun n ↦ ∫ t in a..b, g t • (p n).compContinuousLinearMap fun _ ↦ L t)
      (c := 1) (Asymptotics.IsBigO.of_bound (|∫ t in a..b, ‖g t‖|)
        (Filter.Eventually.of_forall fun n ↦ by
          simpa only [NNReal.coe_one, one_pow, one_mul, norm_norm,
            intervalIntegral.integral_mul_const, abs_mul, abs_norm] using
            norm_integral_le_abs_of_norm_le ((ae_restrict_iff' measurableSet_uIoc).2 (hbound n))
              (hg.norm.mul_const ‖p n‖)))
    simpa only [ENNReal.coe_one, div_one] using h
  exact ⟨hint, hradius⟩

/-- Let `f` have power series `p` on the ball of radius `r` about `c`. If `g` is interval
integrable and `L t` is almost everywhere strongly measurable with norm at most one almost
everywhere between `a` and `b`, then the weighted integral of `f (c + L t (z - c))` has a power
series on the same ball. Its `n`-th coefficient is the interval integral of `g t • p n`
precomposed with `L t` in every slot, namely
`∫ t in a..b, g t • (p n).compContinuousLinearMap (fun _ ↦ L t)`. -/
theorem HasFPowerSeriesOnBall.intervalIntegral_smul_comp {f : E → F}
    {p : FormalMultilinearSeries 𝕜 E F} {c : E} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p c r)
    {L : ℝ → E →L[𝕜] E} {a b : ℝ} (hL : AEStronglyMeasurable L (volume.restrict (Ι a b)))
    (hL1 : ∀ᵐ t, t ∈ Ι a b → ‖L t‖ ≤ 1) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    HasFPowerSeriesOnBall (fun z ↦ ∫ t in a..b, g t • f (c + L t (z - c)))
      (fun n ↦ ∫ t in a..b, g t • (p n).compContinuousLinearMap fun _ ↦ L t) c r := by
  obtain ⟨hint, hradius⟩ := intervalIntegral_smul_comp_coefficients p hL hL1 hg
  refine ⟨hf.r_le.trans hradius, hf.r_pos, fun {y} hy ↦ ?_⟩
  simp only [add_sub_cancel_left]
  have hy' : (‖y‖₊ : ℝ≥0∞) < p.radius := by
    simpa [edist_zero_right, eNorm_eq_nnNorm] using lt_of_lt_of_le hy hf.r_le
  have happly (n : ℕ) : (∫ t in a..b, g t • (p n).compContinuousLinearMap fun _ ↦ L t)
      (fun _ ↦ y) = ∫ t in a..b, g t • p n (fun _ ↦ L t y) := by
    let ev : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) F →L[ℝ] F :=
      (ContinuousMultilinearMap.applyAddHom (fun _ ↦ y)).toRealLinearMap
        (continuous_eval_const _)
    simpa [ev, AddMonoidHom.coe_toRealLinearMap, ContinuousMultilinearMap.applyAddHom] using
      (ev.intervalIntegral_comp_comm (hint n)).symm
  simp only [happly]
  have hLy : ∀ᵐ t, t ∈ Ι a b → ‖L t y‖ ≤ ‖y‖ := hL1.mono fun t ht hmem ↦
    ((L t).le_of_opNorm_le (ht hmem) y).trans (by simp)
  refine hasSum_integral_of_dominated_convergence
    (F := fun n t ↦ g t • p n (fun _ ↦ L t y))
    (f := fun t ↦ g t • f (c + L t y))
    (fun n t ↦ ‖g t‖ * (‖p n‖ * ‖y‖ ^ n)) (fun n ↦ ?_)
    (fun n ↦ hLy.mono fun t ht hmem ↦ ?_)
    (Filter.Eventually.of_forall fun t _ ↦ (p.summable_norm_mul_pow hy').mul_left ‖g t‖)
    ?_ (hLy.mono fun t ht hmem ↦ ?_)
  · exact hg.def'.aestronglyMeasurable.smul (((p n).cont.comp
      (continuous_pi fun _ ↦ continuous_id.clm_apply continuous_const))
      |>.comp_aestronglyMeasurable hL)
  · rw [norm_smul]
    gcongr
    exact (p n).le_opNorm_mul_pow_of_le
      ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun _ ↦ ht hmem)
  · simpa only [tsum_mul_left] using hg.norm.mul_const (∑' n, ‖p n‖ * ‖y‖ ^ n)
  · apply HasSum.const_smul _ _
    refine hf.hasSum ?_
    simp only [Metric.mem_eball, edist_zero_right] at hy ⊢
    exact lt_of_le_of_lt (by simpa [eNorm_eq_nnNorm, ← NNReal.coe_le_coe] using ht hmem) hy

/-- If `f` has the power series `p` on the ball of radius `r` about `c`, and `L t` is an
a.e.-strongly measurable family of continuous linear maps of norm at most one for almost every
`t` between `a` and `b`, then `z ↦ ∫ t in a..b, f (c + L t (z - c))` has on the same ball the
power series whose `n`-th coefficient is `∫ t in a..b, p n ∘ (L t, …, L t)`. -/
theorem HasFPowerSeriesOnBall.intervalIntegral_comp {f : E → F}
    {p : FormalMultilinearSeries 𝕜 E F} {c : E} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p c r)
    {L : ℝ → E →L[𝕜] E} {a b : ℝ} (hL : AEStronglyMeasurable L (volume.restrict (Ι a b)))
    (hL1 : ∀ᵐ t, t ∈ Ι a b → ‖L t‖ ≤ 1) :
    HasFPowerSeriesOnBall (fun z ↦ ∫ t in a..b, f (c + L t (z - c)))
      (fun n ↦ ∫ t in a..b, (p n).compContinuousLinearMap fun _ ↦ L t) c r := by
  simpa only [one_smul] using hf.intervalIntegral_smul_comp hL hL1
    (intervalIntegrable_const (c := (1 : ℝ)) : IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume a b)

omit [SMulCommClass 𝕜 ℝ F] [CompleteSpace F] in
/-- A weighted integral of an analytic function along a uniformly bounded family of linear maps
is analytic at the centre. The real weight need only be interval integrable. -/
theorem AnalyticAt.intervalIntegral_smul_comp {f : E → F} {c : E} (hf : AnalyticAt 𝕜 f c)
    {L : ℝ → E →L[𝕜] E} {a b C : ℝ} (hL : AEStronglyMeasurable L (volume.restrict (Ι a b)))
    (hL1 : ∀ᵐ t, t ∈ Ι a b → ‖L t‖ ≤ C) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    AnalyticAt 𝕜 (fun z ↦ ∫ t in a..b, g t • f (c + L t (z - c))) c := by
  by_cases hF : CompleteSpace F
  · have : SMulCommClass 𝕜 ℝ F :=
      ⟨fun s r x ↦ map_real_smul (DistribSMul.toAddMonoidHom F s)
        (continuous_const_smul s) r x⟩
    obtain ⟨k, hk⟩ := NormedField.exists_lt_norm 𝕜 (max C 1)
    have hk₀ : 0 < ‖k‖ := (zero_lt_one.trans_le (le_max_right C 1)).trans hk
    have hkne : k ≠ 0 := norm_pos_iff.mp hk₀
    let L' : ℝ → E →L[𝕜] E := fun t ↦ k⁻¹ • L t
    have hL' : AEStronglyMeasurable L' (volume.restrict (Ι a b)) :=
      hL.fun_const_smul k⁻¹
    have hL'1 : ∀ᵐ t, t ∈ Ι a b → ‖L' t‖ ≤ 1 := by
      filter_upwards [hL1] with t ht hmem
      simp only [L', norm_smul, norm_inv]
      rw [inv_mul_le_iff₀ hk₀, mul_one]
      exact (ht hmem).trans ((le_max_left C 1).trans hk.le)
    obtain ⟨p, r, hp⟩ := hf
    have ha := (hp.intervalIntegral_smul_comp hL' hL'1 hg).analyticAt
    have hscale : AnalyticAt 𝕜 (fun z : E ↦ c + k • (z - c)) c :=
      analyticAt_const.add ((analyticAt_id.sub (analyticAt_const (v := c))).const_smul (c := k))
    have hc : c + k • (c - c) = c := by simp
    have ha' : AnalyticAt 𝕜
        (fun z ↦ ∫ t in a..b, g t • f (c + L' t (z - c))) (c + k • (c - c)) := by
      rw [hc]
      exact ha
    have hcomp := ha'.comp (f := fun z : E ↦ c + k • (z - c)) (x := c) hscale
    simpa [Function.comp_def, L', smul_smul, hkne] using hcomp
  · simpa [intervalIntegral, integral_of_not_completeSpace hF] using analyticAt_const

omit [SMulCommClass 𝕜 ℝ F] [CompleteSpace F] in
/-- If `f` is analytic at `c`, and `L t` is an a.e.-strongly measurable uniformly bounded family
of continuous linear maps between `a` and `b`, then
`z ↦ ∫ t in a..b, f (c + L t (z - c))` is analytic at `c`. -/
theorem AnalyticAt.intervalIntegral_comp {f : E → F} {c : E} (hf : AnalyticAt 𝕜 f c)
    {L : ℝ → E →L[𝕜] E} {a b C : ℝ} (hL : AEStronglyMeasurable L (volume.restrict (Ι a b)))
    (hL1 : ∀ᵐ t, t ∈ Ι a b → ‖L t‖ ≤ C) :
    AnalyticAt 𝕜 (fun z ↦ ∫ t in a..b, f (c + L t (z - c))) c := by
  simpa only [one_smul] using hf.intervalIntegral_smul_comp hL hL1
    (intervalIntegrable_const (c := (1 : ℝ)) : IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume a b)
