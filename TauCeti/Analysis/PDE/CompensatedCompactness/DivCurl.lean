/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.Gradient.Affine
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.CriticalSobolev
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The Coifman–Lions–Meyer–Semmes div–curl lemma

Ball-integral bounds, obtained by integrating by parts against a solenoidal vector field on an
open set (`TauCeti.IsSolenoidalOn.integral_mul_inner_gradient_eq_neg`), underlying the
Coifman–Lions–Meyer–Semmes (1993) div–curl lemma (J. Math. Pures Appl. (9) 72 (1993), 247–286),
and the lemma itself for `C¹` potentials, in terms of the smooth maximal function.

## Main results

* `TauCeti.IsSolenoidalOn.smoothMaximalFunction_inner_gradient_le`: for `V` solenoidal, `π` of
  class `C¹` and `1 < α`, `1 ≤ β` with `α⁻¹ + β⁻¹ = 1 + n⁻¹`, the pointwise bound by
  Hardy–Littlewood maximal functions, for an additive Haar measure.
* `TauCeti.exists_forall_lintegral_smoothMaximalFunction_inner_gradient_le`: the div–curl lemma for
  `C¹` potentials in dimension `n ≥ 2`, for conjugate exponents `p, q ≠ ∞` and an additive Haar
  measure.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Gradient RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} {V : E → E}

/-- Ball-integral estimate obtained by integrating `y ↦ φ (t⁻¹ • (x - y))` at scale `t > 0`
against `⟪V, ∇ π⟫` by parts on an open set `Ω` containing `ball x t` for a solenoidal vector
field `V`, subtracting any constant `c : ℝ`. -/
theorem IsSolenoidalOn.enorm_integral_comp_inv_smul_sub_mul_inner_gradient_le [ProperSpace E]
    (hVdiv : IsSolenoidalOn μ Ω V) {π : E → ℝ} (hπ : ContDiffOn ℝ 1 π Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball 0 1)
    {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) (x : E) {t : ℝ} (ht : 0 < t) (hball : ball x t ⊆ Ω)
    (c : ℝ) :
    ‖∫ y, φ (t⁻¹ • (x - y)) * ⟪V y, ∇ π y⟫ ∂μ‖ₑ ≤
      ENNReal.ofReal (t⁻¹ * M) * ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ := by
  set φt : E → ℝ := fun y => φ (t⁻¹ • (x - y))
  have hφt_cd : ContDiff ℝ 1 φt := hφ.comp (contDiff_const.smul (contDiff_const.sub contDiff_id))
  have hφt_supp : tsupport φt ⊆ ball x t := fun y hy => by
    have hmem := hsupp (tsupport_comp_subset_preimage φ (f := fun z : E => t⁻¹ • (x - z))
      (continuous_const.smul (continuous_const.sub continuous_id)) hy)
    simpa only [mul_one] using mem_ball_comm.mp ((inv_smul_sub_mem_ball_zero_iff ht).mp hmem)
  have hφt_cs : HasCompactSupport φt := (isCompact_closedBall x t).of_isClosed_subset
    (isClosed_tsupport φt) (hφt_supp.trans ball_subset_closedBall)
  have hset_eq : ∫ y, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ =
      ∫ y in ball x t, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [gradient_of_notMem_tsupport (fun h => hy (hφt_supp h)), inner_zero_right, mul_zero]).symm
  rw [hVdiv.integral_mul_inner_gradient_eq_neg hπ hφt_cd hφt_cs (hφt_supp.trans hball) c,
    eNorm_neg, hset_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  have hgrad : ‖∇ φt y‖ ≤ t⁻¹ * M := by
    rw [gradient_comp_smul_sub_left, norm_neg, norm_smul, conj_trivial,
      Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 ht.le)
  have hg : ‖∇ φt y‖ₑ ≤ ENNReal.ofReal (t⁻¹ * M) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hgrad
  rw [eNorm_mul]
  grw [eNorm_inner_le_eNorm, hg]
  exact le_of_eq (by ac_rfl)

/-- Ball-integral estimate for the rescaled profile
`y ↦ (t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • (x - y))` at scale `t > 0` paired with `⟪V, ∇ π⟫` on an open
set `Ω` containing `ball x t`. The factor `(t ^ finrank ℝ E)⁻¹` is the standard `L¹` dilation
scaling for an additive Haar measure, but the estimate holds for an arbitrary measure `μ`. -/
theorem IsSolenoidalOn.enorm_integral_inv_pow_finrank_mul_comp_inv_smul_sub_le
    [FiniteDimensional ℝ E] (hVdiv : IsSolenoidalOn μ Ω V) {π : E → ℝ} (hπ : ContDiffOn ℝ 1 π Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball 0 1)
    {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) (x : E) {t : ℝ} (ht : 0 < t) (hball : ball x t ⊆ Ω)
    (c : ℝ) :
    ‖∫ y, ((t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • (x - y))) * ⟪V y, ∇ π y⟫ ∂μ‖ₑ ≤
      ENNReal.ofReal ((t ^ (finrank ℝ E + 1))⁻¹ * M) *
        ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ := by
  have htn : 0 ≤ (t ^ finrank ℝ E)⁻¹ := inv_nonneg.2 (pow_nonneg ht.le _)
  simp_rw [mul_assoc]
  rw [integral_const_mul, ← smul_eq_mul, eNorm_smul, Real.eNorm_of_nonneg htn]
  refine (mul_le_mul_right (hVdiv.enorm_integral_comp_inv_smul_sub_mul_inner_gradient_le hπ hφ
    hsupp hM x ht hball c) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul htn]
  congr 2
  rw [← mul_assoc, ← mul_inv, ← pow_succ]

omit [OpensMeasurableSpace E]
variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- The powers of the radius `t` cancel in the pointwise div–curl bound, when
`α⁻¹ + β⁻¹ = 1 + n⁻¹` in dimension `n ≠ 0`. -/
private theorem ofReal_mul_ofReal_mul_measure_ball_rpow [μ.IsAddHaarMeasure] [Nontrivial E]
    {α β K : ℝ} (hK : 0 ≤ K) (hexp : α⁻¹ + β⁻¹ = 1 + (finrank ℝ E : ℝ)⁻¹) (M : ℝ) (x : E) {t : ℝ}
    (ht : 0 < t) :
    ENNReal.ofReal ((t ^ (finrank ℝ E + 1))⁻¹ * M) *
        ENNReal.ofReal (K / μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
        (μ (ball x t) ^ α⁻¹ * μ (ball x t) ^ β⁻¹) =
      ENNReal.ofReal (M * (K * μ.real (ball (0 : E) 1))) := by
  have hr : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ 0 one_pos
  set r := μ.real (ball (0 : E) 1)
  have hball : μ (ball x t) = ENNReal.ofReal (t ^ finrank ℝ E * r) := by
    rw [Measure.addHaar_ball_of_pos μ x ht, ENNReal.ofReal_mul (by positivity),
      ofReal_measureReal measure_ball_lt_top.ne]
  have hpow : (t ^ finrank ℝ E * r) ^ (1 + (finrank ℝ E : ℝ)⁻¹) =
      t ^ finrank ℝ E * r * (t * r ^ (finrank ℝ E : ℝ)⁻¹) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.mul_rpow (by positivity) hr.le,
      Real.pow_rpow_inv_natCast ht.le finrank_pos.ne']
  rw [← ENNReal.rpow_add _ _ (measure_ball_pos μ x ht).ne' measure_ball_lt_top.ne, hexp, hball,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hpow,
    ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul' (by positivity)]
  congr 1
  field_simp
  ring

/-- **The pointwise div–curl estimate.** Let `μ` be an additive Haar measure on a finite-dimensional
real inner product space of dimension `n` with its Borel `σ`-algebra. Let `V` be solenoidal and `π`
of class `C¹`, let `φ` be `C¹` with support in the open unit ball and `‖∇ φ‖ ≤ M`, and let `1 < α`,
`1 ≤ β` with `α⁻¹ + β⁻¹ = 1 + n⁻¹`. Then the smooth maximal function of `⟪V, ∇ π⟫` is at most a
constant times the `α⁻¹`-st power of the Hardy–Littlewood maximal function of `‖V‖ ^ α` times the
`β⁻¹`-st power of that of `‖∇ π‖ ^ β`. -/
theorem IsSolenoidalOn.smoothMaximalFunction_inner_gradient_le [μ.IsAddHaarMeasure]
    (hV : IsSolenoidalOn μ ⊤ V) {π φ : E → ℝ} (hπ : ContDiff ℝ 1 π) (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) {α β : ℝ} (hα : 1 < α)
    (hβ : 1 ≤ β) (hexp : α⁻¹ + β⁻¹ = 1 + (finrank ℝ E : ℝ)⁻¹) (x : E) :
    smoothMaximalFunction μ φ (fun y ↦ ⟪V y, ∇ π y⟫) x ≤
      ENNReal.ofReal (M * (2 ^ (finrank ℝ E + 5) * α.conjExponent * μ.real (ball (0 : E) 1))) *
        (maximalFunction μ (fun y ↦ ‖V y‖ₑ ^ α) x ^ α⁻¹ *
          maximalFunction μ (fun y ↦ ‖∇ π y‖ₑ ^ β) x ^ β⁻¹) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 : (fun y ↦ ⟪V y, ∇ π y⟫) = 0 := funext fun y ↦ by simp [Subsingleton.elim (∇ π y) 0]
    rw [h0, smoothMaximalFunction_zero]
    exact bot_le
  have hconj := Real.HolderConjugate.conjExponent hα
  have hVm : AEStronglyMeasurable V μ := (locallyIntegrableOn_univ.1
    (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hV).locallyIntegrableOn).aestronglyMeasurable
  refine smoothMaximalFunction_le fun t ht ↦ ?_
  rw [convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  set c := ⨍ z in ball x t, π z ∂μ
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (ball x t)) hconj
    hVm.restrict.eNorm (hπ.continuous.sub (continuous_const (y := c))).aestronglyMeasurable.eNorm
  simp only [one_div, Pi.mul_apply] at hHolder
  refine (hV.enorm_integral_inv_pow_finrank_mul_comp_inv_smul_sub_le hπ.contDiffOn hφ hsupp hM x ht
    (subset_univ _) c).trans ?_
  -- Hölder's inequality, the Sobolev–Poincaré inequality on the ball, and maximal functions.
  refine (mul_le_mul_right (hHolder.trans (mul_le_mul'
    (setLIntegral_rpow_rpow_inv_ball_le_measure_mul_maximalFunction hconj.nonneg
      measure_ball_lt_top.ne)
    ((hπ.contDiffOn.setLIntegral_enorm_sub_setAverage_ball_rpow_le hβ hconj.symm.pos
      (by linarith [hconj.inv_add_inv_eq_one])).trans (mul_le_mul_right
        (setLIntegral_rpow_rpow_inv_ball_le_measure_mul_maximalFunction (zero_le_one.trans hβ)
          measure_ball_lt_top.ne) _)))) _).trans_eq ?_
  rw [← ofReal_mul_ofReal_mul_measure_ball_rpow (mul_nonneg (by positivity) hconj.symm.nonneg) hexp
    M x ht]
  ring

/-- For `n ≥ 2` and real conjugate exponents `p` and `q` there are `1 < α < p` and `1 ≤ β < q` with
`α⁻¹ + β⁻¹ = 1 + n⁻¹`. -/
private theorem exists_inv_add_inv_eq_one_add_inv {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (h : p.HolderConjugate q) :
    ∃ α β : ℝ, 1 < α ∧ α < p ∧ 1 ≤ β ∧ β < q ∧ α⁻¹ + β⁻¹ = 1 + (n : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have hn1 : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hn)
  obtain ⟨a, ha, ha'⟩ := exists_between (show max p⁻¹ (n : ℝ)⁻¹ < min 1 (p⁻¹ + (n : ℝ)⁻¹) by
    simp [hn0, hn1, h.pos, inv_lt_one_of_one_lt₀ h.lt])
  simp only [max_lt_iff, lt_min_iff] at ha ha'
  have hpq := h.inv_add_inv_eq_one
  exact ⟨a⁻¹, (1 + (n : ℝ)⁻¹ - a)⁻¹, (one_lt_inv₀ (hn0.trans ha.2)).2 ha'.1,
    inv_lt_of_inv_lt₀ h.pos ha.1, (one_le_inv₀ (by linarith)).2 (by linarith),
    inv_lt_of_inv_lt₀ h.symm.pos (by linarith), by simp⟩

/-- **The div–curl lemma of Coifman, Lions, Meyer and Semmes** for `C¹` potentials, in terms of the
smooth maximal function. For an additive Haar measure on a finite-dimensional real inner product
space of dimension `n ≥ 2` with its Borel `σ`-algebra, and for conjugate exponents `p, q ≠ ∞`, there
is a constant `C` such that, for every solenoidal field `V`, every `C¹` potential `π` and every `C¹`
function `φ` with support in the open unit ball and `‖∇ φ‖ ≤ M`,
`∫ M_φ(⟪V, ∇ π⟫) ≤ C * M * ‖V‖_p * ‖∇ π‖_q`. -/
theorem exists_forall_lintegral_smoothMaximalFunction_inner_gradient_le (μ : Measure E)
    [μ.IsAddHaarMeasure] (hn : 2 ≤ finrank ℝ E) {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : p ≠ ∞)
    (hq : q ≠ ∞) :
    ∃ C : ℝ≥0, ∀ ⦃V : E → E⦄ ⦃π φ : E → ℝ⦄ ⦃M : ℝ⦄, IsSolenoidalOn μ ⊤ V → ContDiff ℝ 1 π →
      ContDiff ℝ 1 φ → tsupport φ ⊆ ball 0 1 → (∀ y, ‖∇ φ y‖ ≤ M) →
        ∫⁻ x, smoothMaximalFunction μ φ (fun y ↦ ⟪V y, ∇ π y⟫) x ∂μ ≤
          C * ENNReal.ofReal M * eLpNorm V p μ * eLpNorm (∇ π) q μ := by
  have hpq := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  obtain ⟨α, β, hα, hαp, hβ, hβq, hexp⟩ := exists_inv_add_inv_eq_one_add_inv hn hpq
  set K : ℝ := 2 ^ (finrank ℝ E + 5) * α.conjExponent * μ.real (ball (0 : E) 1)
  set Cα := maximalFunctionConst (finrank ℝ E) (p.toReal / α) ^ (1 / p.toReal)
  set Cβ := maximalFunctionConst (finrank ℝ E) (q.toReal / β) ^ (1 / q.toReal)
  have hC : ENNReal.ofReal K * (Cα * Cβ) ≠ ∞ := by
    finiteness [maximalFunctionConst_ne_top (finrank ℝ E) (p.toReal / α),
      maximalFunctionConst_ne_top (finrank ℝ E) (q.toReal / β)]
  refine ⟨(ENNReal.ofReal K * (Cα * Cβ)).toNNReal, fun V π φ M hV hπ hφ hsupp hM ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  have hVm : AEStronglyMeasurable V μ := (locallyIntegrableOn_univ.1
    (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hV).locallyIntegrableOn).aestronglyMeasurable
  set F := fun x ↦ maximalFunction μ (fun y ↦ ‖V y‖ₑ ^ α) x ^ α⁻¹
  set G := fun x ↦ maximalFunction μ (fun y ↦ ‖∇ π y‖ₑ ^ β) x ^ β⁻¹
  have hF : Measurable F := (measurable_maximalFunction μ _).pow_const _
  have hG : Measurable G := (measurable_maximalFunction μ _).pow_const _
  calc ∫⁻ x, smoothMaximalFunction μ φ (fun y ↦ ⟪V y, ∇ π y⟫) x ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (M * K) * (F x * G x) ∂μ := lintegral_mono fun x ↦
        hV.smoothMaximalFunction_inner_gradient_le hπ hφ hsupp hM hα hβ hexp x
    _ = ENNReal.ofReal (M * K) * eLpNorm (F * G) 1 μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          eLpNorm_one_eq_lintegral_eNorm (hF.mul hG).aestronglyMeasurable]
        simp only [eNorm_eq_self, Pi.mul_apply]
    _ ≤ ENNReal.ofReal (M * K) * (Cα * eLpNorm V p μ * (Cβ * eLpNorm (∇ π) q μ)) := by
        gcongr
        exact (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := p) (q := q)
          hF.aestronglyMeasurable hG.aestronglyMeasurable).trans (mul_le_mul'
            (eLpNorm_maximalFunction_rpow_rpow_inv_le μ hVm.eNorm (one_pos.trans hα) hαp)
            (eLpNorm_maximalFunction_rpow_rpow_inv_le μ
              (hπ.continuous_gradient one_ne_zero).aestronglyMeasurable.eNorm
              (one_pos.trans_le hβ) hβq))
    _ = _ := by
        rw [mul_comm M, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity)
          (Real.HolderConjugate.conjExponent hα).symm.nonneg) measureReal_nonneg)]
        ring

end TauCeti
