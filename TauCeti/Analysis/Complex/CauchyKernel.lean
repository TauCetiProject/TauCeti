/-
Copyright (c) 2026 The Tau Ceti contributors, Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Measure.Haar.ComplexRotation

/-!
# Planar Cauchy kernel estimates

The complex reciprocal and its norm are locally integrable. Their integrals over a disk admit a
uniform bound in terms of the radius when the pole lies in that disk, and the integral of the
reciprocal over any set is bounded by `2π` plus the measure of the set, uniformly in the pole.
The truncated kernel is in `L^q` for `q < 2`, and compact truncation also gives local `L¹`
continuity as the pole varies. The Cauchy integral of complex data splits into the integrals of
their real and imaginary parts. For a bounded plane set `Δ` and an a.e.-strongly measurable map
`g` that is a.e. bounded on `Δ`, `z ↦ (z - ξ)⁻¹ • g z` is integrable on `Δ`
(`TauCeti.integrableOn_sub_inv_smul_of_isBounded`), and when integrable on `Δ`, excising
`closedBall ξ ε` changes its integral by at most `2π M ε` whenever `‖g‖ ≤ M` a.e. on
`Δ ∩ closedBall ξ ε` (`TauCeti.norm_setIntegral_sdiff_closedBall_sub_integral_sub_inv_smul_le`).

The difference of the kernels at two poles also belongs to `L^q` for `1 < q < 2`
(`TauCeti.memLp_sub_inv_sub_inv`). Each inverse-distance singularity is locally in `L^q`
for `q < 2`, and inverse-square decay of the difference at infinity is in `L^q` for `1 < q`.
The unit-separation pointwise bound is `TauCeti.norm_sub_inv_sub_inv_zero_one_le_of_two_le_norm`.
For distinct poles, translation, rotation and dilation give the exact scaling law
(`TauCeti.eLpNorm_sub_inv_sub_inv`).

## References

* Li and Zhong, §11.1, equations (11.5)–(11.6), as formalized in
  [Wu Xiaobin's quasiconformal analysis development](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch02/S11_IntegralOperators.lean#L605).
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Set Filter
open scoped Topology

namespace Complex

/-- The kernel `z ↦ (w - z)⁻¹` of the Cauchy transform is locally integrable on `ℂ`. -/
theorem locallyIntegrable_sub_inv (w : ℂ) :
    LocallyIntegrable (fun z : ℂ => (w - z)⁻¹) volume := by
  refine (TauCeti.locallyIntegrable_norm_sub_rpow (mu := volume) (s := -1) (by simp) w).mono
    (measurable_const.sub measurable_id).inv.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_neg_one]

/-- The Cauchy kernel `z ↦ z⁻¹` is locally integrable on `ℂ`. -/
theorem locallyIntegrable_inv : LocallyIntegrable (fun z : ℂ => z⁻¹) volume := by
  convert (locallyIntegrable_sub_inv 0).neg using 1
  ext z
  simp

end Complex

namespace TauCeti

/-- The reciprocal kernel cut off outside the closed disk of radius `R`. -/
def truncatedCauchyKernel (R : ℝ) : ℂ → ℂ := (closedBall 0 R).indicator (fun z ↦ z⁻¹)

/-- The cutoff kernel is the indicator of the reciprocal on its closed disk. -/
theorem truncatedCauchyKernel_def (R : ℝ) :
    truncatedCauchyKernel R = (closedBall 0 R).indicator (fun z ↦ z⁻¹) := (rfl)

/-- The truncated Cauchy kernel is measurable. -/
theorem measurable_truncatedCauchyKernel (R : ℝ) : Measurable (truncatedCauchyKernel R) :=
  measurable_id.inv.indicator isClosed_closedBall.measurableSet

/-- The truncated Cauchy kernel is integrable. -/
theorem integrable_truncatedCauchyKernel (R : ℝ) : Integrable (truncatedCauchyKernel R) :=
  (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
    (Complex.locallyIntegrable_inv.integrableOn_isCompact (isCompact_closedBall 0 R))

/-- The truncated reciprocal kernel belongs to `L^q` for every `q < 2`. No positivity
assumption on the cutoff radius is needed. -/
theorem memLp_truncatedCauchyKernel {q : ENNReal} (hq : q < 2) (R : ℝ) :
    MemLp (truncatedCauchyKernel R) q volume := by
  rw [truncatedCauchyKernel_def, memLp_indicator_iff_restrict
    measurableSet_closedBall.nullMeasurableSet]
  have hm : AEStronglyMeasurable (fun z : ℂ ↦ z⁻¹)
      (volume.restrict (closedBall 0 R)) := measurable_id.inv.aestronglyMeasurable
  rcases eq_or_ne q 0 with rfl | hq0
  · refine memLp_zero_iff.2 ⟨hm, (measure_mono (subset_univ _)).trans_lt ?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top
  have hqt : q ≠ ⊤ := ne_top_of_lt hq
  have hqreal : q.toReal < 2 := by
    exact_mod_cast (ENNReal.toReal_lt_toReal hqt (by simp)).2 hq
  refine (integrable_norm_rpow_iff hm hq0 hqt).1 ?_
  rw [volume.restrict_closedBall_eq_restrict_ball (0 : ℂ) R]
  simpa only [IntegrableOn, norm_inv, Real.inv_rpow (norm_nonneg _),
    ← Real.rpow_neg (norm_nonneg _)] using
    (integrableOn_norm_rpow_ball (mu := volume) (E := ℂ) (s := -q.toReal) (R := R)
      (by simpa using (neg_lt_neg hqreal)))

/-- The inverse-distance integral over a disk centered at its pole is `2πR`. -/
theorem integral_norm_sub_inv_closedBall {R : ℝ} (hR : 0 ≤ R) (w : ℂ) :
    (∫ z in closedBall w R, ‖z - w‖⁻¹) = 2 * Real.pi * R := by
  rw [volume.restrict_closedBall_eq_restrict_ball w R]
  have h := TauCeti.integral_norm_sub_rpow_ball (mu := volume) (s := -1) (by simp) hR w
  norm_num [Complex.finrank_real_complex, Complex.volume_real_ball 0 zero_le_one] at h
  simpa only [Real.rpow_neg_one, norm_sub_rev, Real.rpow_one, div_one] using h

/-- A pole in a concentric output disk of radius `R` contributes at most `2π(r + R)`
to the inverse-distance integral over an input disk of radius `r`. -/
theorem integral_norm_sub_inv_closedBall_le_add {w c : ℂ} {r R : ℝ} (hr : 0 ≤ r)
    (hw : w ∈ closedBall c R) :
    (∫ z in closedBall c r, ‖z - w‖⁻¹) ≤ 2 * Real.pi * (r + R) := by
  have hR : 0 ≤ R := dist_nonneg.trans (mem_closedBall.mp hw)
  have hsub : closedBall c r ⊆ closedBall w (r + R) := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z c w).trans
      (add_le_add (mem_closedBall.mp hz) (by simpa only [dist_comm] using mem_closedBall.mp hw)))
  have hi := (Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
    (isCompact_closedBall w (r + R))
  calc (∫ z in closedBall c r, ‖z - w‖⁻¹)
      ≤ ∫ z in closedBall w (r + R), ‖z - w‖⁻¹ := by
        apply setIntegral_mono_set
          (by simpa only [IntegrableOn, norm_inv, norm_sub_rev] using hi.norm)
          (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
        exact hsub.eventuallySubset
    _ = 2 * Real.pi * (r + R) := integral_norm_sub_inv_closedBall (add_nonneg hr hR) w

/-- A pole in a disk of radius `R` contributes at most `4πR` to its inverse-distance integral. -/
theorem integral_norm_sub_inv_closedBall_le {w c : ℂ} {R : ℝ}
    (hw : w ∈ closedBall c R) :
    (∫ z in closedBall c R, ‖z - w‖⁻¹) ≤ 4 * Real.pi * R := by
  convert integral_norm_sub_inv_closedBall_le_add (dist_nonneg.trans (mem_closedBall.mp hw)) hw
    using 1; ring

/-- The integral of `‖(w - z)⁻¹‖` over a set `s` is at most `2π + |s|`, uniformly in the pole `z`;
in particular the reciprocal kernel is integrable over every set of finite measure. -/
theorem setLIntegral_enorm_sub_inv_le (s : Set ℂ) (z : ℂ) :
    ∫⁻ w in s, ‖(w - z)⁻¹‖ₑ ≤ ENNReal.ofReal (2 * Real.pi) + volume s := by
  have hpt (w : ℂ) :
      ‖(w - z)⁻¹‖ₑ ≤ (closedBall z 1).indicator (fun w ↦ ‖(w - z)⁻¹‖ₑ) w + 1 := by
    by_cases hw : w ∈ closedBall z 1
    · rw [indicator_of_mem hw]
      exact le_self_add
    · rw [indicator_of_notMem hw, zero_add, ← ofReal_norm, norm_inv]
      rw [mem_closedBall, dist_eq_norm, not_le] at hw
      exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hw.le)
  have hball : ∫⁻ w in closedBall z 1, ‖(w - z)⁻¹‖ₑ = ENNReal.ofReal (2 * Real.pi) := by
    have hi : IntegrableOn (fun w ↦ (w - z)⁻¹) (closedBall z 1) :=
      ((Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact
        (isCompact_closedBall z 1)).neg.congr_fun
          (fun w _ ↦ by rw [Pi.neg_apply, ← inv_neg, neg_sub]) measurableSet_closedBall
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
    simp_rw [norm_inv]
    rw [integral_norm_sub_inv_closedBall zero_le_one, mul_one]
  calc ∫⁻ w in s, ‖(w - z)⁻¹‖ₑ
      ≤ ∫⁻ w in s, ((closedBall z 1).indicator (fun w ↦ ‖(w - z)⁻¹‖ₑ) w + 1) :=
        lintegral_mono hpt
    _ = (∫⁻ w in s, (closedBall z 1).indicator (fun w ↦ ‖(w - z)⁻¹‖ₑ) w) + volume s := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, one_mul]
    _ ≤ (∫⁻ w, (closedBall z 1).indicator (fun w ↦ ‖(w - z)⁻¹‖ₑ) w) + volume s := by
        gcongr ?_ + _
        exact setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * Real.pi) + volume s := by
        rw [lintegral_indicator measurableSet_closedBall, hball]

/-- The `L¹` norm of the truncated reciprocal kernel is `2πR`. -/
theorem integral_norm_truncatedCauchyKernel {R : ℝ} (hR : 0 ≤ R) :
    (∫ z : ℂ, ‖truncatedCauchyKernel R z‖) = 2 * Real.pi * R := by
  have heq : (fun z : ℂ ↦ ‖truncatedCauchyKernel R z‖) =
      (closedBall 0 R).indicator (fun z ↦ ‖z‖⁻¹) := by
    funext z
    simp only [truncatedCauchyKernel_def, norm_indicator_eq_indicator_norm, norm_inv]
  rw [heq, integral_indicator isClosed_closedBall.measurableSet]
  simpa only [sub_zero] using integral_norm_sub_inv_closedBall hR (0 : ℂ)

/-- Moving the pole continuously gives local `L¹` convergence of the complex reciprocal kernel. -/
theorem tendsto_integral_norm_sub_inv_sub_sub_inv_closedBall {ι : Type*} {l : Filter ι}
    {wn : ι → ℂ} {w : ℂ} (hw : Tendsto wn l (𝓝 w)) (c : ℂ) (R : ℝ) :
    Tendsto (fun n ↦ ∫ z in closedBall c R, ‖(z - wn n)⁻¹ - (z - w)⁻¹‖) l (𝓝 0) := by
  let T := ‖c‖ + R + ‖w‖ + 1
  have hk := integrable_truncatedCauchyKernel T
  have hlim := hk.tendsto_integral_norm_translate_sub hw
  apply squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
    hlim
  filter_upwards [hw.eventually (ball_mem_nhds w zero_lt_one)] with n hn
  have hnNorm : ‖wn n‖ ≤ ‖w‖ + 1 := norm_le_norm_add_const_of_dist_le (mem_ball.mp hn).le
  have heq : (∫ z in closedBall c R, ‖(z - wn n)⁻¹ - (z - w)⁻¹‖) =
      ∫ z in closedBall c R, ‖truncatedCauchyKernel T (z - wn n) -
        truncatedCauchyKernel T (z - w)‖ := by
    apply setIntegral_congr_fun isClosed_closedBall.measurableSet
    intro z hz
    have hzNorm : ‖z‖ ≤ ‖c‖ + R := norm_le_norm_add_const_of_dist_le (mem_closedBall.mp hz)
    have hzn : z - wn n ∈ closedBall 0 T :=
      mem_closedBall_zero_iff.mpr ((norm_sub_le z (wn n)).trans (by dsimp [T]; linarith))
    have hzw : z - w ∈ closedBall 0 T :=
      mem_closedBall_zero_iff.mpr ((norm_sub_le z w).trans (by dsimp [T]; linarith))
    simp only [truncatedCauchyKernel_def, Set.indicator_of_mem hzn, Set.indicator_of_mem hzw]
  rw [heq]
  exact setIntegral_le_integral ((hk.comp_sub_right (wn n)).sub (hk.comp_sub_right w)).norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- The Cauchy integral of complex data is the corresponding complex combination of the
integrals of its real and imaginary parts. -/
theorem integral_sub_inv_mul_eq_re_add_I_mul_im {f : ℂ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) (w : ℂ) :
    (∫ z, (w - z)⁻¹ * f z) = (∫ z, (w - z)⁻¹ * ((f z).re : ℂ)) +
      Complex.I * (∫ z, (w - z)⁻¹ * ((f z).im : ℂ)) := by
  have hRe : Integrable (fun z ↦ (w - z)⁻¹ * ((f z).re : ℂ)) := by
    simpa only [smul_eq_mul, Function.comp_apply] using
      (Complex.locallyIntegrable_sub_inv w).integrable_smul_right_of_hasCompactSupport
        (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hf))
        (hc.comp_left (g := fun z : ℂ ↦ (z.re : ℂ)) (by simp))
  have hIm : Integrable (fun z ↦ (w - z)⁻¹ * ((f z).im : ℂ)) := by
    simpa only [smul_eq_mul, Function.comp_apply] using
      (Complex.locallyIntegrable_sub_inv w).integrable_smul_right_of_hasCompactSupport
        (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hf))
        (hc.comp_left (g := fun z : ℂ ↦ (z.im : ℂ)) (by simp))
  have heq (z : ℂ) : (w - z)⁻¹ * f z =
      (w - z)⁻¹ * ((f z).re : ℂ) + Complex.I * ((w - z)⁻¹ * ((f z).im : ℂ)) := by
    calc
      _ = (w - z)⁻¹ * (((f z).re : ℂ) + Complex.I * ((f z).im : ℂ)) := by
        rw [mul_comm Complex.I, (f z).re_add_im]
      _ = _ := by ring
  simp_rw [heq]
  rw [integral_add hRe (hIm.const_mul Complex.I), integral_const_mul]

/-- On a bounded plane set `Δ`, `z ↦ (z - ξ)⁻¹ • g z` is integrable whenever `g` is almost
everywhere strongly measurable on `Δ` and `‖g z‖ ≤ M` almost everywhere with respect to
`volume.restrict Δ`. -/
theorem integrableOn_sub_inv_smul_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Δ : Set ℂ} (hbounded : IsBounded Δ) {g : ℂ → E}
    (hg : AEStronglyMeasurable g (volume.restrict Δ)) {M : ℝ}
    (hM : ∀ᵐ z ∂volume.restrict Δ, ‖g z‖ ≤ M) (ξ : ℂ) :
    IntegrableOn (fun z ↦ (z - ξ)⁻¹ • g z) Δ := by
  have hinv_cl : IntegrableOn (fun z : ℂ ↦ (ξ - z)⁻¹) (closure Δ) :=
    (Complex.locallyIntegrable_sub_inv ξ).integrableOn_isCompact
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure)
  have heq : (fun z : ℂ ↦ -(ξ - z)⁻¹) = fun z ↦ (z - ξ)⁻¹ :=
    funext fun z ↦ by rw [← inv_neg, neg_sub]
  have hinv : IntegrableOn (fun z : ℂ ↦ (z - ξ)⁻¹) Δ :=
    heq ▸ (hinv_cl.mono_set subset_closure).neg
  exact hinv.smul_bdd (max M 0) hg (hM.mono fun z hz ↦ hz.trans (le_max_left _ _))

/-- **Deleted-disk area bound (`2π M ε`).** Whenever `z ↦ (z - ξ)⁻¹ • g z` is integrable on `Δ`
and `‖g z‖ ≤ M` (`M ≥ 0`) almost everywhere with respect to `volume.restrict (Δ ∩ closedBall ξ ε)`,
excising `closedBall ξ ε` (`ε ≥ 0`) changes the set integral over `Δ` by at most `2 * π * M * ε`. -/
theorem norm_setIntegral_sdiff_closedBall_sub_integral_sub_inv_smul_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {Δ : Set ℂ} {g : ℂ → E}
    (ξ : ℂ) {M ε : ℝ} (hM0 : 0 ≤ M) (hε : 0 ≤ ε)
    (hint : IntegrableOn (fun z ↦ (z - ξ)⁻¹ • g z) Δ)
    (hM : ∀ᵐ z ∂volume.restrict (Δ ∩ closedBall ξ ε), ‖g z‖ ≤ M) :
    ‖(∫ z in Δ \ closedBall ξ ε, (z - ξ)⁻¹ • g z) - ∫ z in Δ, (z - ξ)⁻¹ • g z‖ ≤
      2 * Real.pi * M * ε := by
  have hsplit : (∫ z in Δ \ closedBall ξ ε, (z - ξ)⁻¹ • g z) - ∫ z in Δ, (z - ξ)⁻¹ • g z =
      -∫ z in Δ ∩ closedBall ξ ε, (z - ξ)⁻¹ • g z := by
    rw [← integral_inter_add_sdiff measurableSet_closedBall hint]; abel
  have hinv : IntegrableOn (fun z : ℂ ↦ ‖z - ξ‖⁻¹) (closedBall ξ ε) := by
    simpa only [IntegrableOn, norm_inv, norm_sub_rev] using
      ((Complex.locallyIntegrable_sub_inv ξ).integrableOn_isCompact
        (isCompact_closedBall ξ ε)).norm
  rw [hsplit, norm_neg]
  calc
    ‖∫ z in Δ ∩ closedBall ξ ε, (z - ξ)⁻¹ • g z‖
        ≤ ∫ z in Δ ∩ closedBall ξ ε, ‖z - ξ‖⁻¹ * M :=
          norm_integral_le_of_norm_le ((hinv.mono_set inter_subset_right).mul_const M)
            (hM.mono fun z hz ↦ by
              rw [norm_smul, norm_inv]
              exact mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr (norm_nonneg _)))
    _ ≤ ∫ z in closedBall ξ ε, ‖z - ξ‖⁻¹ * M :=
          setIntegral_mono_set (hinv.mul_const M)
            (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hM0)
            inter_subset_right.eventuallySubset
    _ = 2 * Real.pi * M * ε := by
          rw [integral_mul_const, integral_norm_sub_inv_closedBall hε ξ]; ring


/-! ### The difference of two Cauchy kernels -/

open scoped ENNReal

private theorem measurable_sub_inv_sub_inv (z w : ℂ) :
    Measurable (fun x : ℂ ↦ (z - x)⁻¹ - (w - x)⁻¹) := by
  fun_prop

/-- At distance at least two from zero, the difference of the Cauchy kernels at `0` and `1`
is bounded by twice the inverse square of that distance. -/
theorem norm_sub_inv_sub_inv_zero_one_le_of_two_le_norm {x : ℂ} (hx₂ : 2 ≤ ‖x‖) :
    ‖(0 - x)⁻¹ - (1 - x)⁻¹‖ ≤ 2 * (‖x‖ ^ (2 : ℕ))⁻¹ := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hx₀ : x ≠ 0 := norm_pos_iff.mp hxpos
  have hx₁ : x ≠ 1 := by
    rintro rfl
    norm_num at hx₂
  have hhalf : ‖x‖ / 2 ≤ ‖1 - x‖ := by
    have h := norm_sub_le (1 : ℂ) (1 - x)
    rw [sub_sub_cancel, norm_one] at h
    linarith
  have hnum : 1 - x - (0 - x) = (1 : ℂ) := by ring
  have hpos : 0 < ‖1 - x‖ := by linarith
  calc ‖(0 - x)⁻¹ - (1 - x)⁻¹‖
    _ = 1 / (‖x‖ * ‖1 - x‖) := by
      rw [inv_sub_inv (sub_ne_zero.mpr hx₀.symm) (sub_ne_zero.mpr hx₁.symm), hnum]
      simp
    _ ≤ 2 * (‖x‖ ^ (2 : ℕ))⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ (mul_pos hxpos hpos) (by positivity)).2
      nlinarith [mul_nonneg hxpos.le (sub_nonneg.mpr hhalf)]

private theorem integrableOn_norm_sub_inv_sub_inv_one_rpow_compl {q : ℝ} (hq : 1 < q) :
    IntegrableOn (fun x : ℂ ↦ ‖(0 - x)⁻¹ - (1 - x)⁻¹‖ ^ q) (closedBall 0 2)ᶜ := by
  have hpow : IntegrableOn (fun x : ℂ ↦ ‖x‖ ^ (-2 * q)) (closedBall 0 2)ᶜ :=
    (integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) (by norm_num)).2
      (by rw [Complex.finrank_real_complex]; push_cast; linarith)
  refine (hpow.const_mul (2 ^ q)).mono
    ((measurable_sub_inv_sub_inv 0 1).norm.pow_const q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall.compl] with x hx
  have hx₂ : 2 < ‖x‖ := lt_of_not_ge (mem_closedBall_zero_iff.not.1 hx)
  have hxpos : 0 < ‖x‖ := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine (Real.rpow_le_rpow (norm_nonneg _)
    (norm_sub_inv_sub_inv_zero_one_le_of_two_le_norm hx₂.le) (by linarith)).trans_eq ?_
  have hbase : (‖x‖ ^ (2 : ℕ))⁻¹ = ‖x‖ ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hxpos.le]
    norm_num
  rw [hbase]
  simp only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hxpos.le _),
    ← Real.rpow_mul hxpos.le]

private theorem memLp_sub_inv_sub_inv_zero_one {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2) :
    MemLp (fun x : ℂ ↦ (0 - x)⁻¹ - (1 - x)⁻¹) (ENNReal.ofReal q) volume := by
  have hq : 0 < q := by linarith
  have hq₀ := (ENNReal.ofReal_pos.mpr hq).ne'
  have hq₂' : ENNReal.ofReal q < 2 := ENNReal.ofReal_lt_ofNat.2 hq₂
  have hlocal (w : ℂ) :
      MemLp (fun x : ℂ ↦ (w - x)⁻¹) (ENNReal.ofReal q) (volume.restrict (closedBall 0 2)) := by
    have hk := (memLp_truncatedCauchyKernel hq₂' (‖w‖ + 2)).comp_measurePreserving
      (volume.measurePreserving_sub_left w)
    refine (memLp_congr_ae ?_).1 (hk.restrict (closedBall 0 2))
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall] with x hx
    rw [Function.comp_apply, truncatedCauchyKernel_def, indicator_of_mem]
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (norm_sub_le w x).trans (add_le_add le_rfl hx)
  have hnear := (integrable_norm_rpow_iff
    ((measurable_sub_inv_sub_inv 0 1).aestronglyMeasurable) hq₀ ENNReal.ofReal_ne_top).2
      ((hlocal 0).sub (hlocal 1))
  rw [ENNReal.toReal_ofReal hq.le] at hnear
  apply (integrable_norm_rpow_iff ((measurable_sub_inv_sub_inv 0 1).aestronglyMeasurable)
    hq₀ ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal hq.le, ← integrableOn_univ, ← union_compl_self (closedBall (0 : ℂ) 2)]
  exact integrableOn_union.2 ⟨hnear, integrableOn_norm_sub_inv_sub_inv_one_rpow_compl hq₁⟩

/-- The seminorm of the difference of two Cauchy kernels is that of the unit-separation
difference times the distance between the poles to the power `2 / q.toReal - 1`. -/
theorem eLpNorm_sub_inv_sub_inv {z w : ℂ} (hzw : z ≠ w) (q : ℝ≥0∞) :
    eLpNorm (fun x : ℂ ↦ (z - x)⁻¹ - (w - x)⁻¹) q volume =
      ENNReal.ofReal (‖z - w‖ ^ (2 / q.toReal - 1)) *
        eLpNorm (fun x : ℂ ↦ (0 - x)⁻¹ - (1 - x)⁻¹) q volume := by
  set a := w - z with ha_def
  set r := ‖a‖ with hr_def
  set c : ℂ := a⁻¹ * (r : ℂ) with hc_def
  let u : ℂ → ℂ := fun x ↦ (0 - x)⁻¹ - (1 - x)⁻¹
  let v : ℂ → ℂ := c • (u ∘ (c • ·))
  have ha : a ≠ 0 := by rw [ha_def]; exact sub_ne_zero.mpr hzw.symm
  have hr : 0 < r := by rw [hr_def]; exact norm_pos_iff.2 ha
  have hc : ‖c‖ = 1 := by
    suffices ‖a‖⁻¹ * r = 1 by
      simpa only [hc_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
        using this
    rw [← hr_def, inv_mul_cancel₀ hr.ne']
  have hcoef : r⁻¹ • c = a⁻¹ := by
    rw [Complex.real_smul, Complex.ofReal_inv, hc_def]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne', ha]
  have hfun : (fun x : ℂ ↦ (z - x)⁻¹ - (w - x)⁻¹) =
      fun x : ℂ ↦ (1 * r ^ (-1 : ℝ)) • v (r⁻¹ • (x - z)) := by
    funext x
    have harg : c • (r⁻¹ • (x - z)) = a⁻¹ * (x - z) := by
      rw [smul_comm, ← smul_assoc, hcoef, smul_eq_mul]
    have hz : z - x = a * (0 - a⁻¹ * (x - z)) := by
      field_simp [ha]
      ring
    have hw : w - x = a * (1 - a⁻¹ * (x - z)) := by
      field_simp [ha]
      rw [ha_def]
      ring
    simp only [one_mul, Real.rpow_neg_one, v, Pi.smul_apply, Function.comp_apply]
    rw [harg, ← smul_assoc, hcoef, smul_eq_mul, mul_sub]
    simpa only [u, mul_inv] using congrArg₂ (fun b d : ℂ ↦ b⁻¹ - d⁻¹) hz hw
  have hu : AEStronglyMeasurable u (volume : Measure ℂ) :=
    (measurable_sub_inv_sub_inv 0 1).aestronglyMeasurable
  have hv : eLpNorm v q volume = eLpNorm u q volume := by
    simp only [v]
    rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving hu
      ((volume : Measure ℂ).measurePreserving_smul_of_norm_eq_one hc),
      ← ofReal_norm, hc, ENNReal.ofReal_one, one_mul]
  rw [hfun, Measure.eLpNorm_smul_comp_inv_smul_sub volume v zero_le_one hr (-1) z q, hv]
  have hrev : r = ‖z - w‖ := by rw [hr_def, ha_def, norm_sub_rev w z]
  simp [hrev, u, Complex.finrank_real_complex, sub_eq_add_neg, add_comm]

/-- For `1 < q < 2`, the difference of any two planar Cauchy kernels is in `L^q`. -/
theorem memLp_sub_inv_sub_inv {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2) (z w : ℂ) :
    MemLp (fun x : ℂ ↦ (z - x)⁻¹ - (w - x)⁻¹) (ENNReal.ofReal q) volume := by
  rcases eq_or_ne z w with rfl | hzw
  · simpa only [sub_self, Pi.zero_def] using
      (MemLp.zero : MemLp (0 : ℂ → ℂ) (ENNReal.ofReal q) volume)
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (by linarith))]
  rw [eLpNorm_sub_inv_sub_inv hzw]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (memLp_sub_inv_sub_inv_zero_one hq₁ hq₂).eLpNorm_lt_top


end TauCeti
