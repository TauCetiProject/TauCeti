/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Representation.Jensen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.Harnack.Planar
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Exp.Jensen
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Exponential integrability of subharmonic functions of one complex variable

Let `r < R' < R` and let `v` be `C²` on a neighbourhood of the closed disc `closedBall c R`, with
`Δv ≥ 0` on the disc, `v ≤ 0` on its boundary circle and `v(c) ≥ -A`. Then `e^{-αv}` is integrable
on the inner disc `ball c r`, with a bound depending only on the three radii, for every `α` with
`α A ≤ log (R / R')`:

`∫_{ball c r} e^{-α v} ≤ 8π R'² (R / R') ^ ((R' + r) / (R' - r))`
(`TauCeti.setLIntegral_exp_neg_mul_le_of_laplacian_nonneg`).

Only the value of `v` at the centre enters, besides the radii: no bound on `v` from below is
assumed elsewhere. This is the one-variable estimate behind the exponential integrability of
plurisubharmonic functions in several variables, whose restrictions to complex lines are
subharmonic.

## The argument

* **The Riesz mass.** Jensen's formula at the centre bounds the mass of `Δv` on the intermediate
  disc: `log (R / R') ∫_{ball c R'} Δv ≤ 2π (m_R(v) - v(c))`, where `m_R(v)` is the circle average
  of `v` (`TauCeti.log_div_mul_setIntegral_laplacian_le`). With `m_R(v) ≤ 0` and `v(c) ≥ -A` the
  mass `M` satisfies `α M ≤ 2π`.
* **The harmonic part.** On the intermediate disc `v = h - q`, where `h` is the harmonic function
  with the boundary values of `v` and `q(t) = ∫ G(w, t) Δv(w) dw ≥ 0` is the Green potential of
  `Δv` (`TauCeti.eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian`). Since `h(c) ≥ v(c)`,
  Harnack's inequality for the nonnegative harmonic function `-h` bounds `-α h ≤ C_H log (R / R')`
  on the inner disc, with `C_H = (R' + r) / (R' - r)`.
* **The Green potential.** Jensen's inequality for `exp` against the probability density
  `Δv / M` (`MeasureTheory.ofReal_mul_exp_integral_mul_div_le_lintegral`) and the bound
  `G(w, t) ≤ (2π)⁻¹ log (2R' / |t - w|)` (`TauCeti.planarGreenKernelDisk_le`) give
  `M e^{α q(t)} ≤ ∫ (2R' / |t - w|) Δv(w) dw`, because `α M / 2π ≤ 1`. Integrating in `t` over the
  inner disc and exchanging the integrals, each `∫ |t - w|⁻¹ dt` is at most `4π R'`
  (`TauCeti.setLIntegral_ball_ofReal_inv_norm_sub`), and the mass `M` cancels.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, 2012, Chapter I, §4.B,
  Proposition 4.22, for the Green representation and Harnack's inequality on discs.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., 1990,
  Chapter IV, for exponential integrability of plurisubharmonic functions, which reduces to this
  one-variable estimate on complex lines.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter
open Real (circleAverage)
open scoped Real

variable {c : ℂ} {v : ℂ → ℝ}

/-! ### The Riesz mass on a smaller disc -/

/-- **The Riesz mass bound from Jensen's formula.** If `v` is `C²` on a neighbourhood of the closed
disc `closedBall c R` and `Δv ≥ 0` on the open disc, then for `0 ≤ R' ≤ R` the mass of `Δv` on the
smaller disc `ball c R'` is controlled by the gap between the circle average of `v` and its value
at the centre:

`log (R / R') ∫_{ball c R'} Δv ≤ 2π (circleAverage v c R - v(c))`. -/
theorem log_div_mul_setIntegral_laplacian_le {R' R : ℝ} (hR' : 0 ≤ R') (hR'R : R' ≤ R)
    (hv : ∀ x ∈ closedBall c R, ContDiffAt ℝ 2 v x) (hΔ : ∀ x ∈ ball c R, 0 ≤ Δ v x) :
    Real.log (R / R') * ∫ w in ball c R', Δ v w ≤ 2 * π * (circleAverage v c R - v c) := by
  have hR : 0 ≤ R := hR'.trans hR'R
  have hΔc : ContinuousOn (Δ v) (closedBall c R) := fun x hx ↦
    (hv x hx).continuousAt_laplacian.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hΔc
  -- The logarithmic weight is `2π` times the Green kernel with pole at the centre.
  have hint : IntegrableOn (fun w ↦ Real.log (R / ‖w - c‖) * Δ v w) (ball c R) := by
    have h := (integrableOn_planarGreenKernelDisk_mul (c := c) (ρ := R)
      ((hΔc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
      (fun w hw ↦ hB w (ball_subset_closedBall hw)) (mem_closedBall_self hR)).const_mul (2 * π)
    refine IntegrableOn.congr_fun h (fun w _ ↦ ?_) measurableSet_ball
    simp only [planarGreenKernelDisk_center_right]
    field_simp
  have hΔint : IntegrableOn (Δ v) (ball c R') :=
    (hΔc.integrableOn_compact (isCompact_closedBall c R)).mono_set
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hR'R))
  have hJ := eq_circleAverage_sub_setIntegral_log_mul_laplacian hR hv
  calc Real.log (R / R') * ∫ w in ball c R', Δ v w
      = ∫ w in ball c R', Real.log (R / R') * Δ v w := (integral_const_mul _ _).symm
    _ ≤ ∫ w in ball c R', Real.log (R / ‖w - c‖) * Δ v w := by
        refine integral_mono_ae (hΔint.const_mul _) (hint.mono_set (ball_subset_ball hR'R)) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (volume.ae_ne c)] with w hw hwc
        have hd : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hwc)
        have hwR' : ‖w - c‖ < R' := mem_ball_iff_norm.1 hw
        refine mul_le_mul_of_nonneg_right (Real.log_le_log (div_pos (by linarith) (by linarith))
          (div_le_div_of_nonneg_left hR hd hwR'.le)) (hΔ w (ball_subset_ball hR'R hw))
    _ ≤ ∫ w in ball c R, Real.log (R / ‖w - c‖) * Δ v w := by
        refine setIntegral_mono_set hint ?_ (Eventually.of_forall (ball_subset_ball hR'R))
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (volume.ae_ne c)] with w hw hwc
        have hd : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hwc)
        exact mul_nonneg (Real.log_nonneg ((one_le_div hd).2 (mem_ball_iff_norm.1 hw).le))
          (hΔ w hw)
    _ = 2 * π * (circleAverage v c R - v c) := by
        rw [hJ]
        field_simp
        ring

/-- **The Riesz mass is small.** If moreover `v ≤ 0` on the circle `sphere c R`, `v(c) ≥ -A`,
`0 < R' < R`, `0 ≤ α` and `α A ≤ log (R / R')`, then `α ∫_{ball c R'} Δv ≤ 2π`. -/
private theorem mul_setIntegral_laplacian_le_two_mul_pi {R' R A α : ℝ} (hR' : 0 < R')
    (hR'R : R' < R) (hv : ∀ x ∈ closedBall c R, ContDiffAt ℝ 2 v x)
    (hΔ : ∀ x ∈ ball c R, 0 ≤ Δ v x) (hv0 : ∀ x ∈ sphere c R, v x ≤ 0) (hA : -A ≤ v c)
    (hα : 0 ≤ α) (hαA : α * A ≤ Real.log (R / R')) :
    α * ∫ w in ball c R', Δ v w ≤ 2 * π := by
  have hR : 0 ≤ R := by linarith
  have havg : circleAverage v c R ≤ 0 := by
    have h := Real.circleAverage_mono (ContinuousOn.circleIntegrable hR fun x hx ↦
        (hv x (sphere_subset_closedBall hx)).continuousAt.continuousWithinAt)
      (circleIntegrable_const 0 c R) fun x hx ↦ hv0 x (by rwa [abs_of_nonneg hR] at hx)
    rwa [Real.circleAverage_const] at h
  have h1 : Real.log (R / R') * ∫ w in ball c R', Δ v w ≤ 2 * π * A :=
    (log_div_mul_setIntegral_laplacian_le hR'.le hR'R.le hv hΔ).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  refine le_of_mul_le_mul_left ?_ (Real.log_pos ((one_lt_div hR').2 hR'R))
  calc Real.log (R / R') * (α * ∫ w in ball c R', Δ v w)
      = α * (Real.log (R / R') * ∫ w in ball c R', Δ v w) := by ring
    _ ≤ α * (2 * π * A) := mul_le_mul_of_nonneg_left h1 hα
    _ = 2 * π * (α * A) := by ring
    _ ≤ 2 * π * Real.log (R / R') := mul_le_mul_of_nonneg_left hαA (by positivity)
    _ = Real.log (R / R') * (2 * π) := by ring

/-! ### The three estimates -/

/-- The bound for a function at most `K` on the inner disc: its integral is at most `π r² K`, and
`π r² ≤ 8π R'²`. -/
private theorem setLIntegral_ofReal_le_of_forall_le {r R' K : ℝ} (hr : 0 ≤ r) (hrR' : r ≤ R')
    (hK : 0 ≤ K) {F : ℂ → ℝ} (hF : ∀ t ∈ ball c r, F t ≤ K) :
    ∫⁻ t in ball c r, ENNReal.ofReal (F t) ≤ ENNReal.ofReal (8 * π * R' ^ 2 * K) := by
  refine (setLIntegral_mono' measurableSet_ball fun t ht ↦ ENNReal.ofReal_le_ofReal
    (hF t ht)).trans ?_
  rw [setLIntegral_const, Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hK]
  have hr2 : r ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ hr hrR' 2
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hK Real.pi_pos.le, sq_nonneg R'])

/-- **The harmonic part.** On the intermediate disc write `v = h - q`, with `h` harmonic and `q` the
Green potential of `Δv`. If `v ≤ 0` on the circle `sphere c R'` and `v(c) ≥ -A`, Harnack's
inequality for `-h ≥ 0` gives, at every point `t` of the inner disc `ball c r`,
`-α v(t) ≤ C_H L + α q(t)` with `C_H = (R' + r) / (R' - r)`, whenever `0 ≤ α` and `α A ≤ L`. -/
private theorem neg_mul_le_mul_add_mul_setIntegral {r R' A α L : ℝ} (hrR' : r < R')
    (hv : ∀ x ∈ closedBall c R', ContDiffAt ℝ 2 v x) (hΔ : ∀ x ∈ ball c R', 0 ≤ Δ v x)
    (hv0 : ∀ x ∈ sphere c R', v x ≤ 0) (hA : -A ≤ v c) (hα : 0 ≤ α) (hαA : α * A ≤ L)
    {t : ℂ} (ht : t ∈ ball c r) :
    -α * v t ≤ (R' + r) / (R' - r) * L +
      α * ∫ w in ball c R', planarGreenKernelDisk c R' w t * Δ v w := by
  have hd : ‖t - c‖ < r := mem_ball_iff_norm.1 ht
  have hR' : 0 < R' := (norm_nonneg _).trans_lt (hd.trans hrR')
  have hCH : 0 ≤ (R' + r) / (R' - r) := div_nonneg (by linarith [norm_nonneg (t - c)])
    (by linarith)
  obtain ⟨h, hh, hhc, hhv⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (c := c) (r := R') (g := v) fun y hy ↦
      (hv y (sphere_subset_closedBall hy)).continuousAt.continuousWithinAt
  have hrep := fun a (ha : a ∈ closedBall c R') ↦
    eq_sub_setIntegral_planarGreenKernelDisk_mul_laplacian hv hh hhc hhv ha
  -- The Green potential of `Δv ≥ 0` is nonnegative, so `h(c) ≥ v(c) ≥ -A`.
  have hq : 0 ≤ ∫ w in ball c R', planarGreenKernelDisk c R' w c * Δ v w := by
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (volume.ae_ne c)] with w hw hwc
    exact mul_nonneg (planarGreenKernelDisk_nonneg (mem_ball_iff_norm.1 hw).le
      (by simpa using hR'.le) (Ne.symm hwc)) (hΔ w hw)
  have hhA : -h c ≤ A := by linarith [hrep c (mem_closedBall_self hR'.le)]
  -- Harnack's inequality for the nonnegative harmonic function `-h`.
  have hcl : HarmonicContOnCl (-h) (ball c R') :=
    ⟨hh.neg, by rw [closure_ball c hR'.ne']; exact hhc.neg⟩
  have hnn : ∀ z ∈ sphere c R', 0 ≤ (-h) z := fun z hz ↦ by
    simpa [hhv hz] using hv0 z hz
  have hht : t ∈ ball c R' := ball_subset_ball hrR'.le ht
  have hH := (hcl.harnack_inequality_center_of_nonneg_on_sphere hnn hht).2
  have hc0 : 0 ≤ (-h) c := hcl.nonneg_of_nonneg_on_sphere hnn (mem_ball_self hR')
  have hfac : (R' + ‖t - c‖) / (R' - ‖t - c‖) ≤ (R' + r) / (R' - r) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [norm_nonneg (t - c)]
  have h1 : -h t ≤ (R' + r) / (R' - r) * A := by
    have := hH.trans (mul_le_mul_of_nonneg_right hfac hc0)
    have := mul_le_mul_of_nonneg_left hhA hCH
    simp only [Pi.neg_apply] at *
    linarith
  have h2 : α * -h t ≤ (R' + r) / (R' - r) * L :=
    calc α * -h t ≤ α * ((R' + r) / (R' - r) * A) := mul_le_mul_of_nonneg_left h1 hα
      _ = (R' + r) / (R' - r) * (α * A) := by ring
      _ ≤ (R' + r) / (R' - r) * L := mul_le_mul_of_nonneg_left hαA hCH
  rw [hrep t (ball_subset_closedBall hht)]
  linarith

/-- **The Green potential.** For a density `g ≥ 0` on `ball c R'`, continuous on the closed disc,
with mass `M` and `α M ≤ 2π`, Jensen's inequality and the logarithmic bound on the Green kernel
give `M e^{α q(t)} ≤ 2R' ∫ |t - w|⁻¹ g(w) dw` at every point `t` of the closed disc, where
`q(t) = ∫ G(w, t) g(w) dw` is the Green potential of `g`. -/
private theorem ofReal_mul_exp_mul_setIntegral_le {R' α : ℝ} {g : ℂ → ℝ}
    (hgc : ContinuousOn g (closedBall c R')) (hg : ∀ w ∈ ball c R', 0 ≤ g w) (hα : 0 ≤ α)
    (hαM : α * ∫ w in ball c R', g w ≤ 2 * π) {t : ℂ} (ht : t ∈ closedBall c R') :
    ENNReal.ofReal ((∫ w in ball c R', g w) *
        Real.exp (α * ∫ w in ball c R', planarGreenKernelDisk c R' w t * g w)) ≤
      ENNReal.ofReal (2 * R') *
        ∫⁻ w in ball c R', ENNReal.ofReal ‖t - w‖⁻¹ * ENNReal.ofReal (g w) := by
  set M := ∫ w in ball c R', g w
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_ball hg
  obtain ⟨B, hB⟩ := (isCompact_closedBall c R').exists_bound_of_continuousOn hgc
  have hgm : AEStronglyMeasurable g (volume.restrict (ball c R')) :=
    (hgc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hGg : IntegrableOn (fun w ↦ α * M * planarGreenKernelDisk c R' w t * g w) (ball c R') :=
    IntegrableOn.congr_fun ((integrableOn_planarGreenKernelDisk_mul hgm
      (fun w hw ↦ hB w (ball_subset_closedBall hw)) ht).const_mul (α * M))
      (fun w _ ↦ by simp only [mul_assoc]) measurableSet_ball
  have hJ := ofReal_mul_exp_integral_mul_div_le_lintegral (μ := volume.restrict (ball c R'))
    (f := fun w ↦ α * M * planarGreenKernelDisk c R' w t)
    (ae_restrict_of_forall_mem measurableSet_ball hg) hGg
  have hleft : M * Real.exp (α * ∫ w in ball c R', planarGreenKernelDisk c R' w t * g w) =
      M * Real.exp ((∫ w in ball c R', α * M * planarGreenKernelDisk c R' w t * g w) / M) := by
    rcases eq_or_ne M 0 with hM | hM
    · simp [hM]
    · simp_rw [mul_assoc α, mul_assoc M, integral_const_mul]
      field_simp
  rw [hleft]
  refine hJ.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (volume.ae_ne t)] with w hw hwt
  have hw' : ‖w - c‖ ≤ R' := (mem_ball_iff_norm.1 hw).le
  have ht' : ‖t - c‖ ≤ R' := mem_closedBall_iff_norm.1 ht
  have hd : 0 < ‖t - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hwt))
  have htw : ‖t - w‖ ≤ 2 * R' := by
    have := norm_sub_le_norm_sub_add_norm_sub t c w
    rw [norm_sub_rev c w] at this
    linarith
  have hL : 0 ≤ Real.log (2 * R' / ‖t - w‖) := Real.log_nonneg ((one_le_div hd).2 htw)
  have hαM' : α * M * (2 * π)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith
  -- `α M G(w, t) ≤ (α M / 2π) log (2R' / |t - w|) ≤ log (2R' / |t - w|)`.
  have hexp : α * M * planarGreenKernelDisk c R' w t ≤ Real.log (2 * R' / ‖t - w‖) :=
    calc α * M * planarGreenKernelDisk c R' w t
        ≤ α * M * ((2 * π)⁻¹ * Real.log (2 * R' / ‖t - w‖)) :=
          mul_le_mul_of_nonneg_left (planarGreenKernelDisk_le hw' ht') (mul_nonneg hα hM0)
      _ = α * M * (2 * π)⁻¹ * Real.log (2 * R' / ‖t - w‖) := by ring
      _ ≤ Real.log (2 * R' / ‖t - w‖) := mul_le_of_le_one_left hL hαM'
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (inv_nonneg.2 (norm_nonneg _)))]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hg w hw))
  calc Real.exp (α * M * planarGreenKernelDisk c R' w t)
      ≤ Real.exp (Real.log (2 * R' / ‖t - w‖)) := Real.exp_le_exp.2 hexp
    _ = 2 * R' * ‖t - w‖⁻¹ := by
        rw [Real.exp_log (div_pos (by linarith) hd), div_eq_mul_inv]

/-- **Exchanging the integrals.** Against a density `g ≥ 0` on `ball c R'`, the potential of the
kernel `|t - w|⁻¹` integrates over the smaller disc `ball c r` to at most `4π R'` times the mass of
`g`. -/
private theorem lintegral_lintegral_ofReal_inv_norm_sub_mul_le {r R' : ℝ} (hrR' : r ≤ R')
    {g : ℂ → ℝ} (hg : AEMeasurable g (volume.restrict (ball c R'))) :
    ∫⁻ t in ball c r, ∫⁻ w in ball c R', ENNReal.ofReal ‖t - w‖⁻¹ * ENNReal.ofReal (g w) ≤
      ENNReal.ofReal (4 * π * R') * ∫⁻ w in ball c R', ENNReal.ofReal (g w) := by
  have hm : AEMeasurable
      (Function.uncurry fun t w ↦ ENNReal.ofReal ‖t - w‖⁻¹ * ENNReal.ofReal (g w))
      ((volume.restrict (ball c r)).prod (volume.restrict (ball c R'))) :=
    (measurable_fst.sub measurable_snd).norm.inv.ennreal_ofReal.aemeasurable.mul
      hg.ennreal_ofReal.comp_snd
  rw [lintegral_lintegral_swap hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  gcongr ?_ * _
  -- The inner disc lies in the disc of radius `2R'` about `w`.
  have hsub : ball c r ⊆ ball w (2 * R') := fun t ht ↦ by
    have := norm_sub_le_norm_sub_add_norm_sub t c w
    rw [mem_ball_iff_norm] at ht ⊢
    rw [norm_sub_rev c w] at this
    linarith [mem_ball_iff_norm.1 hw]
  calc ∫⁻ t in ball c r, ENNReal.ofReal ‖t - w‖⁻¹
      ≤ ∫⁻ t in ball w (2 * R'), ENNReal.ofReal ‖t - w‖⁻¹ := lintegral_mono_set hsub
    _ = ENNReal.ofReal (4 * π * R') := by
        rw [setLIntegral_ball_ofReal_inv_norm_sub]
        ring_nf

/-- **Integrating the Green potential bound.** For a density `g ≥ 0` on `ball c R'`, continuous
on the closed disc, with mass `M` and `α M ≤ 2π`, and its Green potential `q`, the function
`K e^{α q}` has integral at most `8π R'² K` over every smaller disc `ball c r`. -/
private theorem setLIntegral_ofReal_mul_exp_mul_setIntegral_le {r R' α K : ℝ} (hr : 0 ≤ r)
    (hrR' : r ≤ R') (hK : 0 ≤ K) {g : ℂ → ℝ} (hgc : ContinuousOn g (closedBall c R'))
    (hg : ∀ w ∈ ball c R', 0 ≤ g w) (hα : 0 ≤ α) (hαM : α * ∫ w in ball c R', g w ≤ 2 * π) :
    ∫⁻ t in ball c r, ENNReal.ofReal
        (K * Real.exp (α * ∫ w in ball c R', planarGreenKernelDisk c R' w t * g w)) ≤
      ENNReal.ofReal (8 * π * R' ^ 2 * K) := by
  set M := ∫ w in ball c R', g w
  have hgi : IntegrableOn g (ball c R') :=
    (hgc.integrableOn_compact (isCompact_closedBall c R')).mono_set ball_subset_closedBall
  have hg' : 0 ≤ᵐ[volume.restrict (ball c R')] g := ae_restrict_of_forall_mem measurableSet_ball hg
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_ball hg
  rcases hM0.eq_or_lt with hM | hM
  · -- A density of mass zero vanishes almost everywhere, and so does its Green potential.
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hg' hgi).1 hM.symm
    refine setLIntegral_ofReal_le_of_forall_le hr hrR' hK fun t _ ↦ ?_
    rw [integral_congr_ae (hae.mono fun w hw ↦ by simp [hw] :
      (fun w ↦ planarGreenKernelDisk c R' w t * g w) =ᵐ[_] fun _ ↦ 0)]
    simp
  have hgm : AEMeasurable g (volume.restrict (ball c R')) :=
    (hgc.mono ball_subset_closedBall).aemeasurable measurableSet_ball
  calc ∫⁻ t in ball c r, ENNReal.ofReal
        (K * Real.exp (α * ∫ w in ball c R', planarGreenKernelDisk c R' w t * g w))
      ≤ ∫⁻ t in ball c r, ENNReal.ofReal (K * M⁻¹) * (ENNReal.ofReal (2 * R') *
          ∫⁻ w in ball c R', ENNReal.ofReal ‖t - w‖⁻¹ * ENNReal.ofReal (g w)) := by
        refine setLIntegral_mono' measurableSet_ball fun t ht ↦ ?_
        rw [show K * Real.exp (α * ∫ w in ball c R', planarGreenKernelDisk c R' w t * g w) =
            K * M⁻¹ * (M * Real.exp (α * ∫ w in ball c R', planarGreenKernelDisk c R' w t * g w))
            by field_simp, ENNReal.ofReal_mul (by positivity)]
        gcongr
        exact ofReal_mul_exp_mul_setIntegral_le hgc hg hα hαM
          (ball_subset_closedBall (ball_subset_ball hrR' ht))
    _ = ENNReal.ofReal (K * M⁻¹) * ENNReal.ofReal (2 * R') * ∫⁻ t in ball c r,
          ∫⁻ w in ball c R', ENNReal.ofReal ‖t - w‖⁻¹ * ENNReal.ofReal (g w) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    _ ≤ ENNReal.ofReal (K * M⁻¹) * ENNReal.ofReal (2 * R') *
          (ENNReal.ofReal (4 * π * R') * ∫⁻ w in ball c R', ENNReal.ofReal (g w)) := by
        gcongr
        exact lintegral_lintegral_ofReal_inv_norm_sub_mul_le hrR' hgm
    _ = ENNReal.ofReal (8 * π * R' ^ 2 * K) := by
        have hR' : 0 ≤ R' := hr.trans hrR'
        rw [← ofReal_integral_eq_lintegral_ofReal hgi hg', ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring

/-! ### The one-variable estimate -/

/-- **Exponential integrability of subharmonic functions of one complex variable.** Let
`r < R' < R` and let `v` be `C²` on a neighbourhood of the closed disc `closedBall c R`, with
`Δv ≥ 0` on the open disc, `v ≤ 0` on the circle `sphere c R` and `v(c) ≥ -A`. Then for every `α`
with `α A ≤ log (R / R')`,

`∫_{ball c r} e^{-α v} ≤ 8π R'² (R / R') ^ ((R' + r) / (R' - r))`.

The bound depends only on the radii. For `A > 0` the admissible exponents are
`α ≤ log (R / R') / A`. -/
theorem setLIntegral_exp_neg_mul_le_of_laplacian_nonneg {r R' R A α : ℝ} (hrR' : r < R')
    (hR'R : R' < R) (hv : ∀ x ∈ closedBall c R, ContDiffAt ℝ 2 v x)
    (hΔ : ∀ x ∈ ball c R, 0 ≤ Δ v x) (hv0 : ∀ x ∈ sphere c R, v x ≤ 0) (hA : -A ≤ v c)
    (hαA : α * A ≤ Real.log (R / R')) :
    ∫⁻ t in ball c r, ENNReal.ofReal (Real.exp (-α * v t)) ≤
      ENNReal.ofReal (8 * π * R' ^ 2 * (R / R') ^ ((R' + r) / (R' - r))) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hR' : 0 < R' := hr.trans hrR'
  set K := (R / R') ^ ((R' + r) / (R' - r)) with hK
  have hRR' : 1 < R / R' := (one_lt_div hR').2 hR'R
  have hK1 : 1 ≤ K := Real.one_le_rpow hRR'.le (div_nonneg (by linarith) (by linarith))
  -- By the maximum principle `v ≤ 0` on the closed disc.
  have hle : ∀ x ∈ closedBall c R, v x ≤ 0 :=
    (ContDiffOn.subharmonicOn_of_laplacian_nonneg
      (fun x hx ↦ (hv x (ball_subset_closedBall hx)).contDiffWithinAt) isOpen_ball
      hΔ).le_of_le_sphere (fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt)
      (harmonicOnNhd_const 0) continuousOn_const hv0
  rcases le_or_gt α 0 with hα | hα
  · -- For `α ≤ 0` the integrand is at most `1`.
    refine setLIntegral_ofReal_le_of_forall_le hr.le hrR'.le (by linarith) fun t ht ↦ ?_
    refine (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hle t ?_))).trans
      hK1
    exact ball_subset_closedBall (ball_subset_ball (hrR'.trans hR'R).le ht)
  have hvR' : ∀ x ∈ closedBall c R', ContDiffAt ℝ 2 v x := fun x hx ↦
    hv x (closedBall_subset_closedBall hR'R.le hx)
  have hΔR' : ∀ x ∈ ball c R', 0 ≤ Δ v x := fun x hx ↦ hΔ x (ball_subset_ball hR'R.le hx)
  have hΔc : ContinuousOn (Δ v) (closedBall c R') := fun x hx ↦
    (hvR' x hx).continuousAt_laplacian.continuousWithinAt
  set M := ∫ w in ball c R', Δ v w
  have hαM : α * M ≤ 2 * π :=
    mul_setIntegral_laplacian_le_two_mul_pi hR' hR'R hv hΔ hv0 hA hα.le hαA
  -- Pointwise, `e^{-α v(t)} ≤ K e^{α q(t)}` with `q` the Green potential of `Δv`.
  have hpt : ∀ t ∈ ball c r, Real.exp (-α * v t) ≤
      K * Real.exp (α * ∫ w in ball c R', planarGreenKernelDisk c R' w t * Δ v w) := by
    intro t ht
    have := neg_mul_le_mul_add_mul_setIntegral hrR' hvR' hΔR'
      (fun x hx ↦ hle x (closedBall_subset_closedBall hR'R.le (sphere_subset_closedBall hx)))
      hA hα.le hαA ht
    rw [hK, Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [mul_comm (Real.log (R / R')) ((R' + r) / (R' - r))])
  exact (setLIntegral_mono' measurableSet_ball fun t ht ↦ ENNReal.ofReal_le_ofReal
    (hpt t ht)).trans (setLIntegral_ofReal_mul_exp_mul_setIntegral_le hr.le hrR'.le
      (by linarith) hΔc hΔR' hα.le hαM)

end TauCeti
