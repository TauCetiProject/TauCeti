/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Complex.DeBranges.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.IsolatedZero
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Boundary.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Product
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# The de Branges norm on the real line, and point evaluations

For an entire function `E`, the de Branges norm of `F` is the `L²` norm of `F / E` on the real line.
If `E` has no zeros in the upper half-plane, then point evaluations are bounded in the de Branges
norm, uniformly on compact subsets of `ℂ`.

Away from the real axis the second statement is the Cauchy point bound in `H²(ℂ₊)`, applied to
`F / E` or to its reflection, with a constant of order `|Im z|^{-1/2}`. The maximum principle for
`(z² - r²) F(z)` on the disc of radius `r` extends it across the axis: on the circle `|z| = r` the
factor `|z² - r²| = 2 r |Im z|` absorbs the singularity.

## Main results

* `TauCeti.MemDeBranges.deBrangesNorm_eq_eLpNorm`: `‖F‖_E = ‖F / E‖_{L²(ℝ)}`.
* `TauCeti.MemDeBranges.eLpNorm_withDensity_inv_norm_sq`: `‖F‖_{L²(dx / |E(x)|²)} = ‖F‖_E`.
* `TauCeti.MemDeBranges.integral_mul_conj_div_sq_eq_zero`: the integral of
  `F(x) conj(G(x)) / E(x)²` vanishes for any two members of the space.
* `TauCeti.MemDeBranges.integral_norm_sq_mul_re_div_sq_eq_zero`: the integral of
  `|F(x)|² Re(c / E(x)²)` vanishes for every complex constant `c`.
* `TauCeti.MemDeBranges.deBrangesNorm_conj`: Schwarz reflection is isometric.
* `TauCeti.exists_forall_norm_apply_le_mul_deBrangesNorm`: the locally uniform bound for point
  evaluations.

## References

* L. de Branges, *Hilbert spaces of entire functions*, Prentice–Hall, 1968, §19.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Real Topology

namespace TauCeti

variable {E F : ℂ → ℂ}

namespace MemDeBranges

/-- The quotient `F / E` has vertical boundary values `F(x) / E(x)` at almost every real `x`. -/
theorem ae_tendsto_div (hF : MemDeBranges E F) (hE : Differentiable ℂ E) :
    ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I) / E (x + y * I)) (𝓝[>] 0) (𝓝 (F x / E x)) := by
  rcases eq_or_ne E 0 with rfl | hE0
  · simp
  filter_upwards [hE.ae_ofReal_ne_zero hE0] with x hx
  have hF' := hF.differentiable.continuous
  have hE' := hE.continuous
  have h : ContinuousAt (fun y : ℝ ↦ F (x + y * I) / E (x + y * I)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hx)
  simpa using h.tendsto.mono_left nhdsWithin_le_nhds

/-- The restriction of `F / E` to the real line is square integrable. -/
theorem memLp_div_ofReal (hF : MemDeBranges E F) (hE : Differentiable ℂ E) :
    MemLp (fun x : ℝ ↦ F x / E x) 2 :=
  hF.memUpperHalfPlaneHardy_div.memLp_of_ae_tendsto_slice two_ne_zero (hF.ae_tendsto_div hE)

/-- **The de Branges norm is `(∫ |F(x) / E(x)|² dx)^{1/2}`**, an `L²` norm on the real line. -/
theorem deBrangesNorm_eq_eLpNorm (hF : MemDeBranges E F) (hE : Differentiable ℂ E) :
    deBrangesNorm E F = (eLpNorm (fun x : ℝ ↦ F x / E x) 2 volume).toReal := by
  rw [deBrangesNorm_def,
    hF.memUpperHalfPlaneHardy_div.upperHalfPlaneHardyNorm_eq_eLpNorm_of_ae_tendsto_slice
      (by norm_num) ENNReal.ofNat_ne_top (hF.ae_tendsto_div hE)]

/-- The de Branges norm, as an extended nonnegative real, is the `L²` seminorm of `F / E` on the
real line. -/
theorem ofReal_deBrangesNorm_eq_eLpNorm (hF : MemDeBranges E F) (hE : Differentiable ℂ E) :
    ENNReal.ofReal (deBrangesNorm E F) = eLpNorm (fun x : ℝ ↦ F x / E x) 2 volume := by
  rw [hF.deBrangesNorm_eq_eLpNorm hE, ENNReal.ofReal_toReal (hF.memLp_div_ofReal hE).eLpNorm_ne_top]

/-- **The de Branges norm is the norm of `L²(dx / |E(x)|²)`**: for `F` in the de Branges space of
an entire function `E`, `‖F‖_{L²(dx / |E(x)|²)} = ‖F‖_E`. -/
theorem eLpNorm_withDensity_inv_norm_sq (hF : MemDeBranges E F) (hE : Differentiable ℂ E) :
    eLpNorm (fun x : ℝ ↦ F x) 2
        (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (‖E x‖ ^ 2)⁻¹) =
      ENNReal.ofReal (deBrangesNorm E F) := by
  rw [TauCeti.eLpNorm_withDensity_inv_norm_sq (f := fun x : ℝ ↦ F x) (e := fun x : ℝ ↦ E x)
    (hF.differentiable.continuous.comp continuous_ofReal).aestronglyMeasurable
    (hE.continuous.comp continuous_ofReal).aestronglyMeasurable,
    hF.ofReal_deBrangesNorm_eq_eLpNorm hE]

/-- Schwarz reflection preserves the de Branges norm. -/
theorem deBrangesNorm_conj (hF : MemDeBranges E F) (hE : Differentiable ℂ E) :
    deBrangesNorm E (fun z ↦ conj (F (conj z))) = deBrangesNorm E F := by
  rw [hF.conj.deBrangesNorm_eq_eLpNorm hE, hF.deBrangesNorm_eq_eLpNorm hE,
    eLpNorm_congr_norm_ae (hF.conj.memLp_div_ofReal hE).aestronglyMeasurable
      (hF.memLp_div_ofReal hE).aestronglyMeasurable (.of_forall fun x ↦ by simp)]

/-- Evaluation at a lower-half-plane point is bounded by the de Branges norm, by reflection. -/
theorem norm_apply_sq_le_of_im_neg (hF : MemDeBranges E F) (hE : Differentiable ℂ E) {z : ℂ}
    (hEz : E (conj z) ≠ 0) (hz : z.im < 0) :
    ‖F z‖ ^ 2 ≤ ‖E (conj z)‖ ^ 2 * (deBrangesNorm E F ^ 2 / (4 * π * -z.im)) := by
  have h := hF.conj.norm_apply_sq_le hEz (by simpa using hz)
  rw [hF.deBrangesNorm_conj hE] at h
  simpa using h

/-- For `F` and `G` in the de Branges space of an entire function `E`, the integral of
`F(x) conj(G(x)) / E(x)²` over the real line is zero. -/
theorem integral_mul_conj_div_sq_eq_zero {G : ℂ → ℂ}
    (hF : MemDeBranges E F) (hG : MemDeBranges E G) (hE : Differentiable ℂ E) :
    ∫ x : ℝ, F x * conj (G x) / E x ^ 2 = 0 := by
  simpa only [conj_ofReal, div_mul_div_comm, sq] using
    hF.memUpperHalfPlaneHardy_div.integral_mul_eq_zero hG.conj.memUpperHalfPlaneHardy_div
      (hF.ae_tendsto_div hE) (hG.conj.ae_tendsto_div hE)

/-- For `F` in the de Branges space of an entire function `E` and any complex constant `c`,
the integral of `|F(x)|² Re(c / E(x)²)` over the real line is zero. -/
theorem integral_norm_sq_mul_re_div_sq_eq_zero
    (hF : MemDeBranges E F) (hE : Differentiable ℂ E) (c : ℂ) :
    ∫ x : ℝ, ‖F x‖ ^ 2 * (c / E x ^ 2).re = 0 := by
  let G := fun x : ℝ ↦ F x * conj (F x) / E x ^ 2
  have hG : Integrable G := by
    simpa only [G, Pi.mul_def, conj_ofReal, div_mul_div_comm, sq] using
      (hF.memLp_div_ofReal hE).integrable_mul (hF.conj.memLp_div_ofReal hE)
  have hzero : ∫ x, G x = 0 := hF.integral_mul_conj_div_sq_eq_zero hF hE
  calc
    _ = ∫ x, reCLM (c * G x) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have h : c * G x = (↑(‖F x‖ ^ 2) : ℂ) * (c / E x ^ 2) := by
        unfold G
        rw [mul_conj', ofReal_pow, ← mul_div_assoc, mul_comm c, mul_div_assoc]
      dsimp only
      rw [h, reCLM_apply, Complex.re_ofReal_mul]
    _ = 0 := by rw [reCLM.integral_comp_comm (hG.const_mul c), integral_const_mul, hzero,
      mul_zero, map_zero]

end MemDeBranges

/-- `|Im w| |F(w)|² ≤ (M ‖F‖_E)²` for a common bound `M` of `|E(w)|` and `|E(conj w)|`. -/
private theorem abs_im_mul_norm_apply_sq_le (hF : MemDeBranges E F) (hE : Differentiable ℂ E)
    (hE0 : ∀ z : ℂ, 0 < z.im → E z ≠ 0) {w : ℂ} {M : ℝ} (hM : ‖E w‖ ≤ M) (hM' : ‖E (conj w)‖ ≤ M) :
    |w.im| * ‖F w‖ ^ 2 ≤ (M * deBrangesNorm E F) ^ 2 := by
  set N := deBrangesNorm E F
  have key {e : ℂ} (he : ‖E e‖ ≤ M) {t : ℝ} (ht : 0 < t)
      (h : ‖F w‖ ^ 2 ≤ ‖E e‖ ^ 2 * (N ^ 2 / (4 * π * t))) : t * ‖F w‖ ^ 2 ≤ (M * N) ^ 2 := by
    have hpi : 1 ≤ 4 * π := by linarith [Real.two_le_pi]
    calc t * ‖F w‖ ^ 2 ≤ t * (M ^ 2 * (N ^ 2 / (4 * π * t))) := by
          gcongr
          exact h.trans (by gcongr)
      _ = (M * N) ^ 2 / (4 * π) := by field_simp
      _ ≤ (M * N) ^ 2 := div_le_self (by positivity) hpi
  rcases lt_trichotomy w.im 0 with h | h | h
  · rw [abs_of_neg h]
    exact key hM' (neg_pos.2 h) (hF.norm_apply_sq_le_of_im_neg hE (hE0 _ (by simpa using h)) h)
  · simp only [h, abs_zero, zero_mul]
    positivity
  · rw [abs_of_pos h]
    exact key hM h (hF.norm_apply_sq_le (hE0 w h) h)

/-- **Point evaluations are locally uniformly bounded**: if `E` has no zeros in the upper
half-plane, then on each disc `|z| ≤ R` every de Branges function satisfies `|F(z)| ≤ C ‖F‖_E`,
with `C` depending only on `E` and `R`. This includes the real points of the disc, also those
where `E` vanishes. -/
theorem exists_forall_norm_apply_le_mul_deBrangesNorm (hE : Differentiable ℂ E)
    (hE0 : ∀ z : ℂ, 0 < z.im → E z ≠ 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F, MemDeBranges E F → ∀ z : ℂ, ‖z‖ ≤ R → ‖F z‖ ≤ C * deBrangesNorm E F := by
  set r := 2 * |R| + 1
  have hr0 : 0 < r := by positivity
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    hE.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp [hr0.le]))
  refine ⟨2 * r * M * √r, by positivity, fun F hF z hz ↦ ?_⟩
  set N := deBrangesNorm E F
  have hN : 0 ≤ N := deBrangesNorm_nonneg E F
  -- Off the real axis, `|Im w| |F(w)|² ≤ M² N²` on the disc of radius `r`.
  have hoff (w : ℂ) (hw : ‖w‖ ≤ r) : |w.im| * ‖F w‖ ^ 2 ≤ (M * N) ^ 2 :=
    abs_im_mul_norm_apply_sq_le hF hE hE0 (hM w (by simpa using hw)) (hM _ (by simpa using hw))
  have hg : Differentiable ℂ fun w ↦ (w ^ 2 - r ^ 2) * F w :=
    ((differentiable_id.pow 2).sub_const _).mul hF.differentiable
  -- On the circle `|w| = r`, `|w² - r²| = 2 r |Im w|` absorbs the singularity at the real axis.
  have hb : ‖(z ^ 2 - r ^ 2) * F z‖ ≤ 2 * r * M * √r * N := by
    refine norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0 : ℂ)) (r := r))
      hg.diffContOnCl (fun w hw ↦ ?_) ?_
    · rw [frontier_ball _ hr0.ne', mem_sphere_zero_iff_norm] at hw
      have hw2 : ‖w ^ 2 - (r : ℂ) ^ 2‖ = 2 * r * |w.im| := by
        have h1 : (r : ℂ) ^ 2 = w * conj w := by rw [mul_conj', hw]
        have h2 : ‖w - conj w‖ = 2 * |w.im| := by simp [sub_conj]
        rw [h1, pow_two, ← mul_sub, norm_mul, hw, h2]
        ring
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [norm_mul, hw2]
      have him : |w.im| ≤ r := hw ▸ abs_im_le_norm w
      calc (2 * r * |w.im| * ‖F w‖) ^ 2
          = (2 * r) ^ 2 * |w.im| * (|w.im| * ‖F w‖ ^ 2) := by ring
        _ ≤ (2 * r) ^ 2 * r * (M * N) ^ 2 := by gcongr; exact hoff w hw.le
        _ = (2 * r) ^ 2 * √r ^ 2 * (M * N) ^ 2 := by rw [Real.sq_sqrt hr0.le]
        _ = (2 * r * M * √r * N) ^ 2 := by ring
    · rw [closure_ball _ hr0.ne', mem_closedBall_zero_iff]
      linarith [le_abs_self R, abs_nonneg R]
  have hz2 : 1 ≤ ‖z ^ 2 - (r : ℂ) ^ 2‖ := by
    have h1 : ‖(r : ℂ) ^ 2‖ - ‖z ^ 2‖ ≤ ‖z ^ 2 - (r : ℂ) ^ 2‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    rw [norm_pow, norm_pow, norm_real, Real.norm_of_nonneg hr0.le] at h1
    have h2 : ‖z‖ ^ 2 ≤ |R| ^ 2 := by gcongr; exact hz.trans (le_abs_self R)
    nlinarith [abs_nonneg R]
  calc ‖F z‖ ≤ ‖z ^ 2 - (r : ℂ) ^ 2‖ * ‖F z‖ := le_mul_of_one_le_left (norm_nonneg _) hz2
    _ ≤ _ := by rw [← norm_mul]; exact hb

end TauCeti
