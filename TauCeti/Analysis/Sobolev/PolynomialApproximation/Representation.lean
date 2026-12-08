/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TauCeti.Analysis.Sobolev.PolynomialApproximation.AveragedTaylor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The Sobolev representation formula

Let `ψ` be a continuous compactly supported cutoff of integral one on a finite-dimensional real
normed space `E` of dimension `n`, and let `u` be `C^(m+1)` on an open set `Ω` such that the
segment from `x` to every point of `tsupport ψ` lies in `Ω`. Averaging the Taylor polynomials
`T^m_y u` against `ψ` leaves an error at `x` which is an integral of the top derivative of `u`
against an explicit kernel:

`u x - ∫ ψ(y) T^m_y u (x) dy = (1/m!) ∫_Ω k_ψ(x, z) D^(m+1) u(z) (x - z, …, x - z) dz`,

where the **representation kernel** is

`k_ψ(x, z) = ∫₀¹ t^(-(n+1)) ψ (x + t⁻¹ (z - x)) dt`.

The kernel `k_ψ(x, z)` vanishes unless `z` lies on a segment from `x` to a point of the support of
`ψ`, and if `|ψ| ≤ M` with the support of `ψ` in the closed ball of radius `R` about `x`, then
`|k_ψ(x, z)| ≤ M R^n / (n ‖x - z‖^n)` for `z ≠ x`. So the integrand of the formula at `z` is at
most `M R^n / n · ‖x - z‖^(m+1-n)` times the norm of the top derivative at `z`. For the
normalized ball bump of radius `ρ` on a domain star-shaped with respect to that ball and of
diameter at most `γ ρ`, the constant depends only on `n`, `γ` and the Haar measure of the unit
ball.

On Euclidean space, the averaged Taylor polynomial of an `Lᵖ` class with a `C^(m+1)`
representative is the average of the Taylor polynomials, so the formula expresses its error.

## Main declarations

* `TauCeti.representationKernel`: the kernel `k_ψ(x, z)`.
* `TauCeti.representationKernel_eq_zero_of_forall_notMem_segment`: its support.
* `TauCeti.abs_representationKernel_le`, `TauCeti.norm_representationKernel_smul_apply_le`: the
  bounds on the kernel and on the integrand of the formula.
* `TauCeti.abs_representationKernel_normed_ballBump_le`: the kernel bound for the normalized ball
  bump in terms of the chunkiness.
* `TauCeti.sub_integral_smul_taylorPolynomial_eq_integral_representationKernel`: the
  representation formula.
* `TauCeti.sub_averagedTaylorPolynomialLp_eq_integral_representationKernel`: the formula for the
  averaged Taylor polynomial on Euclidean space.

## References

* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer (2008), Proposition 4.2.8.
-/

public section

noncomputable section

open MeasureTheory Set Metric Module Filter Function
open scoped ENNReal Nat

namespace TauCeti

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **representation kernel** of a cutoff `ψ` on a real normed space of dimension `n`:
`k_ψ(x, z) = ∫₀¹ t^(-(n+1)) ψ (x + t⁻¹ (z - x)) dt`. It is the kernel of the Sobolev
representation formula for the error of the averaged Taylor polynomial. -/
def representationKernel (ψ : E → ℝ) (x z : E) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, (t ^ (finrank ℝ E + 1))⁻¹ * ψ (x + t⁻¹ • (z - x))

theorem representationKernel_def (ψ : E → ℝ) (x z : E) :
    representationKernel ψ x z =
      ∫ t in Ioc (0 : ℝ) 1, (t ^ (finrank ℝ E + 1))⁻¹ * ψ (x + t⁻¹ • (z - x)) :=
  (rfl)

/-- The representation kernel `k_ψ(x, z)` vanishes unless `z` lies on a segment from `x` to a
point of the support of `ψ`. -/
theorem representationKernel_eq_zero_of_forall_notMem_segment {ψ : E → ℝ} {x z : E}
    (hz : ∀ y ∈ support ψ, z ∉ segment ℝ x y) : representationKernel ψ x z = 0 := by
  rw [representationKernel_def]
  refine (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_).trans (integral_zero _ _)
  by_contra h
  refine hz _ (right_ne_zero_of_mul h) ?_
  rw [segment_eq_image']
  exact ⟨t, Ioc_subset_Icc_self ht, by simp [smul_smul, mul_inv_cancel₀ ht.1.ne']⟩

/-- If the support of `ψ` lies in the closed ball of radius `R` about `x`, a nonzero value of the
integrand of `representationKernel ψ x z` at the parameter `t > 0` forces `‖x - z‖ ≤ t R`. -/
private theorem norm_sub_le_mul_of_apply_ne_zero {ψ : E → ℝ} {R : ℝ} {x z : E}
    (hsupp : support ψ ⊆ closedBall x R) {t : ℝ} (ht : 0 < t) (h : ψ (x + t⁻¹ • (z - x)) ≠ 0) :
    ‖x - z‖ ≤ t * R := by
  have hmem := mem_closedBall.1 (hsupp h)
  rwa [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
    norm_sub_rev, inv_mul_le_iff₀ ht] at hmem

/-- The integrand of `representationKernel ψ x z` is at most `M t^(-(n+1))` for
`t ≥ ‖x - z‖ / R`, and vanishes below. -/
private theorem norm_representationKernel_integrand_le {ψ : E → ℝ} {M R : ℝ} {x z : E}
    (hM : ∀ y, ‖ψ y‖ ≤ M) (hR : 0 < R) (hsupp : support ψ ⊆ closedBall x R) {t : ℝ}
    (ht : 0 < t) :
    ‖(t ^ (finrank ℝ E + 1))⁻¹ * ψ (x + t⁻¹ • (z - x))‖ ≤
      M * (Ici (‖x - z‖ / R)).indicator (fun s ↦ s ^ (-(finrank ℝ E : ℝ) - 1)) t := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  by_cases hψt : ψ (x + t⁻¹ • (z - x)) = 0
  · rw [hψt, mul_zero, norm_zero]
    exact mul_nonneg hM0 (indicator_nonneg (fun s hs ↦ Real.rpow_nonneg
      ((div_nonneg (norm_nonneg _) hR.le).trans hs) _) t)
  have hct : ‖x - z‖ / R ≤ t :=
    (div_le_iff₀ hR).2 (norm_sub_le_mul_of_apply_ne_zero hsupp ht hψt)
  rw [indicator_of_mem hct, norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg ht.le,
    show -(finrank ℝ E : ℝ) - 1 = -((finrank ℝ E + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg ht.le, Real.rpow_natCast, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 (pow_nonneg ht.le _))

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Size of the representation kernel.** If `|ψ| ≤ M` and the support of `ψ` lies in the closed
ball of radius `R` about `x`, then `|k_ψ(x, z)| ≤ M R^n / (n ‖x - z‖^n)` for `z ≠ x`, where
`n ≥ 1` is the dimension. -/
theorem abs_representationKernel_le {ψ : E → ℝ} {M R : ℝ} {x z : E} (hM : ∀ y, ‖ψ y‖ ≤ M)
    (hR : 0 ≤ R) (hsupp : support ψ ⊆ closedBall x R) (hz : z ≠ x) :
    |representationKernel ψ x z| ≤
      M * R ^ finrank ℝ E / finrank ℝ E / ‖x - z‖ ^ finrank ℝ E := by
  set n := finrank ℝ E
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 finrank_pos
  have hr : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.symm)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  rcases hR.eq_or_lt with rfl | hR
  · -- For `R = 0` the integrand vanishes identically.
    rw [representationKernel_def, setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 0)
      fun t ht ↦ by
        by_contra h
        have := norm_sub_le_mul_of_apply_ne_zero hsupp ht.1 (right_ne_zero_of_mul h)
        rw [mul_zero] at this
        exact hr.not_ge this]
    simp [zero_pow (Nat.cast_ne_zero.1 hn.ne' : n ≠ 0)]
  set c := ‖x - z‖ / R
  have hc : 0 < c := div_pos hr hR
  have ha : (-(n : ℝ) - 1) < -1 := by linarith
  have hg : Integrable (fun t ↦ M * (Ici c).indicator (fun s ↦ s ^ (-(n : ℝ) - 1)) t) := by
    refine ((integrable_indicator_iff measurableSet_Ici).2 ?_).const_mul M
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt ha hc
  calc
    _ = ‖∫ t in Ioc (0 : ℝ) 1, (t ^ (n + 1))⁻¹ * ψ (x + t⁻¹ • (z - x))‖ := by
      rw [representationKernel_def, Real.norm_eq_abs]
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, M * (Ici c).indicator (fun s ↦ s ^ (-(n : ℝ) - 1)) t :=
      norm_integral_le_of_norm_le hg.integrableOn ((ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun t ht ↦ norm_representationKernel_integrand_le hM hR hsupp ht.1))
    _ ≤ ∫ t, M * (Ici c).indicator (fun s ↦ s ^ (-(n : ℝ) - 1)) t :=
      setIntegral_le_integral hg (Eventually.of_forall fun t ↦ mul_nonneg hM0
        (indicator_nonneg (fun s hs ↦ Real.rpow_nonneg (hc.le.trans hs) _) t))
    _ = M * (c ^ (-(n : ℝ)) / n) := by
      rw [integral_const_mul, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        integral_Ioi_rpow_of_lt ha hc]
      congr 1
      rw [show -(n : ℝ) - 1 + 1 = -n by ring, neg_div_neg_eq]
    _ = _ := by
      simp only [c]
      rw [Real.div_rpow hr.le hR.le, Real.rpow_neg hr.le, Real.rpow_neg hR.le, Real.rpow_natCast,
        Real.rpow_natCast]
      field_simp

/-- **Size of the integrand of the representation formula.** Under the hypotheses of
`TauCeti.abs_representationKernel_le`, the kernel applied to an `(m+1)`-linear map `G` at
`x - z` is at most `M R^n / n · ‖x - z‖^(m+1-n) · ‖G‖` for `z ≠ x`. -/
theorem norm_representationKernel_smul_apply_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ψ : E → ℝ} {M R : ℝ} {x z : E} {m : ℕ} (hM : ∀ y, ‖ψ y‖ ≤ M)
    (hR : 0 ≤ R) (hsupp : support ψ ⊆ closedBall x R) (hz : z ≠ x)
    (G : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ E) F) :
    ‖representationKernel ψ x z • G (fun _ ↦ x - z)‖ ≤
      M * R ^ finrank ℝ E / finrank ℝ E * ‖x - z‖ ^ ((m : ℤ) + 1 - finrank ℝ E) * ‖G‖ := by
  have hr : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.symm)
  have hG : ‖G (fun _ ↦ x - z)‖ ≤ ‖G‖ * ‖x - z‖ ^ (m + 1) := by
    simpa using G.le_opNorm fun _ ↦ x - z
  rw [norm_smul, Real.norm_eq_abs, zpow_sub₀ hr.ne', zpow_add_one₀ hr.ne', zpow_natCast,
    zpow_natCast, ← pow_succ]
  calc
    _ ≤ M * R ^ finrank ℝ E / finrank ℝ E / ‖x - z‖ ^ finrank ℝ E *
        (‖G‖ * ‖x - z‖ ^ (m + 1)) :=
      mul_le_mul (abs_representationKernel_le hM hR hsupp hz) hG (norm_nonneg _)
        (by have := (norm_nonneg _).trans (hM x); positivity)
    _ = _ := by ring

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The representation kernel of the normalized ball bump.** Let `Ω` be bounded and star-shaped
with respect to every point of the ball of radius `ρ > 0` about `x₀`, with `diam Ω ≤ γ ρ`. For
`x ∈ Ω` and `z ≠ x`, the kernel of `(ballBump x₀ hρ).normed μ` satisfies
`|k(x, z)| ≤ (4 γ)^n / (n μ(B(0, 1))) · ‖x - z‖^(-n)`, where `n ≥ 1` is the dimension. -/
theorem abs_representationKernel_normed_ballBump_le {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {x₀ : E} {ρ γ : ℝ} (hρ : 0 < ρ) (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y Ω)
    (hdiam : diam Ω ≤ γ * ρ) {x z : E} (hx : x ∈ Ω) (hz : z ≠ x) :
    |representationKernel ((ballBump x₀ hρ).normed μ) x z| ≤
      (4 * γ) ^ finrank ℝ E / (finrank ℝ E * μ.real (ball (0 : E) 1)) /
        ‖x - z‖ ^ finrank ℝ E := by
  set n := finrank ℝ E
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 finrank_pos
  have hball : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ 0 one_pos
  have hr : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.symm)
  have hsupp : support ((ballBump x₀ hρ).normed μ) ⊆ closedBall x (diam Ω) := fun y hy ↦ by
    have hyΩ := (hstar y (tsupport_normed_ballBump_subset_ball μ x₀ hρ
      (subset_tsupport _ hy))).mem ⟨x, hx⟩
    exact mem_closedBall.2 (dist_le_diam_of_mem hb hyΩ hx)
  refine (abs_representationKernel_le (fun y ↦ (norm_normed_ballBump_le μ x₀ hρ y)) diam_nonneg
    hsupp hz).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hγ : diam Ω / ρ ≤ γ := (div_le_iff₀ hρ).2 hdiam
  have heq : 4 ^ n / μ.real (ball (0 : E) 1) * ρ ^ (-(n : ℝ)) * diam Ω ^ n / n =
      (4 * (diam Ω / ρ)) ^ n / (n * μ.real (ball (0 : E) 1)) := by
    rw [Real.rpow_neg hρ.le, Real.rpow_natCast, mul_pow, div_pow]
    field_simp
  rw [heq]
  gcongr

end Kernel

section Formula

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Ω : Set E} {u : E → F} {ψ : E → ℝ} {x : E} {m : ℕ}
  {D : E → ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ E) F}

/-- The integrand of the averaged Taylor remainder: the weight `ψ y` times the top-order term at
the point of parameter `t` on the segment from `x` to the centre `y`. -/
private def segmentIntegrand (D : E → ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ E) F)
    (ψ : E → ℝ) (x y : E) (t : ℝ) : F :=
  ψ y • (t ^ m • D (x + t • (y - x)) (fun _ ↦ x - y))

/-- The integrand of the representation formula before integrating out `t`: the integrand of
`representationKernel ψ x w` times the top-order term at `w`. -/
private def kernelIntegrand (D : E → ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ E) F)
    (ψ : E → ℝ) (x : E) (t : ℝ) (w : E) : F :=
  ((t ^ (finrank ℝ E + 1))⁻¹ * ψ (x + t⁻¹ • (w - x))) • D w (fun _ ↦ x - w)

private theorem add_smul_sub_eq_homothety (x y : E) (t : ℝ) :
    x + t • (y - x) = AffineMap.homothety x t y := by
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- The substitution `w = x + t • (y - x)`, of Jacobian `t ^ n`, carries `segmentIntegrand` to
`kernelIntegrand`. -/
private theorem segmentIntegrand_eq (D : E → ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ E) F)
    (ψ : E → ℝ) (x y : E) {t : ℝ} (ht : t ≠ 0) :
    segmentIntegrand D ψ x y t = t ^ finrank ℝ E • kernelIntegrand D ψ x t (x + t • (y - x)) := by
  have hy : x + t⁻¹ • (x + t • (y - x) - x) = y := by simp [smul_smul, inv_mul_cancel₀ ht]
  have hv : x - (x + t • (y - x)) = t • (x - y) := by module
  have hscale := (D (x + t • (y - x))).map_smul_univ (fun _ ↦ t) (fun _ ↦ x - y)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hscale
  simp only [segmentIntegrand, kernelIntegrand, hy, hv, hscale, smul_smul]
  congr 1
  field_simp
  ring

/-- At a nonzero parameter `t`, `kernelIntegrand` vanishes off the image of `tsupport ψ` under the
homothety of ratio `t` about `x`. -/
private theorem kernelIntegrand_eq_zero {t : ℝ} (ht : t ≠ 0) {w : E}
    (hw : w ∉ (fun y ↦ x + t • (y - x)) '' tsupport ψ) : kernelIntegrand D ψ x t w = 0 := by
  by_contra h
  refine hw ⟨x + t⁻¹ • (w - x),
    subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_smul h)), ?_⟩
  simp [smul_smul, mul_inv_cancel₀ ht]

private theorem image_subset_of_segment_subset
    (hseg : ∀ y ∈ tsupport ψ, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : (fun y ↦ x + t • (y - x)) '' tsupport ψ ⊆ Ω := by
  rintro _ ⟨y, hy, rfl⟩
  exact hseg y hy t (Ioc_subset_Icc_self ht)

private theorem segmentIntegrand_eq_zero {y : E} (hy : y ∉ tsupport ψ) (t : ℝ) :
    segmentIntegrand D ψ x y t = 0 := by
  simp [segmentIntegrand, image_eq_zero_of_notMem_tsupport hy]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

private theorem integrable_segmentIntegrand (hD : ContinuousOn D Ω) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ)
    (hseg : ∀ y ∈ tsupport ψ, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω) :
    Integrable (uncurry (segmentIntegrand D ψ x))
      ((μ.restrict (tsupport ψ)).prod (volume.restrict (Ioc 0 1))) := by
  have h1 : ContinuousOn (fun q : E × ℝ ↦ D (x + q.2 • (q.1 - x))) (tsupport ψ ×ˢ Icc 0 1) :=
    hD.comp (by fun_prop) fun q hq ↦ hseg q.1 hq.1 q.2 hq.2
  have hcont : ContinuousOn (uncurry (segmentIntegrand D ψ x)) (tsupport ψ ×ˢ Icc 0 1) :=
    (hψ.comp continuous_fst).continuousOn.smul
      ((continuous_snd.pow m).continuousOn.smul (h1.eval (by fun_prop)))
  rw [Measure.prod_restrict]
  exact (hcont.integrableOn_compact (hc.isCompact.prod isCompact_Icc)).mono_set
    (prod_mono le_rfl Ioc_subset_Icc_self)

/-- For each `t ∈ (0, 1]`, the substitution `w = x + t • (y - x)` carries the integral of
`segmentIntegrand` over the centres to the integral of `kernelIntegrand` over `Ω`. -/
private theorem setIntegral_segmentIntegrand_eq
    (hseg : ∀ y ∈ tsupport ψ, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫ y in tsupport ψ, segmentIntegrand D ψ x y t ∂μ = ∫ w in Ω, kernelIntegrand D ψ x t w ∂μ := by
  have ht0 := ht.1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ segmentIntegrand_eq_zero hy t,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ kernelIntegrand_eq_zero ht0.ne'
      fun hw' ↦ hw (image_subset_of_segment_subset hseg ht hw'),
    integral_congr_ae (Eventually.of_forall fun y ↦ segmentIntegrand_eq D ψ x y ht0.ne')]
  simp_rw [add_smul_sub_eq_homothety]
  rw [integral_smul, Measure.integral_comp_homothety, smul_smul, abs_of_pos (by positivity),
    mul_inv_cancel₀ (by positivity), one_smul]

/-- The norm version of `setIntegral_segmentIntegrand_eq`. -/
private theorem setIntegral_norm_segmentIntegrand_eq
    (hseg : ∀ y ∈ tsupport ψ, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫ y in tsupport ψ, ‖segmentIntegrand D ψ x y t‖ ∂μ =
      ∫ w in Ω, ‖kernelIntegrand D ψ x t w‖ ∂μ := by
  have ht0 := ht.1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [segmentIntegrand_eq_zero hy t, norm_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
      rw [kernelIntegrand_eq_zero ht0.ne' fun hw' ↦ hw (image_subset_of_segment_subset hseg ht hw'),
        norm_zero],
    integral_congr_ae (Eventually.of_forall fun y ↦ (by
      rw [segmentIntegrand_eq D ψ x y ht0.ne', norm_smul, Real.norm_of_nonneg (by positivity),
        ← smul_eq_mul] :
      ‖segmentIntegrand D ψ x y t‖ =
        t ^ finrank ℝ E • ‖kernelIntegrand D ψ x t (x + t • (y - x))‖))]
  simp_rw [add_smul_sub_eq_homothety]
  rw [integral_smul, Measure.integral_comp_homothety μ (fun w ↦ ‖kernelIntegrand D ψ x t w‖),
    smul_smul, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), one_smul]

private theorem integrable_kernelIntegrand (hΩ : IsOpen Ω) (hD : ContinuousOn D Ω)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hseg : ∀ y ∈ tsupport ψ, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω) :
    Integrable (uncurry (kernelIntegrand D ψ x))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (μ.restrict Ω)) := by
  have hcont : ContinuousOn (uncurry (kernelIntegrand D ψ x)) (Ioi 0 ×ˢ Ω) := by
    have h1 : ContinuousOn
        (fun q : ℝ × E ↦ (q.1 ^ (finrank ℝ E + 1))⁻¹ * ψ (x + q.1⁻¹ • (q.2 - x))) (Ioi 0 ×ˢ Ω) :=
      ((continuousOn_fst.pow _).inv₀ fun q (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ω) ↦
        pow_ne_zero _ (mem_Ioi.1 hq.1).ne').mul
        (hψ.comp_continuousOn (continuousOn_const.add ((continuousOn_fst.inv₀
          fun q (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ω) ↦ (mem_Ioi.1 hq.1).ne').smul
            (continuousOn_snd.sub continuousOn_const))))
    exact h1.smul ((hD.comp continuousOn_snd fun q (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ω) ↦ hq.2).eval
      (by fun_prop))
  have hmeas : AEStronglyMeasurable (uncurry (kernelIntegrand D ψ x))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (μ.restrict Ω)) := by
    rw [Measure.prod_restrict]
    exact (hcont.mono (prod_mono Ioc_subset_Ioi_self le_rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod hΩ.measurableSet)
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · -- For each `t`, the integrand is continuous on a compact subset of `Ω` and vanishes off it.
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hK : IsCompact ((fun y ↦ x + t • (y - x)) '' tsupport ψ) :=
      hc.isCompact.image (by fun_prop)
    have hKc : ContinuousOn (kernelIntegrand D ψ x t) ((fun y ↦ x + t • (y - x)) '' tsupport ψ) :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) fun w hw ↦
        ⟨ht.1, image_subset_of_segment_subset hseg ht hw⟩
    exact ((hKc.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero fun w hw ↦
      kernelIntegrand_eq_zero ht.1.ne' hw).restrict
  · -- The `L¹` norms in `w` are those of `segmentIntegrand` in `y`, integrable in `t`.
    refine (integrable_segmentIntegrand (μ := μ) hD hψ hc hseg).integral_norm_prod_right.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact setIntegral_norm_segmentIntegrand_eq hseg ht

variable [CompleteSpace F]

/-- **The Sobolev representation formula.** Let `ψ` be a continuous compactly supported cutoff
of integral one, and let `u` be `C^(m+1)` on an open set `Ω` containing the segment from `x` to
every point of `tsupport ψ`. Then the error at `x` of averaging the Taylor polynomials of degree
`m` of `u` against `ψ` is
`(1/m!) ∫_Ω k_ψ(x, z) D^(m+1) u(z) (x - z, …, x - z) dz`. -/
theorem sub_integral_smul_taylorPolynomial_eq_integral_representationKernel
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ (m + 1) u Ω) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ)
    (hseg : ∀ y ∈ tsupport ψ, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω)
    (hψ1 : ∫ y, ψ y ∂μ = 1) :
    u x - ∫ y, ψ y • taylorPolynomial m u y x ∂μ =
      (m ! : ℝ)⁻¹ • ∫ z in Ω, representationKernel ψ x z •
        iteratedFDeriv ℝ (m + 1) u z (fun _ ↦ x - z) ∂μ := by
  set S := tsupport ψ
  set D := iteratedFDeriv ℝ (m + 1) u
  have hSΩ : S ⊆ Ω := fun y hy ↦ by simpa using hseg y hy 1 (by simp)
  have hD : ContinuousOn D Ω := ContinuousOn.continuousOn_iteratedFDeriv hu hΩ le_rfl
  -- Since `∫ ψ = 1`, the error is the average of the Taylor remainders.
  have hLHS : u x - ∫ y, ψ y • taylorPolynomial m u y x ∂μ =
      ∫ y in S, ψ y • (u x - taylorPolynomial m u y x) ∂μ := by
    have hT : IntegrableOn (fun y ↦ ψ y • taylorPolynomial m u y x) S μ :=
      (hψ.continuousOn.smul ((continuousOn_taylorPolynomial_center hΩ
        (hu.of_le (by exact_mod_cast m.le_succ)) x).mono hSΩ)).integrableOn_compact hc
    have hconst : IntegrableOn (fun y ↦ ψ y • u x) S μ :=
      (hψ.continuousOn.smul continuousOn_const).integrableOn_compact hc
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
      fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]]
    simp_rw [smul_sub]
    rw [integral_sub hconst hT, integral_smul_const, setIntegral_tsupport, hψ1, one_smul]
  -- Each Taylor remainder is an integral along the segment from `x` to its centre.
  have htaylor : ∀ y ∈ S, ψ y • (u x - taylorPolynomial m u y x) =
      (m ! : ℝ)⁻¹ • ∫ t in Ioc (0 : ℝ) 1, segmentIntegrand D ψ x y t := by
    intro y hy
    rw [sub_taylorPolynomial_eq_integral_rev
      (fun t ht ↦ hu.contDiffAt (hΩ.mem_nhds (hseg y hy t ht))),
      intervalIntegral.integral_of_le zero_le_one, smul_comm, ← integral_smul]
    rfl
  -- Exchange the integrals, substitute `w = x + t • (y - x)`, and exchange back.
  calc
    _ = ∫ y in S, ψ y • (u x - taylorPolynomial m u y x) ∂μ := hLHS
    _ = ∫ y in S, (m ! : ℝ)⁻¹ • (∫ t in Ioc (0 : ℝ) 1, segmentIntegrand D ψ x y t) ∂μ :=
      setIntegral_congr_fun hc.isCompact.measurableSet htaylor
    _ = (m ! : ℝ)⁻¹ • ∫ y in S, (∫ t in Ioc (0 : ℝ) 1, segmentIntegrand D ψ x y t) ∂μ :=
      integral_smul _ _
    _ = (m ! : ℝ)⁻¹ • ∫ t in Ioc (0 : ℝ) 1, (∫ y in S, segmentIntegrand D ψ x y t ∂μ) := by
      rw [integral_integral_swap (integrable_segmentIntegrand hD hψ hc hseg)]
    _ = (m ! : ℝ)⁻¹ • ∫ t in Ioc (0 : ℝ) 1, (∫ w in Ω, kernelIntegrand D ψ x t w ∂μ) := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        setIntegral_segmentIntegrand_eq hseg ht]
    _ = (m ! : ℝ)⁻¹ • ∫ w in Ω, (∫ t in Ioc (0 : ℝ) 1, kernelIntegrand D ψ x t w) ∂μ := by
      rw [integral_integral_swap (integrable_kernelIntegrand hΩ hD hψ hc hseg)]
    _ = _ := by
      congr 1
      refine setIntegral_congr_fun hΩ.measurableSet fun w _ ↦ ?_
      rw [representationKernel_def, ← integral_smul_const]
      rfl

end Formula

section Euclidean

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Set (EuclideanSpace ℝ ι)} {u ψ : EuclideanSpace ℝ ι → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {m : ℕ}

/-- **The representation formula for the averaged Taylor polynomial.** On an open domain `Ω`,
star-convex about each point in the topological support of a compactly supported `C^m` cutoff `ψ`
of integral one, let the `Lᵖ` class `f` have a `C^(m+1)` representative `u`. Then at every
`x ∈ Ω` the error of the degree-`m` averaged Taylor polynomial of `f` is
`(1/m!) ∫_Ω k_ψ(x, z) D^(m+1) u(z) (x - z, …, x - z) dz`. -/
theorem sub_averagedTaylorPolynomialLp_eq_integral_representationKernel
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ (m + 1) u Ω) (hψ : ContDiff ℝ m ψ)
    (hc : HasCompactSupport ψ) (hstar : ∀ y ∈ tsupport ψ, StarConvex ℝ y Ω)
    (hψ1 : ∫ y, ψ y ∂μ = 1) {f : Lp ℝ p (μ.restrict Ω)}
    (hf : (f : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] u) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ Ω) :
    u x - (averagedTaylorPolynomialLp (μ.restrict Ω) p m ψ hψ hc f :
      EuclideanSpace ℝ ι → ℝ) x =
      (m ! : ℝ)⁻¹ * ∫ z in Ω, representationKernel ψ x z *
        iteratedFDeriv ℝ (m + 1) u z (fun _ ↦ x - z) ∂μ := by
  have hsΩ : tsupport ψ ⊆ Ω := fun y hy ↦ (hstar y hy).mem ⟨x, hx⟩
  rw [averagedTaylorPolynomialLp_restrict_eq_integral_taylorPolynomial p hψ hc hsΩ
    (fun y hy ↦ (hu.of_le (by exact_mod_cast m.le_succ)).contDiffAt (hΩ.mem_nhds (hsΩ hy))) hf]
  have hseg : ∀ y ∈ tsupport ψ, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := by
    intro y hy t ht
    apply (hstar y hy).segment_subset hx
    rw [segment_symm ℝ, segment_eq_image']
    exact mem_image_of_mem _ ht
  have hi : ∫ y, taylorPolynomial m u y x * ψ y ∂μ = ∫ y, ψ y • taylorPolynomial m u y x ∂μ := by
    simp_rw [smul_eq_mul, mul_comm (ψ _)]
  rw [hi]
  simpa only [smul_eq_mul] using
    sub_integral_smul_taylorPolynomial_eq_integral_representationKernel (μ := μ) hΩ hu
      hψ.continuous hc hseg hψ1

end Euclidean

end TauCeti
