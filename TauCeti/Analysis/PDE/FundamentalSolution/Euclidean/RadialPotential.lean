/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.ShellPotential
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Newton's theorem for radial densities

Let `Gₙ = TauCeti.newtonianKernel n` be the Newtonian kernel of `ℝⁿ`, `n ≥ 3`, and let `ωₙ` be the
volume of the unit ball. Newton's shell theorem (`TauCeti.integral_newtonianKernel_sub_smul_sphere`)
and integration in polar coordinates give Newton's theorem for a radial density: for `n ≥ 3` and
`y ↦ g ‖y‖` integrable,

`∫ Gₙ(x - y) g(‖y‖) dy = ∫ (n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n) g(‖y‖) dy`.

The mass inside the sphere through `x` acts as a point mass at the origin. Each shell of radius
`r > ‖x‖` contributes a constant at all points inside it, but the sum of the shells with `r > ‖x‖`
changes with `‖x‖`. For `x ≠ 0` both integrands are integrable, so both sides converge absolutely.
At `x = 0` the two integrands agree, but the potential can diverge: it converges absolutely
exactly when `y ↦ ‖y‖^(2 - n) g(‖y‖)` is integrable. If this fails, both sides are Lean's Bochner
integral of a function that is not integrable, which is `0`.

## The argument

For `x ≠ 0` the truncated kernel is at most `(n (n - 2) ωₙ)⁻¹ ‖x‖^(2 - n)`, so the right
integrand is integrable. On the sphere of radius `r > 0` both integrands have the sphere integral
`max(‖x‖, r)^(2 - n) g(r) / (n - 2)`, by the shell theorem. The same identity for `|g|` and
Tonelli's theorem on the product of the sphere and the half-line
(`TauCeti.integrable_iff_integrable_prod_toSphere`) make the left integrand integrable, and
integration in polar coordinates gives the equality. At `x = 0` the two integrands agree, so the
identity holds also when neither integrand is integrable: then both sides are `0`.

## Main statements

* `TauCeti.integrable_max_rpow_mul_radial`: for `x ≠ 0` the truncated integrand is integrable.
* `TauCeti.integrable_newtonianKernel_sub_mul_radial`: the potential integrand is integrable when
  the truncated integrand is integrable.
* `TauCeti.integral_newtonianKernel_mul_radial`: Newton's theorem for radial densities.
* `TauCeti.integral_newtonianKernel_mul_radial_of_integrable`: the same identity when the
  truncated integrand is integrable.
* `TauCeti.integral_newtonianKernel_mul_radial_eq_add`: the potential at `x` is that of the mass
  in the ball through `x`, placed at the origin, plus the integral of `Gₙ(y) g ‖y‖` over the
  exterior of that ball.
* `TauCeti.integral_newtonianKernel_mul_radial_of_forall_lt_eq_zero`: where the density vanishes
  beyond `‖x‖`, its potential at `x` is that of a point mass at the origin.

## References

* O. D. Kellogg, *Foundations of Potential Theory*, Springer, 1929, Ch. I, Section 4, pp. 6-8.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology

variable {n : ℕ}

/-- The potential of the uniform measure with density `g r` on the sphere of radius `r ≥ 0`,
against the Newtonian kernel and against the truncated kernel
`(n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n)`, agree: both are `max(‖x‖, r)^(2 - n) g(r) / (n - 2)`. -/
private theorem integral_toSphere_newtonianKernel_sub_smul_mul (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        newtonianKernel n (x - r • (θ : EuclideanSpace ℝ (Fin n))) *
          g ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ∂volume.toSphere =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
          max ‖x‖ ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (2 - (n : ℝ)) *
            g ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ∂volume.toSphere := by
  simp_rw [norm_smul_of_mem_sphere hr, integral_mul_const,
    integral_newtonianKernel_sub_smul_sphere hn x hr]
  rw [integral_const, smul_eq_mul,
    ← toSphere_real_univ_mul_inv_measureReal_ball_mul (n := n) (by omega)]
  ring

/-- For `x ≠ 0` the truncated kernel `(n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n)` is bounded by
`(n (n - 2) ωₙ)⁻¹ ‖x‖^(2 - n)`, so its product with an integrable radial density is integrable. -/
theorem integrable_max_rpow_mul_radial (hn : 3 ≤ n) {g : ℝ → ℝ}
    (hg : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖ := by
  have hc := (inv_mul_measureReal_ball_pos n hn).le
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : 2 - (n : ℝ) ≤ 0 := by linarith
  refine hg.bdd_mul (c := ((n : ℝ) * ((n : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ * ‖x‖ ^ (2 - (n : ℝ)))
    (continuous_const.mul (continuous_max_norm_rpow hx _)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg hc, Real.norm_of_nonneg (max_norm_rpow_pos hx _ y).le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx' (le_max_left _ _) hexp) hc

/-- At `x = 0` the two integrands of Newton's theorem for radial densities agree. -/
private theorem newtonianKernel_zero_sub_mul_radial (g : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    newtonianKernel n (0 - y) * g ‖y‖ =
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        max ‖(0 : EuclideanSpace ℝ (Fin n))‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖ := by
  rw [zero_sub, newtonianKernel_def, norm_neg, norm_zero, max_eq_right (norm_nonneg y)]

/-- If the truncated integrand `y ↦ (n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n) g ‖y‖` is
integrable, then the Newtonian potential integrand `y ↦ Gₙ(x - y) g ‖y‖` is integrable: in polar
coordinates the sphere integrals of their absolute values agree. At `x = 0` the two integrands
agree. -/
theorem integrable_newtonianKernel_sub_mul_radial (hn : 3 ≤ n) {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ newtonianKernel n (x - y) * g ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact hH.congr (ae_of_all _ fun y ↦ (newtonianKernel_zero_sub_mul_radial g y).symm)
  have hc := inv_mul_measureReal_ball_pos n hn
  have hw : ∀ y : EuclideanSpace ℝ (Fin n),
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) ≠ 0 := fun y ↦
    (mul_pos hc (max_norm_rpow_pos hx _ y)).ne'
  have hwc : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
      (((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)))⁻¹ :=
    (continuous_const.mul (continuous_max_norm_rpow hx _)).inv₀ hw
  have hHP := (integrable_iff_integrable_prod_toSphere _).1 hH
  rw [integrable_iff_integrable_prod_toSphere]
  refine (integrable_prod_iff' ?_).2 ⟨ae_of_all _ fun r ↦ ?_,
    ((integrable_prod_iff' hHP.aestronglyMeasurable).1 hHP).2.congr (ae_of_all _ fun r ↦ ?_)⟩
  · -- Divide the transported truncated integrand by its positive weight.
    refine ((((measurable_newtonianKernel n).comp (f := fun p : sphere (0 : EuclideanSpace ℝ
      (Fin n)) 1 × Ioi (0 : ℝ) ↦ x - (p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin n)))
      (by fun_prop)).mul (hwc.comp (f := fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      Ioi (0 : ℝ) ↦ (p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin n))) (by fun_prop)).measurable
      ).aestronglyMeasurable.mul hHP.aestronglyMeasurable).congr (ae_of_all _ fun p ↦ ?_)
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [mul_assoc, inv_mul_cancel_left₀ (hw _)]
  · simp_rw [norm_smul_of_mem_sphere r.property.le]
    exact (integrable_toSphere_newtonianKernel_sub_smul x r.property.le).mul_const _
  · simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (newtonianKernel_nonneg n hn _),
      abs_of_nonneg hc.le, abs_of_nonneg (Real.rpow_nonneg (le_max_of_le_left (norm_nonneg x)) _)]
    exact (integral_toSphere_newtonianKernel_sub_smul_mul (by omega) x (fun t ↦ |g t|)
      r.property.le).symm

/-- **Newton's theorem for radial densities, weighted form.** For `n ≥ 3`, if the truncated
integrand `y ↦ (n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n) g ‖y‖` is integrable, then the Newtonian
potential of the radial density `g ‖y‖` at `x` is its integral. The hypothesis holds for some
densities `g ‖y‖` that are not integrable, for example `g r = r⁻³` for `r > 1` and `0` elsewhere in
dimension `3`. At `x = 0` it is the absolute convergence of the potential. -/
theorem integral_newtonianKernel_mul_radial_of_integrable (hn : 3 ≤ n) {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖) :
    ∫ y, newtonianKernel n (x - y) * g ‖y‖ =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
          max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hK := integrable_newtonianKernel_sub_mul_radial hn hH
  rw [integral_eq_integral_Ioi_integral_toSphere _ hK,
    integral_eq_integral_Ioi_integral_toSphere _ hH]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    simp only [integral_toSphere_newtonianKernel_sub_smul_mul (by omega) x g (mem_Ioi.1 hr).le]

/-- **Newton's theorem for radial densities.** For `n ≥ 3` and `y ↦ g ‖y‖` integrable, the
Newtonian potential of the radial density `g ‖y‖` at `x` is the integral of the truncated kernel
`(n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n)` against it. The mass inside the sphere through `x` acts
as a point mass at the origin, and each shell of radius `r > ‖x‖` contributes a constant at all
points inside it.

For `x ≠ 0` both integrands are integrable. At `x = 0` the two integrands agree, but the potential
can diverge: it converges absolutely exactly when `y ↦ ‖y‖^(2 - n) g ‖y‖` is integrable. If this
fails, the identity is between Lean's Bochner integrals of a function that is not integrable, both
`0`. -/
theorem integral_newtonianKernel_mul_radial (hn : 3 ≤ n) {g : ℝ → ℝ}
    (hg : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, newtonianKernel n (x - y) * g ‖y‖ =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
          max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · congr 1 with y
    exact newtonianKernel_zero_sub_mul_radial g y
  exact integral_newtonianKernel_mul_radial_of_integrable hn
    (integrable_max_rpow_mul_radial hn hg hx)

/-- **Newton's theorem for radial densities, split at the sphere through `x`.** For `n ≥ 3` and
`y ↦ g ‖y‖` integrable, the Newtonian potential of the radial density `g ‖y‖` at `x` is
`Gₙ(x) ∫_{‖y‖ ≤ ‖x‖} g ‖y‖ dy + ∫_{‖y‖ > ‖x‖} Gₙ(y) g ‖y‖ dy`: the mass inside the sphere through
`x` acts as a point mass at the origin, and the mass outside acts at `x` as it does at the origin.
For `n = 0` and `n = 2` both sides are `0`. In dimension one the statement can fail when the first
moment of the density diverges. -/
theorem integral_newtonianKernel_mul_radial_eq_add (hn : n ≠ 1) {g : ℝ → ℝ}
    (hg : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, newtonianKernel n (x - y) * g ‖y‖ =
      newtonianKernel n x * (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖x‖, g ‖y‖) +
        ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖x‖)ᶜ, newtonianKernel n y * g ‖y‖ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 2 with rfl | hn2
  · simp
  have hn3 : 3 ≤ n := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rcases eq_or_ne x 0 with rfl | hx
  · simp [newtonianKernel_eq_of_norm_eq n (norm_neg _), restrict_compl_singleton]
  have hH := integrable_max_rpow_mul_radial hn3 hg hx
  rw [integral_newtonianKernel_mul_radial hn3 hg x,
    ← integral_add_compl (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
      (ε := ‖x‖)) hH, ← integral_const_mul]
  congr 1
  · refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
    simp only [max_eq_left (mem_closedBall_zero_iff.1 hy), newtonianKernel_def]
  · refine setIntegral_congr_fun measurableSet_closedBall.compl fun y hy ↦ ?_
    have hxy : ‖x‖ < ‖y‖ := by simpa using hy
    simp only [max_eq_right hxy.le, newtonianKernel_def]

/-- A radial density which vanishes beyond `‖x‖` has an integrable Newtonian potential integrand
at `x`, in every dimension. -/
private theorem integrable_newtonianKernel_sub_mul_radial_of_forall_lt_eq_zero {g : ℝ → ℝ}
    (hg : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hg0 : ∀ r, ‖x‖ < r → g r = 0) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ newtonianKernel n (x - y) * g ‖y‖ := by
  rcases le_or_gt 3 n with hn | hn
  · exact integrable_newtonianKernel_sub_mul_radial hn (integrable_max_rpow_mul_radial hn hg hx)
  -- In low dimensions the kernel is continuous, hence bounded on the ball carrying the density.
  have hc : Continuous fun y ↦ newtonianKernel n (x - y) :=
    (continuous_newtonianKernel_of_le_two (by omega)).comp (by fun_prop)
  have h := (hg.integrableOn (s := closedBall 0 ‖x‖)).continuousOn_mul hc.continuousOn
    (isCompact_closedBall 0 ‖x‖)
  refine h.integrable_of_forall_notMem_eq_zero fun y hy ↦ ?_
  rw [hg0 _ (by simpa using hy), mul_zero]

/-- **A radial density acts outside as a point mass.** If `g` vanishes beyond `‖x‖`, the Newtonian
potential of the density `g ‖y‖` at `x` is `Gₙ(x)` times the total mass, in every dimension. If
`y ↦ g ‖y‖` is not integrable, both sides are `0`. -/
theorem integral_newtonianKernel_mul_radial_of_forall_lt_eq_zero {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg0 : ∀ r, ‖x‖ < r → g r = 0) :
    ∫ y, newtonianKernel n (x - y) * g ‖y‖ =
      newtonianKernel n x * ∫ y : EuclideanSpace ℝ (Fin n), g ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · -- The density vanishes off the origin.
    have h0 : ∀ᵐ y : EuclideanSpace ℝ (Fin n), newtonianKernel n (0 - y) * g ‖y‖ = 0 := by
      rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hE | hE
      · exact ae_of_all _ fun y ↦ by simp [Subsingleton.elim y 0]
      · filter_upwards [Measure.ae_ne volume 0] with y hy
        rw [hg0 _ (by simpa using hy), mul_zero]
    rw [integral_congr_ae h0, integral_zero, newtonianKernel_zero, zero_mul]
  by_cases hint : Integrable fun y ↦ newtonianKernel n (x - y) * g ‖y‖
  swap
  · have hg : ¬Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖ := fun hg ↦
      hint (integrable_newtonianKernel_sub_mul_radial_of_forall_lt_eq_zero hg hx hg0)
    rw [integral_undef hint, integral_undef hg, mul_zero]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨x, 0, hx⟩⟩
  rw [integral_eq_integral_Ioi_integral_toSphere _ hint, integral_fun_norm_addHaar volume,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc (Module.finrank ℝ _ : ℝ),
    ← Measure.toSphere_real_apply_univ, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 ≤ r := (mem_Ioi.1 hr).le
  simp_rw [norm_smul_of_mem_sphere hr0, integral_mul_const]
  rcases le_or_gt r ‖x‖ with hrx | hrx
  · simp only [integral_toSphere_newtonianKernel_sub_smul_of_le_norm hr0 hrx, smul_eq_mul]
    ring
  · simp [hg0 r hrx]

end TauCeti
