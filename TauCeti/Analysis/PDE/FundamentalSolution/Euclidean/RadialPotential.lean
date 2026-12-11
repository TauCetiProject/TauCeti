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
* `TauCeti.integrable_newtonianKernel_sub_mul_radial`: for `x ≠ 0` the potential integrand is
  integrable when the truncated integrand is integrable.
* `TauCeti.integral_newtonianKernel_mul_radial`: Newton's theorem for radial densities.
* `TauCeti.integral_newtonianKernel_mul_radial_of_integrable`: the same identity when the
  truncated integrand is integrable.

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

/-- For `n ≥ 3` the normalizing coefficient `(n (n - 2) ωₙ)⁻¹` of the Newtonian kernel is
positive. -/
private theorem inv_mul_measureReal_ball_pos (hn : 3 ≤ n) :
    0 < ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : (0 : ℝ) < n - 2 := by linarith
  exact inv_pos.2 (mul_pos (mul_pos hn0 hn2) (volume_real_unitBall_pos n))

/-- For `x ≠ 0` the truncated kernel `(n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n)` is bounded by
`(n (n - 2) ωₙ)⁻¹ ‖x‖^(2 - n)`, so its product with an integrable radial density is integrable. -/
theorem integrable_max_rpow_mul_radial (hn : 3 ≤ n) {g : ℝ → ℝ}
    (hg : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖ := by
  have hc := (inv_mul_measureReal_ball_pos hn).le
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : 2 - (n : ℝ) ≤ 0 := by linarith
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) :=
    (continuous_const.max continuous_norm).rpow_const fun y ↦
      Or.inl (hx'.trans_le (le_max_left _ _)).ne'
  refine hg.bdd_mul (c := ((n : ℝ) * ((n : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ * ‖x‖ ^ (2 - (n : ℝ)))
    (continuous_const.mul hcont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg hc,
    Real.norm_of_nonneg (Real.rpow_nonneg (hx'.le.trans (le_max_left _ _)) _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx' (le_max_left _ _) hexp) hc

/-- For `x ≠ 0`, if the truncated integrand `y ↦ (n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n) g ‖y‖` is
integrable, then the Newtonian potential integrand `y ↦ Gₙ(x - y) g ‖y‖` is integrable: in polar
coordinates the sphere integrals of their absolute values agree. -/
theorem integrable_newtonianKernel_sub_mul_radial (hn : 3 ≤ n) {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hH : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ newtonianKernel n (x - y) * g ‖y‖ := by
  have hc := inv_mul_measureReal_ball_pos hn
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hw : ∀ y : EuclideanSpace ℝ (Fin n),
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) ≠ 0 := fun y ↦
    (mul_pos hc (Real.rpow_pos_of_pos (hx'.trans_le (le_max_left _ _)) _)).ne'
  have hwc : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
      (((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)))⁻¹ :=
    (continuous_const.mul ((continuous_const.max continuous_norm).rpow_const fun y ↦
      Or.inl (hx'.trans_le (le_max_left _ _)).ne')).inv₀ hw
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
    exact (integrable_toSphere_newtonianKernel_sub_smul (by omega) x r.property.le).mul_const _
  · simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (newtonianKernel_nonneg hn _),
      abs_of_nonneg hc.le, abs_of_nonneg (Real.rpow_nonneg (le_max_of_le_left (norm_nonneg x)) _)]
    exact (integral_toSphere_newtonianKernel_sub_smul_mul (by omega) x (fun t ↦ |g t|)
      r.property.le).symm

/-- At `x = 0` the two integrands of Newton's theorem for radial densities agree. -/
private theorem integral_newtonianKernel_mul_radial_zero (g : ℝ → ℝ) :
    ∫ y, newtonianKernel n (0 - y) * g ‖y‖ =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
          max ‖(0 : EuclideanSpace ℝ (Fin n))‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖ := by
  congr 1 with y
  rw [zero_sub, newtonianKernel_def, norm_neg, norm_zero, max_eq_right (norm_nonneg y)]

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
  rcases eq_or_ne x 0 with rfl | hx
  · exact integral_newtonianKernel_mul_radial_zero g
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hK := integrable_newtonianKernel_sub_mul_radial hn hx hH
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
  · exact integral_newtonianKernel_mul_radial_zero g
  exact integral_newtonianKernel_mul_radial_of_integrable hn
    (integrable_max_rpow_mul_radial hn hg hx)

end TauCeti
