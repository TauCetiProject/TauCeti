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

Let `Gₙ = TauCeti.newtonianKernel n` be the Newtonian kernel of `ℝⁿ`, and let `ωₙ` be the volume of
the unit ball. Newton's shell theorem (`TauCeti.integral_newtonianKernel_sub_smul_sphere`) and
integration in polar coordinates give Newton's theorem for a radial density:

`∫ Gₙ(x - y) g(‖y‖) dy = ∫ (n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n) g(‖y‖) dy`.

The mass inside the sphere through `x` acts as a point mass at the origin. Each shell of radius
`r > ‖x‖` contributes a constant at all points inside it, but the sum of the shells with `r > ‖x‖`
changes with `‖x‖`. The two integrands are integrable together. If they are not, both sides are
Lean's Bochner integral of a function that is not integrable, which is `0`. For `n ≥ 3`, `x ≠ 0` and
`y ↦ g ‖y‖` integrable both sides converge absolutely. At `x = 0` the two integrands agree, but the
potential can diverge: it converges absolutely exactly when `y ↦ ‖y‖^(2 - n) g(‖y‖)` is integrable.

## The argument

On the sphere of radius `r > 0` both integrands have the sphere integral
`max(‖x‖, r)^(2 - n) g(r) / (n - 2)`, by the shell theorem. Both kernels have the same constant
sign, so the same identity for `|g|` and Tonelli's theorem on the product of the sphere and the
half-line (`TauCeti.integrable_iff_integrable_prod_toSphere`) show that one integrand is integrable
exactly when the other is, and integration in polar coordinates gives the equality. For `n ≥ 3`
and `x ≠ 0` the truncated kernel is at most `(n (n - 2) ωₙ)⁻¹ ‖x‖^(2 - n)`, so an integrable
density makes the right integrand integrable.

## Main statements

* `TauCeti.integrable_max_rpow_mul_radial`: for `n ≥ 3`, `x ≠ 0` and an integrable density the
  truncated integrand is integrable.
* `TauCeti.integrable_newtonianKernel_sub_mul_radial_iff`: the potential integrand is integrable if
  and only if the truncated integrand is.
* `TauCeti.integral_newtonianKernel_mul_radial`: Newton's theorem for radial densities.
* `MeasureTheory.Integrable.integral_newtonianKernel_mul_radial_eq_add`: when the truncated
  integrand is integrable, the potential at `x` is that of the mass in the ball through `x`, placed
  at the origin, plus the integral of `Gₙ(y) g ‖y‖` over the exterior of that ball.
  `TauCeti.integral_newtonianKernel_mul_radial_eq_add` is the same identity for an integrable
  density.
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

/-- The integrals of the absolute values over the sphere of radius `r ≥ 0` agree as well: both
kernels have the constant sign of `c = (n (n - 2) ωₙ)⁻¹`, so the absolute values are the integrands
for the density `|c| / c * |g|`. -/
private theorem integral_toSphere_norm_newtonianKernel_sub_smul_mul (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖newtonianKernel n (x - r • (θ : EuclideanSpace ℝ (Fin n))) *
          g ‖r • (θ : EuclideanSpace ℝ (Fin n))‖‖ ∂volume.toSphere =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
          max ‖x‖ ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (2 - (n : ℝ)) *
            g ‖r • (θ : EuclideanSpace ℝ (Fin n))‖‖ ∂volume.toSphere := by
  have h (s : ℝ) := integral_toSphere_newtonianKernel_sub_smul_mul hn x (fun t ↦ s * |g t|) hr
  simp only [newtonianKernel_def] at h ⊢
  generalize ((n : ℝ) * ((n : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ = c at h ⊢
  have hsign (t u : ℝ) (ht : 0 ≤ t) : ‖c * t * u‖ = c * t * (|c| / c * |u|) := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg ht, Real.norm_eq_abs]
    field_simp
  simp only [hsign _ _ (Real.rpow_nonneg (norm_nonneg _) _),
    hsign _ _ (Real.rpow_nonneg (le_max_of_le_left (norm_nonneg x)) _)]
  exact h _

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

/-- Let `A` and `B` be measurable kernels, `A` nonzero almost everywhere, whose products with the
radial density `g ‖y‖` have the same sphere integrals in absolute value. If `y ↦ A y * g ‖y‖` is
integrable, so is `y ↦ B y * g ‖y‖`, by Tonelli's theorem in polar coordinates. -/
private theorem integrable_mul_radial_of_integral_toSphere_norm_eq
    {A B : EuclideanSpace ℝ (Fin n) → ℝ} {g : ℝ → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hA0 : ∀ᵐ y, A y ≠ 0)
    (hBi : ∀ r : ℝ, 0 ≤ r → Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      B (r • (θ : EuclideanSpace ℝ (Fin n)))) volume.toSphere)
    (hAB : ∀ r : ℝ, 0 ≤ r →
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖A (r • (θ : EuclideanSpace ℝ (Fin n))) *
          g ‖r • (θ : EuclideanSpace ℝ (Fin n))‖‖ ∂volume.toSphere =
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖B (r • (θ : EuclideanSpace ℝ (Fin n))) *
          g ‖r • (θ : EuclideanSpace ℝ (Fin n))‖‖ ∂volume.toSphere)
    (h : Integrable fun y ↦ A y * g ‖y‖) : Integrable fun y ↦ B y * g ‖y‖ := by
  have hP := (integrable_iff_integrable_prod_toSphere _).1 h
  rw [integrable_iff_integrable_prod_toSphere]
  refine (integrable_prod_iff' ?_).2 ⟨ae_of_all _ fun r ↦ ?_,
    ((integrable_prod_iff' hP.aestronglyMeasurable).1 hP).2.congr
      (ae_of_all _ fun r ↦ hAB r r.property.le)⟩
  · -- Divide the transported integrand by `A` and multiply it by `B`.
    refine (((hB.div hA).comp (f := fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) ↦
      (p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin n))) (by fun_prop)).aestronglyMeasurable.mul
        hP.aestronglyMeasurable).congr
          ((volume.ae_toSphere_prod_volumeIoiPow_of_ae hA0).mono fun p hp ↦ ?_)
    simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply]
    rw [← mul_assoc, div_mul_cancel₀ _ hp]
  · simp_rw [norm_smul_of_mem_sphere r.property.le]
    exact (hBi r r.property.le).mul_const _

/-- The Newtonian potential integrand `y ↦ Gₙ(x - y) g ‖y‖` of a radial density is integrable if and
only if the truncated integrand `y ↦ (n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n) g ‖y‖` is: in polar
coordinates the sphere integrals of their absolute values agree. At `x = 0` the two integrands
agree, and in dimensions `0` and `2` both are `0`. -/
theorem integrable_newtonianKernel_sub_mul_radial_iff {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ newtonianKernel n (x - y) * g ‖y‖) ↔
      Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
        ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
          max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [newtonianKernel_zero_sub_mul_radial]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 2 with rfl | hn2
  · simp
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨x, 0, hx⟩⟩
  have hK : Measurable fun y ↦ newtonianKernel n (x - y) :=
    (measurable_newtonianKernel n).comp (by fun_prop)
  have hT := (continuous_max_norm_rpow hx (2 - (n : ℝ))).const_mul
    ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  have hS (r : ℝ) (hr : 0 ≤ r) :=
    integral_toSphere_norm_newtonianKernel_sub_smul_mul (pos_of_ne_zero hn0) x g hr
  refine ⟨integrable_mul_radial_of_integral_toSphere_norm_eq hK hT.measurable ?_ (fun r _ ↦ ?_) hS,
    integrable_mul_radial_of_integral_toSphere_norm_eq hT.measurable hK (ae_of_all _ fun y ↦ ?_)
      (fun r hr ↦ integrable_toSphere_newtonianKernel_sub_smul x hr) fun r hr ↦ (hS r hr).symm⟩
  · filter_upwards [Measure.ae_ne volume x] with y hy
    exact newtonianKernel_ne_zero n hn2 (sub_ne_zero.2 hy.symm)
  · exact (hT.comp (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact mul_ne_zero (inv_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast hn0)
      (sub_ne_zero.2 (by exact_mod_cast hn2))) (volume_real_unitBall_pos n).ne'))
      (max_norm_rpow_pos hx _ y).ne'

/-- **Newton's theorem for radial densities.** In every dimension, the Newtonian potential of the
radial density `g ‖y‖` at `x` is the integral of the truncated kernel
`(n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n)` against it. The mass inside the sphere through `x` acts
as a point mass at the origin, and each shell of radius `r > ‖x‖` contributes a constant at all
points inside it.

The two integrands are integrable together
(`TauCeti.integrable_newtonianKernel_sub_mul_radial_iff`); if they are not, the identity is between
Lean's Bochner integrals, both `0`. For `n ≥ 3` and `x ≠ 0` they are integrable when `y ↦ g ‖y‖` is
(`TauCeti.integrable_max_rpow_mul_radial`), and for some densities that are not integrable, for
example `g r = r⁻³` for `r > 1` and `0` elsewhere in dimension `3`. At `x = 0` the potential can
diverge. -/
theorem integral_newtonianKernel_mul_radial (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, newtonianKernel n (x - y) * g ‖y‖ =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
          max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn : 0 < n := pos_of_ne_zero hn0
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
  by_cases hK : Integrable fun y ↦ newtonianKernel n (x - y) * g ‖y‖
  · rw [integral_eq_integral_Ioi_integral_toSphere _ hK,
      integral_eq_integral_Ioi_integral_toSphere _
        (integrable_newtonianKernel_sub_mul_radial_iff.1 hK)]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      simp only [integral_toSphere_newtonianKernel_sub_smul_mul hn x g (mem_Ioi.1 hr).le]
  · rw [integral_undef hK,
      integral_undef (integrable_newtonianKernel_sub_mul_radial_iff.not.1 hK)]

/-- **Newton's theorem for radial densities, split at the sphere through `x`, weighted form.** In
every dimension, if the truncated integrand
`y ↦ (n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n) g ‖y‖` is integrable, then the Newtonian potential of
the radial density `g ‖y‖` at `x` is
`Gₙ(x) ∫_{‖y‖ ≤ ‖x‖} g ‖y‖ dy + ∫_{‖y‖ > ‖x‖} Gₙ(y) g ‖y‖ dy`. For `n ≥ 3` the hypothesis holds for
some densities of infinite total mass, for example `g r = r⁻³` for `r > 1` and `0` elsewhere in
dimension `3`. -/
theorem _root_.MeasureTheory.Integrable.integral_newtonianKernel_mul_radial_eq_add {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖) :
    ∫ y, newtonianKernel n (x - y) * g ‖y‖ =
      newtonianKernel n x * (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖x‖, g ‖y‖) +
        ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖x‖)ᶜ, newtonianKernel n y * g ‖y‖ := by
  rw [integral_newtonianKernel_mul_radial,
    ← integral_add_compl (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
      (ε := ‖x‖)) hH, ← integral_const_mul]
  congr 1
  · refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
    simp only [max_eq_left (mem_closedBall_zero_iff.1 hy), newtonianKernel_def]
  · refine setIntegral_congr_fun measurableSet_closedBall.compl fun y hy ↦ ?_
    have hxy : ‖x‖ < ‖y‖ := by simpa using hy
    simp only [max_eq_right hxy.le, newtonianKernel_def]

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
  rcases eq_or_ne x 0 with rfl | hx
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    simp [newtonianKernel_eq_of_norm_eq n (norm_neg _), restrict_compl_singleton]
  exact (integrable_max_rpow_mul_radial hn3 hg hx).integral_newtonianKernel_mul_radial_eq_add

/-- **A radial density acts beyond its outer radius as a point mass.** If `g` vanishes beyond
`‖x‖`, the Newtonian potential of the density `g ‖y‖` at `x` is `Gₙ(x)` times the total mass, in
every dimension. If `y ↦ g ‖y‖` is not integrable, both sides are `0`. -/
theorem integral_newtonianKernel_mul_radial_of_forall_lt_eq_zero {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg0 : ∀ r, ‖x‖ < r → g r = 0) :
    ∫ y, newtonianKernel n (x - y) * g ‖y‖ =
      newtonianKernel n x * ∫ y : EuclideanSpace ℝ (Fin n), g ‖y‖ := by
  rw [integral_newtonianKernel_mul_radial, ← integral_const_mul]
  congr 1 with y
  rcases le_or_gt ‖y‖ ‖x‖ with hy | hy
  · rw [max_eq_left hy, newtonianKernel_def]
  · simp [hg0 _ hy]

end TauCeti
