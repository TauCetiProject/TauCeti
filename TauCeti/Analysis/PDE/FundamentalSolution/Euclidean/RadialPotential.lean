/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Normed.MulAction

/-!
# Newton's theorems for spherical shells and radial densities

Let `Gₙ = TauCeti.newtonianKernel n` be the Newtonian kernel of `ℝⁿ`, `n ≥ 3`, and let `σ` be the
surface measure `volume.toSphere` on the unit sphere `S`, of total mass `n ωₙ`. Newton's shell
theorem gives the potential of the uniform measure on the sphere of radius `R ≥ 0` in closed form:

`∫_S Gₙ(x - R θ) dσ(θ) = max(‖x‖, R)^(2 - n) / (n - 2)`.

Outside the shell the potential is that of the total mass `σ(S)` at the centre, and inside the
shell it is constant. The two open cases `R < ‖x‖` and `‖x‖ < R` are
`TauCeti.integral_toSphere_newtonianKernel_sub_smul_of_lt_norm` and
`TauCeti.integral_toSphere_newtonianKernel_sub_smul_of_norm_lt`. This file adds the case of a point
on the shell, `‖x‖ = R > 0`, and assembles the closed form.

Integration in polar coordinates then gives Newton's theorem for a radial density: for `n ≥ 3`
and `y ↦ g ‖y‖` integrable,

`∫ Gₙ(x - y) g(‖y‖) dy = ∫ (n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n) g(‖y‖) dy`.

The mass inside the sphere through `x` acts as a point mass at the origin. Each shell of radius
`r > ‖x‖` contributes a constant at all points inside it, but the sum of the shells with `r > ‖x‖`
changes with `‖x‖`. For `x ≠ 0` both integrands are integrable, so both sides converge absolutely.
At `x = 0` the two integrands agree, but the potential can diverge: it converges absolutely
exactly when `y ↦ ‖y‖^(2 - n) g(‖y‖)` is integrable. If this fails, both sides are Lean's Bochner
integral of a function that is not integrable, which is `0`.

## The argument on the shell

For `‖x‖ = s > 0` and `t > 1` the point `t x` is outside the shell, so
`∫_S Gₙ(t x - s θ) dσ(θ) = σ(S) Gₙ(t x) = t^(2 - n) σ(S) Gₙ(x)`. For `t > 1` the displacement
`t x - s θ` is not zero and its norm increases with `t`, so `Gₙ(t x - s θ)` increases as `t`
decreases to `1`. At `t = 1` the displacement is zero for `θ = x / s`, and `Gₙ(t x - s θ)`
tends to `Gₙ(x - s θ)` for every `θ ≠ x / s`. The point `x / s` is null for `σ`
(`MeasureTheory.Measure.toSphere_singleton`), and the monotone convergence theorem gives the value
`σ(S) Gₙ(x)` on the shell.

## The argument for a radial density

For `x ≠ 0` the truncated kernel is at most `(n (n - 2) ωₙ)⁻¹ ‖x‖^(2 - n)`, so the right
integrand is integrable. On the sphere of radius `r > 0` both integrands have the sphere integral
`max(‖x‖, r)^(2 - n) g(r) / (n - 2)`, by the shell theorem. The same identity for `|g|` and
Tonelli's theorem on the product of the sphere and the half-line
(`TauCeti.integrable_iff_integrable_prod_toSphere`) make the left integrand integrable, and
integration in polar coordinates gives the equality. At `x = 0` the two integrands agree, so the
identity holds also when neither integrand is integrable: then both sides are `0`.

## Main statements

* `TauCeti.integral_toSphere_newtonianKernel_sub_smul_of_norm_eq`: Newton's theorem for a point on
  the shell.
* `TauCeti.integral_toSphere_newtonianKernel_sub_smul_of_le_norm`: Newton's theorem on and outside
  the shell.
* `TauCeti.integral_newtonianKernel_sub_smul_sphere`: Newton's shell theorem in closed form.
* `TauCeti.integral_newtonianKernel_mul_radial`: Newton's theorem for radial densities.

## References

* O. D. Kellogg, *Foundations of Potential Theory*, Springer, 1929, Ch. I, Section 4, pp. 6-8.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology

variable {n : ℕ}

/-- Along the ray `u ↦ u • a`, `u ≥ 1`, the kernel with a pole `b` of norm at most `‖a‖`
decreases: `‖u • a - b‖` increases with `u`. The displacement `u • a - b` at the smaller
parameter must not be zero, because the kernel is `0` at the pole. -/
private theorem newtonianKernel_smul_sub_le {a b : EuclideanSpace ℝ (Fin n)}
    (hab : ‖b‖ ≤ ‖a‖) {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hne : u • a - b ≠ 0) :
    newtonianKernel n (v • a - b) ≤ newtonianKernel n (u • a - b) := by
  rcases eq_or_ne n 2 with rfl | hn
  · simp
  have hab' : inner ℝ a b ≤ ‖a‖ ^ 2 :=
    (real_inner_le_norm a b).trans (by nlinarith [norm_nonneg a, norm_nonneg b])
  have hnorm : ‖u • a - b‖ ≤ ‖v • a - b‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
      norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_left,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 huv) (show 0 ≤ (u + v) * ‖a‖ ^ 2 - 2 * inner ℝ a b by
      nlinarith [mul_nonneg (show 0 ≤ u + v - 2 by linarith) (sq_nonneg ‖a‖)])]
  rcases hnorm.lt_or_eq with h | h
  · exact (newtonianKernel_lt_newtonianKernel_of_norm_lt n hn hne h).le
  · exact (newtonianKernel_eq_of_norm_eq n h.symm).le

/-- For `n ≥ 3` the Newtonian kernel is nonnegative. -/
private theorem newtonianKernel_nonneg (hn : 3 ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ newtonianKernel n y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (newtonianKernel_pos n hn hy).le

section Shell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]

/-- For `‖x‖ = s > 0` and `t > 1`, the point `t x` lies outside the shell of radius `s`, and the
potential of the shell there is `t^(2 - n) σ(S) Gₙ(x)`. -/
private theorem integral_toSphere_newtonianKernel_smul_sub_smul {x : EuclideanSpace ℝ (Fin n)}
    {s t : ℝ} (hs : 0 < s) (hxs : ‖x‖ = s) (ht : 1 < t) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (t • x - s • (θ : _))
        ∂μ.toSphere = t ^ (2 - (n : ℝ)) * (μ.toSphere.real univ * newtonianKernel n x) := by
  have ht0 : 0 ≤ t := by linarith
  rw [integral_toSphere_newtonianKernel_sub_smul_of_lt_norm hs.le
    (by rw [norm_smul, Real.norm_of_nonneg ht0, hxs]; nlinarith), newtonianKernel_smul,
    Real.norm_of_nonneg ht0]
  ring

/-- For `‖x‖ = s > 0` and `t k → 1`, the kernels `θ ↦ Gₙ(t k x - s θ)` converge to
`θ ↦ Gₙ(x - s θ)` at every unit vector `θ ≠ x / s`, so almost everywhere for `μ.toSphere`. -/
private theorem ae_tendsto_newtonianKernel_smul_sub_smul (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 0 < s) (hxs : ‖x‖ = s) {t : ℕ → ℝ}
    (htlim : Tendsto t atTop (𝓝 1)) :
    ∀ᵐ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂μ.toSphere,
      Tendsto (fun k ↦ newtonianKernel n (t k • x - s • (θ : EuclideanSpace ℝ (Fin n)))) atTop
        (𝓝 (newtonianKernel n (x - s • (θ : EuclideanSpace ℝ (Fin n))))) := by
  have hp : s⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, hxs, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
      inv_mul_cancel₀ hs.ne']
  filter_upwards [compl_mem_ae_iff.2 (μ.toSphere_singleton
    (by rw [finrank_euclideanSpace_fin]; omega) ⟨_, hp⟩)] with θ hθp
  have hx0 : x - s • (θ : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h ↦
    hθp <| Subtype.ext <| (eq_inv_smul_iff₀ hs.ne').2 (sub_eq_zero.1 h).symm
  refine (contDiffAt_newtonianKernel n hx0).continuousAt.tendsto.comp ?_
  simpa using (htlim.smul_const x).sub_const (s • (θ : EuclideanSpace ℝ (Fin n)))

/-- **Newton's theorem on a spherical shell.** For `n ≥ 3` and a point `x` on the sphere of radius
`s = ‖x‖`, the Newtonian potential at `x` of the uniform measure on that sphere, parametrized
by the unit sphere with the surface measure `μ.toSphere`, is that of its total mass placed at the
origin: `∫_S Gₙ(x - s θ) dθ = |S| Gₙ(x)`. -/
theorem integral_toSphere_newtonianKernel_sub_smul_of_norm_eq (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hxs : ‖x‖ = s) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (x - s • (θ : _))
        ∂μ.toSphere = μ.toSphere.real univ * newtonianKernel n x := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  replace hs : 0 < s := by
    rw [← hxs] at hs ⊢
    exact norm_pos_iff.2 (norm_ne_zero_iff.1 hs)
  obtain ⟨t, hanti, ht, htlim⟩ := exists_seq_strictAnti_tendsto (1 : ℝ)
  have hθ : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ = s := norm_smul_of_mem_sphere hs.le
  have htx : ∀ k, s < ‖t k • x‖ := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [ht k]), hxs]
    nlinarith [ht k]
  have hne : ∀ k (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      t k • x - s • (θ : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun k θ ↦
    sub_ne_zero.2 <| ne_of_apply_ne norm <| by rw [hθ θ]; exact (htx k).ne'
  have hcont : ∀ k, Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      newtonianKernel n (t k • x - s • (θ : EuclideanSpace ℝ (Fin n))) := fun k ↦
    continuous_iff_continuousAt.2 fun θ ↦ ContinuousAt.comp' (g := newtonianKernel n)
      (contDiffAt_newtonianKernel n (hne k θ)).continuousAt (by fun_prop)
  have hint : ∀ k, Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      newtonianKernel n (t k • x - s • (θ : _))) μ.toSphere := fun k ↦
    (hcont k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (fun k ↦ ((measurable_newtonianKernel n).comp (by fun_prop)).ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun θ k m hkm ↦ ENNReal.ofReal_le_ofReal (newtonianKernel_smul_sub_le
      ((hθ θ).trans hxs.symm).le (ht m).le (hanti.antitone hkm) (hne m θ)))
    ((ae_tendsto_newtonianKernel_smul_sub_smul (μ := μ) (by omega) hs hxs htlim).mono fun _ h ↦
      (ENNReal.continuous_ofReal.tendsto _).comp h)
  have hval : ∀ k, ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ENNReal.ofReal (newtonianKernel n (t k • x - s • (θ : _))) ∂μ.toSphere =
      ENNReal.ofReal (t k ^ (2 - (n : ℝ)) * (μ.toSphere.real univ * newtonianKernel n x)) :=
    fun k ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint k)
        (ae_of_all _ fun _ ↦ newtonianKernel_nonneg hn _),
        integral_toSphere_newtonianKernel_smul_sub_smul hs hxs (ht k)]
  have hlim' : Tendsto (fun k ↦ ENNReal.ofReal (t k ^ (2 - (n : ℝ)) *
      (μ.toSphere.real univ * newtonianKernel n x))) atTop
      (𝓝 (ENNReal.ofReal (μ.toSphere.real univ * newtonianKernel n x))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp <| by
      simpa using (htlim.rpow_const (Or.inl one_ne_zero)).mul_const
        (μ.toSphere.real univ * newtonianKernel n x)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ newtonianKernel_nonneg hn _)
      ((measurable_newtonianKernel n).comp (by fun_prop)).aestronglyMeasurable,
    tendsto_nhds_unique (hlim.congr hval) hlim',
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (newtonianKernel_nonneg hn x))]

/-- **Newton's theorem on and outside a spherical shell.** For `n ≥ 3` and `0 ≤ s ≤ ‖x‖`, the
Newtonian potential at `x` of the uniform measure on the sphere of radius `s` about the origin,
parametrized by the unit sphere with the surface measure `μ.toSphere`, is that of its total mass
placed at the origin: `∫_S Gₙ(x - s θ) dθ = |S| Gₙ(x)`. -/
theorem integral_toSphere_newtonianKernel_sub_smul_of_le_norm (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 0 ≤ s) (hsx : s ≤ ‖x‖) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (x - s • (θ : _))
        ∂μ.toSphere = μ.toSphere.real univ * newtonianKernel n x := by
  rcases hsx.lt_or_eq with hsx | hsx
  · exact integral_toSphere_newtonianKernel_sub_smul_of_lt_norm hs hsx
  · exact integral_toSphere_newtonianKernel_sub_smul_of_norm_eq hn hsx.symm

end Shell

/-- **Newton's shell theorem.** For `n ≥ 3` and `R ≥ 0`, the integral of `Gₙ(x - R θ)` over the
unit sphere with its surface measure is `max(‖x‖, R)^(2 - n) / (n - 2)`: outside the shell the
potential is that of the total mass at the centre, and inside the shell it is constant. -/
theorem integral_newtonianKernel_sub_smul_sphere (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        newtonianKernel n (x - R • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere =
      max ‖x‖ R ^ (2 - (n : ℝ)) / ((n : ℝ) - 2) := by
  rcases le_or_gt R ‖x‖ with hRx | hxR
  · rw [integral_toSphere_newtonianKernel_sub_smul_of_le_norm hn hR hRx,
      toSphere_real_univ_mul_newtonianKernel, max_eq_left hRx]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) hR
  have hconst : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      newtonianKernel n (R • (θ : EuclideanSpace ℝ (Fin n))) = newtonianKernel n e := fun θ ↦
    newtonianKernel_eq_of_norm_eq n <| by rw [norm_smul_of_mem_sphere hR, he]
  rw [integral_toSphere_newtonianKernel_sub_smul_of_norm_lt hxR]
  simp_rw [hconst, integral_const, smul_eq_mul]
  rw [toSphere_real_univ_mul_newtonianKernel, he, max_eq_right hxR.le]

/-- The potential of the uniform measure with density `g r` on the sphere of radius `r ≥ 0`,
against the Newtonian kernel and against the truncated kernel
`(n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n)`, agree: both are `max(‖x‖, r)^(2 - n) g(r) / (n - 2)`. -/
private theorem integral_toSphere_newtonianKernel_sub_smul_mul (hn : 3 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        newtonianKernel n (x - r • (θ : EuclideanSpace ℝ (Fin n))) *
          g ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ∂volume.toSphere =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
          max ‖x‖ ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (2 - (n : ℝ)) *
            g ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ∂volume.toSphere := by
  simp_rw [norm_smul_of_mem_sphere hr, integral_mul_const, integral_const, smul_eq_mul,
    integral_newtonianKernel_sub_smul_sphere hn x hr, Measure.toSphere_real_apply_univ,
    finrank_euclideanSpace_fin]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hω := (volume_real_unitBall_pos n).ne'
  field_simp

/-- For `n ≥ 3` the normalizing constant `(n (n - 2) ωₙ)⁻¹` of the Newtonian kernel is
nonnegative. -/
private theorem inv_mul_measureReal_ball_nonneg (hn : 3 ≤ n) :
    0 ≤ ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact inv_nonneg.2 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) measureReal_nonneg)

/-- For `x ≠ 0` the truncated kernel `(n (n - 2) ωₙ)⁻¹ max(‖x‖, ‖y‖)^(2 - n)` is bounded by
`(n (n - 2) ωₙ)⁻¹ ‖x‖^(2 - n)`, so its product with an integrable radial density is integrable. -/
private theorem integrable_max_rpow_mul_radial (hn : 3 ≤ n) {g : ℝ → ℝ}
    (hg : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) * g ‖y‖ := by
  have hc := inv_mul_measureReal_ball_nonneg hn
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ max ‖x‖ ‖y‖ ^ (2 - (n : ℝ)) :=
    (continuous_const.max continuous_norm).rpow_const fun y ↦
      Or.inl (hx'.trans_le (le_max_left _ _)).ne'
  refine (hg.norm.const_mul (((n : ℝ) * ((n : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ * ‖x‖ ^ (2 - (n : ℝ)))).mono'
    ((continuous_const.mul hcont).aestronglyMeasurable.mul hg.1) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hc,
    Real.norm_of_nonneg (Real.rpow_nonneg (hx'.le.trans (le_max_left _ _)) _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hx' (le_max_left _ _)
    (by linarith [(show (3 : ℝ) ≤ n by exact_mod_cast hn)])) hc) (norm_nonneg _)

/-- For `x ≠ 0` and `y ↦ g ‖y‖` integrable, the Newtonian potential integrand
`y ↦ Gₙ(x - y) g ‖y‖` is integrable: in polar coordinates its sphere integrals of absolute values
agree with those of the integrable truncated integrand. -/
private theorem integrable_newtonianKernel_sub_mul_radial (hn : 3 ≤ n) {g : ℝ → ℝ}
    (hg : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ newtonianKernel n (x - y) * g ‖y‖ := by
  have hc := inv_mul_measureReal_ball_nonneg hn
  have hHP :=
    (integrable_iff_integrable_prod_toSphere _).1 (integrable_max_rpow_mul_radial hn hg hx)
  have hgP := (integrable_iff_integrable_prod_toSphere _).1 hg
  rw [integrable_iff_integrable_prod_toSphere]
  refine (integrable_prod_iff' (by exact ((measurable_newtonianKernel n).comp
    (by fun_prop)).aestronglyMeasurable.mul hgP.aestronglyMeasurable)).2 ⟨ae_of_all _ fun r ↦ ?_,
    ((integrable_prod_iff' hHP.aestronglyMeasurable).1 hHP).2.congr (ae_of_all _ fun r ↦ ?_)⟩
  · simp_rw [norm_smul_of_mem_sphere r.property.le]
    refine (Integrable.of_integral_ne_zero ?_).mul_const _
    rw [integral_newtonianKernel_sub_smul_sphere hn x r.property.le]
    exact (div_pos (Real.rpow_pos_of_pos ((norm_pos_iff.2 hx).trans_le (le_max_left _ _)) _)
      (by linarith [(show (3 : ℝ) ≤ n by exact_mod_cast hn)])).ne'
  · simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (newtonianKernel_nonneg hn _),
      abs_of_nonneg hc, abs_of_nonneg (Real.rpow_nonneg (le_max_of_le_left (norm_nonneg x)) _)]
    exact (integral_toSphere_newtonianKernel_sub_smul_mul hn x (fun t ↦ |g t|) r.property.le).symm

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
    rw [zero_sub, newtonianKernel_def, norm_neg, norm_zero, max_eq_right (norm_nonneg y)]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hH := integrable_max_rpow_mul_radial hn hg hx
  have hK := integrable_newtonianKernel_sub_mul_radial hn hg hx
  rw [integral_eq_integral_Ioi_integral_toSphere _ hK,
    integral_eq_integral_Ioi_integral_toSphere _ hH]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    simp only [integral_toSphere_newtonianKernel_sub_smul_mul hn x g (mem_Ioi.1 hr).le]

end TauCeti
