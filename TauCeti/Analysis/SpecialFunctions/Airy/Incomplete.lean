/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Airy.RayIntegral

/-!
# The incomplete Airy function

With `f_z(t) = exp(t³/3 − z t)`, the incomplete Airy function `Ai(a, z)` is the contour
integral of DLMF 9.5.4 with the upper endpoint replaced by a finite point `a` (DLMF §9.14):

`Ai(a, z) = (2πi)⁻¹ (−∫₀^∞ e^{−πi/3} f_z(r e^{−πi/3}) dr + ∫₀^1 a f_z(s a) ds)`,

the integral from `∞ e^{−πi/3}` to `0` along the ray, followed by the segment from `0` to `a`.

The segment integral `∫₀^1 w f_z(s w) ds` is the primitive of the entire function `f_z` that
vanishes at `0`, so `a ↦ Ai(a, z)` is entire with derivative `(2πi)⁻¹ f_z(a)`, and along a ray
`a = r c` with `c³ = −1` the segment integral is the truncated ray integral `∫₀^r c f_z(ρ c) dρ`.
Hence `Ai(r e^{πi/3}, z) → Ai(z)` as `r → ∞`, by the ray integral of `Ai`
(`TauCeti.airyAi_eq_ray_integral`), and `Ai(r e^{−πi/3}, z) → 0`.

In `z`, the ray integral is `e^{−πi/3} π Hi(e^{2πi/3} z)` (`TauCeti.scorerHi`), which solves the
inhomogeneous Airy equation `w'' − z w = −1` (DLMF 9.12.3), and the segment integral, by
differentiation under the integral sign, satisfies `w'' − z w = f_z(a) − 1`. Hence
`∂_z² Ai(a, z) − z Ai(a, z) = (2πi)⁻¹ f_z(a)`.

## Main definitions

* `TauCeti.incompleteAiryAi`: the incomplete Airy function `Ai(a, z)`.

## Main results

* `TauCeti.hasDerivAt_incompleteAiryAi_endpoint`,
  `TauCeti.differentiable_incompleteAiryAi_endpoint`:
  `∂_a Ai(a, z) = (2πi)⁻¹ f_z(a)`, so `Ai(a, z)` is entire in `a`.
* `TauCeti.incompleteAiryAi_ode`, `TauCeti.differentiable_incompleteAiryAi`: the inhomogeneous
  Airy equation in `z`, and `Ai(a, z)` is entire in `z`.
* `TauCeti.tendsto_incompleteAiryAi`: `Ai(r e^{πi/3}, z) → Ai(z)` as `r → ∞`, and
  `TauCeti.tendsto_incompleteAiryAi_exp_neg_pi_mul_I_div_three`: `Ai(r e^{−πi/3}, z) → 0`.
* `TauCeti.airyAi_eq_incompleteAiryAi_add`: `Ai(z) = Ai(a, z) + (2πi)⁻¹ ∫_a^{∞ e^{πi/3}} f_z`,
  along the segment from `a` to `0` and the ray to `∞ e^{πi/3}`.
* `TauCeti.incompleteAiryAi_zero_zero`: `Ai(0, 0) = e^{πi/6} Ai(0)/√3`.

## References

* F. W. J. Olver, Chapter 9 of the NIST Digital Library of Mathematical Functions, Release
  1.2.8 of 2026-09-15, §9.14 and §9.5(i), <https://dlmf.nist.gov/9.14>,
  <https://dlmf.nist.gov/9.5.i>.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Airy/Incomplete.lean` (`incompleteAiryAi`, `incompleteAiryAi_endpoint_derivative`,
`incompleteAiryAi_complete_limit`, `incompleteAiryAi_split`), whose contour starts on the unit
circle; here it starts at `0`, and the ray integrals are those of
`TauCeti.Analysis.SpecialFunctions.Airy.RayIntegral`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology Interval

namespace TauCeti

/-- The incomplete Airy function `Ai(a, z)`: with `f_z(t) = exp(t³/3 − z t)`, the integral of
DLMF 9.5.4 from `∞ e^{−πi/3}` to `a` (DLMF §9.14), along the ray to `0` and the segment from `0`
to `a`. -/
def incompleteAiryAi (a z : ℂ) : ℂ :=
  (2 * π * I)⁻¹ *
    (-(∫ r in Ioi (0 : ℝ), cexp (-(π * I / 3)) *
        cexp ((r * cexp (-(π * I / 3))) ^ 3 / 3 - z * (r * cexp (-(π * I / 3))))) +
      ∫ s in (0 : ℝ)..1, a * cexp ((s * a) ^ 3 / 3 - z * (s * a)))

/-- The defining integral of `Ai(a, z)`. -/
theorem incompleteAiryAi_def (a z : ℂ) :
    incompleteAiryAi a z = (2 * π * I)⁻¹ *
      (-(∫ r in Ioi (0 : ℝ), cexp (-(π * I / 3)) *
          cexp ((r * cexp (-(π * I / 3))) ^ 3 / 3 - z * (r * cexp (-(π * I / 3))))) +
        ∫ s in (0 : ℝ)..1, a * cexp ((s * a) ^ 3 / 3 - z * (s * a))) := (rfl)

/-! ### The segment integral as a primitive -/

/-- The entire function `f_z(u) = exp(u³/3 − z u)` has a primitive on `ℂ`. -/
private theorem exists_primitive_cexp (z : ℂ) :
    ∃ g : ℂ → ℂ, ∀ u, HasDerivAt g (cexp (u ^ 3 / 3 - z * u)) u := by
  obtain ⟨g, hg⟩ :=
    (by fun_prop : Differentiable ℂ fun u : ℂ => cexp (u ^ 3 / 3 - z * u)).isExactOn_univ
  exact ⟨g, fun u => hg u (mem_univ u)⟩

/-- If `g` is a primitive of `f_z`, then `∫₀^T w f_z(s w) ds = g(T w) − g(0)`. -/
private theorem intervalIntegral_mul_cexp_eq_sub {z : ℂ} {g : ℂ → ℂ}
    (hg : ∀ u, HasDerivAt g (cexp (u ^ 3 / 3 - z * u)) u) (w : ℂ) (T : ℝ) :
    ∫ s in (0 : ℝ)..T, w * cexp ((s * w) ^ 3 / 3 - z * (s * w)) = g (T * w) - g 0 := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => g (s * w))
      (w * cexp ((s * w) ^ 3 / 3 - z * (s * w))) s := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) (1 * w) s :=
      ((hasDerivAt_id (s : ℂ)).mul_const w).comp_ofReal
    exact ((hg _).comp s h1).congr_deriv (by ring)
  have hc : Continuous fun s : ℝ => w * cexp ((s * w) ^ 3 / 3 - z * (s * w)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  simp

/-- The segment integral `w ↦ ∫₀^1 w f_z(s w) ds` has derivative `f_z(w)`. -/
private theorem hasDerivAt_intervalIntegral_mul_cexp (z w : ℂ) :
    HasDerivAt (fun w => ∫ s in (0 : ℝ)..1, w * cexp ((s * w) ^ 3 / 3 - z * (s * w)))
      (cexp (w ^ 3 / 3 - z * w)) w := by
  obtain ⟨g, hg'⟩ := exists_primitive_cexp z
  simp only [intervalIntegral_mul_cexp_eq_sub hg', ofReal_one, one_mul]
  exact (hg' w).sub_const _

/-- Along a ray `a = T c`, the segment integral is the truncated ray integral:
`∫₀^1 T c f_z(s T c) ds = ∫₀^T c f_z(ρ c) dρ`. -/
private theorem intervalIntegral_mul_cexp_ofReal_mul (z c : ℂ) (T : ℝ) :
    ∫ s in (0 : ℝ)..1, (T * c) * cexp ((s * (T * c)) ^ 3 / 3 - z * (s * (T * c))) =
      ∫ r in (0 : ℝ)..T, c * cexp ((r * c) ^ 3 / 3 - z * (r * c)) := by
  obtain ⟨g, hg'⟩ := exists_primitive_cexp z
  rw [intervalIntegral_mul_cexp_eq_sub hg', intervalIntegral_mul_cexp_eq_sub hg', ofReal_one,
    one_mul]

/-! ### The endpoint `a` -/

/-- **The derivative in the endpoint**: `∂_a Ai(a, z) = (2πi)⁻¹ f_z(a)`. -/
theorem hasDerivAt_incompleteAiryAi_endpoint (a z : ℂ) :
    HasDerivAt (fun b => incompleteAiryAi b z) ((2 * π * I)⁻¹ * cexp (a ^ 3 / 3 - z * a)) a := by
  simp only [incompleteAiryAi_def]
  exact ((hasDerivAt_intervalIntegral_mul_cexp z a).const_add _).const_mul _

/-- The incomplete Airy function is entire in the endpoint `a`. -/
theorem differentiable_incompleteAiryAi_endpoint (z : ℂ) :
    Differentiable ℂ fun a => incompleteAiryAi a z :=
  fun a => (hasDerivAt_incompleteAiryAi_endpoint a z).differentiableAt

/-- Along a ray through `c` with `c³ = −1`, `Ai(r c, z)` tends as `r → ∞` to `(2πi)⁻¹` times the
integral from `∞ e^{−πi/3}` to `0` and back out to `∞ c`. -/
theorem tendsto_incompleteAiryAi_ofReal_mul {c : ℂ} (hc : c ^ 3 = -1) (z : ℂ) :
    Tendsto (fun r : ℝ => incompleteAiryAi (r * c) z) atTop
      (𝓝 ((2 * π * I)⁻¹ *
        (-(∫ r in Ioi (0 : ℝ), cexp (-(π * I / 3)) *
            cexp ((r * cexp (-(π * I / 3))) ^ 3 / 3 - z * (r * cexp (-(π * I / 3))))) +
          ∫ r in Ioi (0 : ℝ), c * cexp ((r * c) ^ 3 / 3 - z * (r * c))))) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0
    ((integrableOn_cexp_cube_div_three_sub_mul hc z).const_mul c) tendsto_id
  simp only [incompleteAiryAi_def, intervalIntegral_mul_cexp_ofReal_mul]
  exact (h.const_add _).const_mul _

/-- **Recovery of `Ai`** (DLMF §9.14): `Ai(r e^{πi/3}, z) → Ai(z)` as `r → ∞`. -/
theorem tendsto_incompleteAiryAi (z : ℂ) :
    Tendsto (fun r : ℝ => incompleteAiryAi (r * cexp (π * I / 3)) z) atTop (𝓝 (airyAi z)) := by
  rw [airyAi_eq_ray_integral, sub_eq_neg_add]
  exact tendsto_incompleteAiryAi_ofReal_mul exp_pi_mul_I_div_three_pow_three z

/-- Along the initial ray, `Ai(r e^{−πi/3}, z) → 0` as `r → ∞`: the segment cancels the ray. -/
theorem tendsto_incompleteAiryAi_exp_neg_pi_mul_I_div_three (z : ℂ) :
    Tendsto (fun r : ℝ => incompleteAiryAi (r * cexp (-(π * I / 3))) z) atTop (𝓝 0) := by
  simpa using tendsto_incompleteAiryAi_ofReal_mul exp_neg_pi_mul_I_div_three_pow_three z

/-- **Splitting the contour of `Ai` at `a`** (DLMF §9.14):
`Ai(z) = Ai(a, z) + (2πi)⁻¹ ∫_a^{∞ e^{πi/3}} f_z`, the last integral along the segment from `a`
to `0` followed by the ray from `0` to `∞ e^{πi/3}`. -/
theorem airyAi_eq_incompleteAiryAi_add (a z : ℂ) :
    airyAi z = incompleteAiryAi a z + (2 * π * I)⁻¹ *
      (-(∫ s in (0 : ℝ)..1, a * cexp ((s * a) ^ 3 / 3 - z * (s * a))) +
        ∫ r in Ioi (0 : ℝ), cexp (π * I / 3) *
          cexp ((r * cexp (π * I / 3)) ^ 3 / 3 - z * (r * cexp (π * I / 3)))) := by
  rw [airyAi_eq_ray_integral, incompleteAiryAi_def]
  ring

/-! ### The variable `z` -/

/-- Differentiation under the integral sign in `z`: the moments
`∫₀^1 a (s a)^k f_z(s a) ds` have derivative `−∫₀^1 a (s a)^{k+1} f_z(s a) ds`. -/
private theorem hasDerivAt_intervalIntegral_pow_mul_cexp (a : ℂ) (k : ℕ) (z₀ : ℂ) :
    HasDerivAt (fun z => ∫ s in (0 : ℝ)..1, a * (s * a) ^ k * cexp ((s * a) ^ 3 / 3 - z * (s * a)))
      (-∫ s in (0 : ℝ)..1, a * (s * a) ^ (k + 1) * cexp ((s * a) ^ 3 / 3 - z₀ * (s * a))) z₀ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall z₀ 1)).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℂ => -(a * (p.1 * a) ^ (k + 1) * cexp ((p.1 * a) ^ 3 / 3 - p.2 * (p.1 * a))))
    (by fun_prop)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F' := fun z (s : ℝ) => -(a * (s * a) ^ (k + 1) * cexp ((s * a) ^ 3 / 3 - z * (s * a))))
    (bound := fun _ => C) (Metric.ball_mem_nhds z₀ one_pos)
    (.of_forall fun z => (by fun_prop : Continuous fun s : ℝ =>
      a * (s * a) ^ k * cexp ((s * a) ^ 3 / 3 - z * (s * a))).aestronglyMeasurable)
    ((by fun_prop : Continuous fun s : ℝ =>
      a * (s * a) ^ k * cexp ((s * a) ^ 3 / 3 - z₀ * (s * a))).intervalIntegrable _ _)
    (by fun_prop : Continuous fun s : ℝ =>
      -(a * (s * a) ^ (k + 1) * cexp ((s * a) ^ 3 / 3 - z₀ * (s * a)))).aestronglyMeasurable
    (ae_of_all _ fun s (hs : s ∈ Ι (0 : ℝ) 1) z hz => hC (s, z)
      ⟨Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hs),
      Metric.ball_subset_closedBall hz⟩)
    intervalIntegrable_const
    (ae_of_all _ fun s _ z _ => ?_)
  · rw [← intervalIntegral.integral_neg]
    exact h.2
  · have hu : HasDerivAt (fun z => (s * a) ^ 3 / 3 - z * (s * a)) (-(s * a)) z := by
      simpa using ((hasDerivAt_id z).mul_const ((s : ℂ) * a)).const_sub ((s * a) ^ 3 / 3)
    convert (hu.cexp.const_mul (a * (s * a) ^ k)) using 1
    ring

/-- The kernel identity `∫₀^1 a ((s a)² − z) f_z(s a) ds = f_z(a) − 1`, from
`a ((s a)² − z) f_z(s a) = ∂_s f_z(s a)`. -/
private theorem intervalIntegral_sq_mul_cexp_sub (a z : ℂ) :
    (∫ s in (0 : ℝ)..1, a * (s * a) ^ 2 * cexp ((s * a) ^ 3 / 3 - z * (s * a))) -
        z * ∫ s in (0 : ℝ)..1, a * (s * a) ^ 0 * cexp ((s * a) ^ 3 / 3 - z * (s * a)) =
      cexp (a ^ 3 / 3 - z * a) - 1 := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => cexp ((s * a) ^ 3 / 3 - z * (s * a)))
      (a * (s * a) ^ 2 * cexp ((s * a) ^ 3 / 3 - z * (s * a)) -
        z * (a * (s * a) ^ 0 * cexp ((s * a) ^ 3 / 3 - z * (s * a)))) s := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * a) (1 * a) s :=
      ((hasDerivAt_id (s : ℂ)).mul_const a).comp_ofReal
    exact (((h1.pow 3).div_const 3).sub (h1.const_mul z)).cexp.congr_deriv (by
      simp only [Pi.sub_apply, Pi.pow_apply]
      push_cast
      ring)
  have hc (k : ℕ) :
      Continuous fun s : ℝ => a * (s * a) ^ k * cexp ((s * a) ^ 3 / 3 - z * (s * a)) := by
    fun_prop
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((hc 2).intervalIntegrable _ _) (((hc 0).const_mul z).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (((hc 2).sub ((hc 0).const_mul z)).intervalIntegrable _ _)]
  simp

/-- The ray integral of `Ai(a, z)` is a rotation of `Hi`: with `ν = e^{2πi/3}`,
`Ai(a, z) = (2πi)⁻¹ (π ν Hi(ν z) + ∫₀^1 a f_z(s a) ds)`. -/
private theorem incompleteAiryAi_eq_scorerHi (a z : ℂ) :
    incompleteAiryAi a z = (2 * π * I)⁻¹ *
      (π * (cexp (2 * π * I / 3) * scorerHi (cexp (2 * π * I / 3) * z)) +
        ∫ s in (0 : ℝ)..1, a * (s * a) ^ 0 * cexp ((s * a) ^ 3 / 3 - z * (s * a))) := by
  rw [incompleteAiryAi_def, integral_const_mul,
    integral_cexp_cube_div_three_sub_mul_eq_scorerHi exp_neg_pi_mul_I_div_three_pow_three,
    ← neg_exp_two_pi_mul_I_div_three, neg_neg]
  simp only [pow_zero, mul_one]
  ring

/-- **The inhomogeneous Airy equation in `z`** (DLMF §9.14):
`∂_z² Ai(a, z) = z Ai(a, z) + (2πi)⁻¹ f_z(a)`. -/
theorem incompleteAiryAi_ode (a z : ℂ) :
    deriv^[2] (incompleteAiryAi a) z =
      z * incompleteAiryAi a z + (2 * π * I)⁻¹ * cexp (a ^ 3 / 3 - z * a) := by
  set ν := cexp (2 * π * I / 3)
  set H : ℂ → ℂ := fun w => ν * scorerHi (ν * w)
  have hH : Differentiable ℂ H := by fun_prop
  have hk := intervalIntegral_sq_mul_cexp_sub a z
  set S : ℕ → ℂ → ℂ := fun k w =>
    ∫ s in (0 : ℝ)..1, a * (s * a) ^ k * cexp ((s * a) ^ 3 / 3 - w * (s * a))
  have hrep : incompleteAiryAi a = fun w => (2 * π * I)⁻¹ * (π * H w + S 0 w) :=
    funext (incompleteAiryAi_eq_scorerHi a)
  have h1 (w : ℂ) : HasDerivAt (incompleteAiryAi a)
      ((2 * π * I)⁻¹ * (π * deriv H w + -S 1 w)) w := by
    rw [hrep]
    exact (((hH w).hasDerivAt.const_mul _).add
      (hasDerivAt_intervalIntegral_pow_mul_cexp a 0 w)).const_mul _
  have h2 : HasDerivAt (fun w => (2 * π * I)⁻¹ * (π * deriv H w + -S 1 w))
      ((2 * π * I)⁻¹ * (π * deriv (deriv H) z + - -S 2 z)) z :=
    (((hH.deriv z).hasDerivAt.const_mul _).add
      (hasDerivAt_intervalIntegral_pow_mul_cexp a 1 z).neg).const_mul _
  have hode : deriv (deriv H) z = z * H z + (π : ℂ)⁻¹ :=
    scorerHi_rotation_ode exp_two_pi_mul_I_div_three_pow_three z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
    funext fun w => (h1 w).deriv, h2.deriv, hode, hrep]
  linear_combination (2 * π * I)⁻¹ * hk + (2 * π * I)⁻¹ * mul_inv_cancel₀ hπ

/-- The incomplete Airy function is entire in `z`. -/
theorem differentiable_incompleteAiryAi (a : ℂ) : Differentiable ℂ (incompleteAiryAi a) := by
  rw [funext (incompleteAiryAi_eq_scorerHi a)]
  exact (by fun_prop : Differentiable ℂ fun w => cexp (2 * π * I / 3) *
      scorerHi (cexp (2 * π * I / 3) * w)).const_mul _ |>.add
    (fun w => (hasDerivAt_intervalIntegral_pow_mul_cexp a 0 w).differentiableAt) |>.const_mul _

/-- **The value at the origin**: `Ai(0, 0) = e^{πi/6} Ai(0)/√3`. The segment vanishes, and the
ray integral is `π e^{−πi/3} Hi(0)` with `Hi(0) = (2/√3) Ai(0)`. -/
theorem incompleteAiryAi_zero_zero : incompleteAiryAi 0 0 = cexp (π * I / 6) * airyAi 0 / √3 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3 : (√3 : ℂ) ^ 2 = 3 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3' : (√3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  rw [incompleteAiryAi_eq_scorerHi, mul_zero, scorerHi_zero_eq_two_div_three_mul_airyBi_zero,
    airyBi_zero_eq_cpow_mul_airyAi_zero, ofNat_cpow_one_half, exp_two_pi_mul_I_div_three,
    exp_pi_mul_I_div_six]
  simp only [zero_mul, mul_zero, intervalIntegral.integral_zero, add_zero]
  field_simp
  linear_combination (-1 + I * √3) * airyAi 0 * h3 - 3 * airyAi 0 * I_sq

end TauCeti
