/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.VerticalLineShift
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.LaplaceTransform.Watson.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# Laplace integrals along rotated rays

For `q : ℂ → E` and a direction `θ`, the Laplace integral of `q` along the ray of argument `θ`,
evaluated at `z = exp ζ`, is
`e^{iθ} ∫₀^∞ exp (-e^{ζ + iθ} r) q (r e^{iθ}) dr = ∫₀^{∞ e^{iθ}} e^{-z t} q (t) dt`.
It is written in the logarithmic coordinate `ζ` of `z`, because two rays more than `π` apart
both converge at some points `z` and represent different continuations around `0` there; in `ζ`
they live on different points of the plane. These integrals are how Borel sums are formed
from a function `q` that continues along a ray (the level-one Laplace transform of a minor).

## Main definitions

* `TauCeti.rayLaplace q θ ζ`: the Laplace integral of `q` along the ray `arg t = θ`, at
  `z = exp ζ`. For `θ = 0` it is the ordinary Laplace integral at `exp ζ`
  (`TauCeti.rayLaplace_zero_angle`).
* `TauCeti.rayLaplaceDomain σ θ`: the strip `|Im ζ + θ| < π / 2`, `σ < Re (exp (ζ + iθ))`. When
  `q` grows at most like `exp (σ |t|)` at infinity and is integrable along the ray near `0` (for
  instance under the hypotheses of `TauCeti.integrableOn_cexp_neg_mul_smul_ray`), the integral
  along the ray `θ` converges there.

## Main results

* `TauCeti.rayLaplace_zero`, `TauCeti.rayLaplace_const_smul`, `TauCeti.rayLaplace_neg`,
  `TauCeti.rayLaplace_add`, `TauCeti.rayLaplace_sub`: `rayLaplace` is linear in `q` (additivity
  where the integrals along the ray converge).
* `TauCeti.rayLaplace_congr`, `TauCeti.rayLaplace_add_angle`: `rayLaplace q θ` depends only on `q`
  along the ray, and the substitution `t ↦ t e^{iφ}` turns the ray by the angle `φ`.
* `TauCeti.rayLaplace_neg_im`: along the ray on which `z t` is positive, `rayLaplace` is
  `z⁻¹ ∫₀^∞ e^{-t} q (t / z) dt`.
* `TauCeti.differentiableOn_rayLaplace`: `rayLaplace q θ` is holomorphic on
  `rayLaplaceDomain σ θ` as soon as the integrals `∫₀^∞ exp (-w r) q (r e^{iθ}) dr` converge
  absolutely on the half-plane `σ < Re w`, where `w` stands for `z e^{iθ}`.
* `TauCeti.integrableOn_cexp_neg_mul_smul_ray`: if `q` is continuous on an open sector
  `α₁ < arg t < α₂` (with `-π ≤ α₁` and `α₂ ≤ π`), is `O(|t|^{a - 1})` (with `0 < a`) at `0`
  and `O(exp (σ |t|))` at infinity on its closed subsectors, then the integral along the ray of each
  direction `θ` in the sector converges absolutely for `σ < Re w`, with `w = z e^{iθ}`.
  `TauCeti.integrableOn_cexp_neg_mul_smul_ray_of_norm_le` gives the same along a single ray on
  which `q` is continuous and bounded by `K exp (σ r)`.
* `TauCeti.eqOn_rayLaplace`: under the same hypotheses with `q` holomorphic on the sector,
  the Laplace integrals along any two rays of the sector agree on the intersection of their
  strips. So the integrals along the rays of the sector glue to one holomorphic function on the
  union of the strips (DLMF §2.4(i)).
* `TauCeti.rayLaplace_differentiableOn_and_eqOn`: holomorphy and gluing together, from the
  hypotheses on `q` in the sector.
* `TauCeti.hasAsymptoticExpansion_rayLaplace`: Watson's lemma along a ray. If `q` is continuous on
  the sector and `O(exp (σ |t|))` at infinity on its closed subsectors, and
  `q (t) ∼ ∑ c_s t^{α_s - 1}` with `0 < Re α_s` at `0` on the closed subsectors, then for `θ` in the
  open sector `rayLaplace q θ ζ ∼ ∑ Γ(α_s) c_s exp (-α_s ζ)` as `Re ζ → ∞` in each closed substrip
  `|Im ζ + θ| ≤ π / 2 - δ`, `δ > 0`.
* `TauCeti.integrableOn_cexp_neg_mul_smul_ray_cpow`: for `q (t) = t^{α - 1}` with `0 < Re α` the
  integral converges along the ray of every direction `θ` with `0 < Re (exp (ζ + iθ))`.
* `TauCeti.rayLaplace_cpow_sub_one`: for `q (t) = t^{α - 1}` with `0 < Re α`,
  `rayLaplace q θ ζ = Γ(α) e^{-αζ}` on the strip `|Im ζ + θ| < π / 2` of every direction
  `θ ∈ (-π, π]`.

After the substitution `r = e^x`, `rayLaplace q θ ζ` is the integral of
`f (w) = e^{w - e^{ζ + w}} q (e^w)` over the horizontal line `Im w = θ`. The gluing is the shift of
this line of integration (`TauCeti.Contour.integral_vertical_eq_of_differentiableOn`, after a
rotation by `-i`), the vertical connectors vanishing by the bounds on `q` at `0` and at infinity.
The expansion is the sector form of Watson's lemma
(`Asymptotics.hasAsymptoticExpansion_laplace_sector_of_re_pos`) pulled back along
`ζ ↦ exp (ζ + iθ)`.

## References

* NIST *Digital Library of Mathematical Functions*, Chapter 2 (F. W. J. Olver and R. Wong),
  §2.4(i), <https://dlmf.nist.gov/2.4.i>, second paragraph (rotation of the path of a Laplace
  integral).
* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II*, Lecture Notes in
  Mathematics 2154, Springer, 2016, Definition 5.3.1 (ii) and Proposition 5.3.7 (Laplace
  integrals along neighbouring rays define one function).
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology Interval Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Laplace integral of `q` along the ray `arg t = θ`, as a function of the logarithmic
coordinate `ζ` of `z = exp ζ`:
`rayLaplace q θ ζ = e^{iθ} ∫₀^∞ exp (-e^{ζ + iθ} r) q (r e^{iθ}) dr`, that is
`∫ e^{-z t} q (t) dt` over the ray from `0` to `∞ e^{iθ}`. Where the integrand is not integrable
the Bochner integral, and so `rayLaplace q θ ζ`, is `0`. -/
def rayLaplace (q : ℂ → E) (θ : ℝ) (ζ : ℂ) : E :=
  cexp (θ * I) • ∫ r in Ioi (0 : ℝ), cexp (-(cexp (ζ + θ * I) * r)) • q (r * cexp (θ * I))

/-- The defining formula of `rayLaplace`. -/
theorem rayLaplace_def (q : ℂ → E) (θ : ℝ) (ζ : ℂ) :
    rayLaplace q θ ζ =
      cexp (θ * I) • ∫ r in Ioi (0 : ℝ), cexp (-(cexp (ζ + θ * I) * r)) • q (r * cexp (θ * I)) :=
  (rfl)

/-- Along the positive real axis, `rayLaplace q 0 ζ` is the Laplace integral of `q` at
`exp ζ`. -/
@[simp]
theorem rayLaplace_zero_angle (q : ℂ → E) (ζ : ℂ) :
    rayLaplace q 0 ζ = ∫ t in Ioi (0 : ℝ), cexp (-(cexp ζ * t)) • q t := by
  simp [rayLaplace_def]

/-- **The Laplace integral along the ray on which the exponent is real.** For `z = exp ζ` and the
direction `-Im ζ`, along which `z t` is positive, the substitution `t ↦ t / z` gives
`∫₀^{∞ e^{-i Im ζ}} e^{-z t} q (t) dt = z⁻¹ ∫₀^∞ e^{-t} q (t / z) dt`. -/
theorem rayLaplace_neg_im (q : ℂ → E) (ζ : ℂ) :
    rayLaplace q (-ζ.im) ζ =
      cexp (-ζ) • ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) • q (cexp (-ζ) * t) := by
  have hre : ζ + (-ζ.im : ℝ) * I = ζ.re := by
    apply Complex.ext <;> simp
  have hR : 0 < Real.exp ζ.re := Real.exp_pos _
  have hexp : cexp (-ζ) = ((Real.exp ζ.re : ℝ) : ℂ)⁻¹ * cexp ((-ζ.im : ℝ) * I) := by
    rw [ofReal_exp, ← Complex.exp_neg, ← Complex.exp_add, ← hre]
    congr 1
    ring
  have hsub := integral_comp_mul_left_Ioi
    (fun t : ℝ => (Real.exp (-t) : ℂ) • q (cexp (-ζ) * t)) 0 hR
  rw [mul_zero] at hsub
  have hint : (∫ r in Ioi (0 : ℝ), cexp (-(cexp (ζ + (-ζ.im : ℝ) * I) * r)) •
      q (r * cexp ((-ζ.im : ℝ) * I))) =
      ∫ r in Ioi (0 : ℝ), (Real.exp (-(Real.exp ζ.re * r)) : ℂ) •
        q (cexp (-ζ) * ((Real.exp ζ.re * r : ℝ) : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    have harg : cexp (-ζ) * ((Real.exp ζ.re * r : ℝ) : ℂ) = r * cexp ((-ζ.im : ℝ) * I) := by
      rw [hexp, ofReal_mul]
      field_simp [ofReal_ne_zero.2 hR.ne']
    simp only [harg, hre]
    push_cast
    rfl
  rw [rayLaplace_def, hint, hsub, ← Complex.coe_smul, smul_smul, ofReal_inv, mul_comm, ← hexp]

/-- The Laplace integral of the zero function along any ray is `0`. -/
@[simp]
theorem rayLaplace_zero (θ : ℝ) (ζ : ℂ) : rayLaplace (0 : ℂ → E) θ ζ = 0 := by
  simp [rayLaplace_def]

/-- `rayLaplace` commutes with multiplying `q` by a constant scalar. -/
theorem rayLaplace_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℂ 𝕜 E]
    (c : 𝕜) (q : ℂ → E) (θ : ℝ) (ζ : ℂ) :
    rayLaplace (c • q) θ ζ = c • rayLaplace q θ ζ := by
  simp only [rayLaplace_def, Pi.smul_apply, smul_comm (cexp _) c, integral_smul]

/-- `rayLaplace` commutes with negating `q`. -/
theorem rayLaplace_neg (q : ℂ → E) (θ : ℝ) (ζ : ℂ) :
    rayLaplace (-q) θ ζ = -rayLaplace q θ ζ := by
  simp only [rayLaplace_def, Pi.neg_apply, smul_neg, integral_neg]

/-- `rayLaplace` is additive in `q` at `ζ` when both integrals along the ray converge there. -/
theorem rayLaplace_add {q₁ q₂ : ℂ → E} {θ : ℝ} {ζ : ℂ}
    (h₁ : IntegrableOn (fun r : ℝ => cexp (-(cexp (ζ + θ * I) * r)) • q₁ (r * cexp (θ * I)))
      (Ioi 0))
    (h₂ : IntegrableOn (fun r : ℝ => cexp (-(cexp (ζ + θ * I) * r)) • q₂ (r * cexp (θ * I)))
      (Ioi 0)) :
    rayLaplace (q₁ + q₂) θ ζ = rayLaplace q₁ θ ζ + rayLaplace q₂ θ ζ := by
  simp only [rayLaplace_def, Pi.add_apply, smul_add]
  rw [integral_add h₁ h₂, smul_add]

/-- `rayLaplace` is subtractive in `q` at `ζ` when both integrals along the ray converge
there. -/
theorem rayLaplace_sub {q₁ q₂ : ℂ → E} {θ : ℝ} {ζ : ℂ}
    (h₁ : IntegrableOn (fun r : ℝ => cexp (-(cexp (ζ + θ * I) * r)) • q₁ (r * cexp (θ * I)))
      (Ioi 0))
    (h₂ : IntegrableOn (fun r : ℝ => cexp (-(cexp (ζ + θ * I) * r)) • q₂ (r * cexp (θ * I)))
      (Ioi 0)) :
    rayLaplace (q₁ - q₂) θ ζ = rayLaplace q₁ θ ζ - rayLaplace q₂ θ ζ := by
  simp only [rayLaplace_def, Pi.sub_apply, smul_sub]
  rw [integral_sub h₁ h₂, smul_sub]

/-- `rayLaplace q θ` depends only on the values of `q` along the open ray `arg t = θ`. -/
theorem rayLaplace_congr {q₁ q₂ : ℂ → E} {θ : ℝ}
    (h : ∀ r : ℝ, 0 < r → q₁ (r * cexp (θ * I)) = q₂ (r * cexp (θ * I))) (ζ : ℂ) :
    rayLaplace q₁ θ ζ = rayLaplace q₂ θ ζ := by
  rw [rayLaplace_def, rayLaplace_def]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun r hr => congrArg _ (h r hr))

/-- **The substitution `t ↦ t e^{iφ}`** in a Laplace integral along a ray: the ray `θ + φ` at
`ζ - iφ` becomes the ray `θ` at `ζ`. -/
theorem rayLaplace_add_angle (q : ℂ → E) (θ φ : ℝ) (ζ : ℂ) :
    rayLaplace q (θ + φ) (ζ - φ * I) =
      cexp (φ * I) • rayLaplace (fun t => q (t * cexp (φ * I))) θ ζ := by
  have h₁ : ζ - φ * I + (θ + φ : ℝ) * I = ζ + θ * I := by push_cast; ring
  have h₂ : cexp ((θ + φ : ℝ) * I) = cexp (θ * I) * cexp (φ * I) := by
    rw [← exp_add]
    push_cast
    ring_nf
  simp only [rayLaplace_def, h₁, h₂, smul_smul, mul_assoc, mul_comm (cexp (φ * I))]

/-- The strip `S_θ` of logarithmic coordinates `ζ` on which the Laplace integral along the ray
`arg t = θ` is used: `|Im ζ + θ| < π / 2` and `σ < Re (exp (ζ + iθ))`. If `q` grows like
`exp (σ |t|)` at infinity and is moreover integrable along the ray near `0`, the integral converges
there; `integrableOn_cexp_neg_mul_smul_ray` gives sufficient conditions on a sector. -/
def rayLaplaceDomain (σ θ : ℝ) : Set ℂ :=
  {ζ | |ζ.im + θ| < π / 2 ∧ σ < (cexp (ζ + θ * I)).re}

/-- Membership in the strip `rayLaplaceDomain σ θ`. -/
@[simp]
theorem mem_rayLaplaceDomain {σ θ : ℝ} {ζ : ℂ} :
    ζ ∈ rayLaplaceDomain σ θ ↔ |ζ.im + θ| < π / 2 ∧ σ < (cexp (ζ + θ * I)).re :=
  (Iff.rfl)

/-- The strip `rayLaplaceDomain σ θ` is open. -/
theorem isOpen_rayLaplaceDomain (σ θ : ℝ) : IsOpen (rayLaplaceDomain σ θ) := by
  simp only [rayLaplaceDomain, ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))

/-- **Holomorphy of a Laplace integral along a ray.** If the integrals
`∫₀^∞ exp (-w r) q (r e^{iθ}) dr` converge absolutely for `σ < Re w`, then `rayLaplace q θ` is
holomorphic on the strip `rayLaplaceDomain σ θ`. -/
theorem differentiableOn_rayLaplace {q : ℂ → E} {σ θ : ℝ}
    (hq : ∀ w : ℂ, σ < w.re →
      IntegrableOn (fun r : ℝ => cexp (-(w * r)) • q (r * cexp (θ * I))) (Ioi 0)) :
    DifferentiableOn ℂ (rayLaplace q θ) (rayLaplaceDomain σ θ) := by
  have hL : DifferentiableOn ℂ
      (fun w : ℂ => ∫ r in Ioi (0 : ℝ), cexp (-(w * r)) • q (r * cexp (θ * I)))
      {w : ℂ | σ < w.re} := by
    refine differentiableOn_of_hasLaplace_re_gt (f := fun r : ℝ => q (r * cexp (θ * I)))
      fun w hw => ?_
    have h : IntegrableOn (fun r : ℝ => cexp (-w * r) • q (r * cexp (θ * I))) (Ioi 0) := by
      simpa only [neg_mul] using hq w hw
    exact HasLaplace.intro h (by simp only [neg_mul])
  have hmaps : MapsTo (fun ζ : ℂ => cexp (ζ + θ * I)) (rayLaplaceDomain σ θ) {w : ℂ | σ < w.re} :=
    fun ζ hζ => (mem_rayLaplaceDomain.1 hζ).2
  have := (hL.comp (by fun_prop) hmaps).const_smul (cexp (θ * I))
  exact this.congr fun ζ _ => by simp [rayLaplace_def]

/-! ### Bounds on a closed sector -/

/-- For `r > 0` and `α₁ < φ < α₂` inside `[-π, π]`, the point `r e^{iφ}` lies in the open sector
`α₁ < arg t < α₂`. -/
private theorem ofReal_mul_cexp_mem_sector {r φ α₁ α₂ : ℝ} (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (hr : 0 < r) (hφ : φ ∈ Ioo α₁ α₂) :
    (r : ℂ) * cexp (φ * I) ∈ {t : ℂ | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂} := by
  refine ⟨mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _), ?_⟩
  rw [arg_ofReal_mul_exp_mul_I hr ⟨hα₁.trans_lt hφ.1, (hφ.2.trans_le hα₂).le⟩]
  exact hφ

/-- A closed subsector `θ₁ ≤ arg t ≤ θ₂` of the open sector `α₁ < arg t < α₂` lies in one of the
sectors `α₁ + δ ≤ arg t ≤ α₂ - δ`, `δ > 0`. -/
private theorem exists_mem_closedSubsector {α₁ α₂ θ₁ θ₂ : ℝ} (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (h₁ : α₁ < θ₁) (h₂ : θ₂ < α₂) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → ∀ φ ∈ Icc θ₁ θ₂,
      α₁ + δ ≤ arg ((r : ℂ) * cexp (φ * I)) ∧ arg ((r : ℂ) * cexp (φ * I)) ≤ α₂ - δ := by
  refine ⟨min (θ₁ - α₁) (α₂ - θ₂), lt_min (by linarith) (by linarith), fun r hr φ hφ => ?_⟩
  rw [arg_ofReal_mul_exp_mul_I hr ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩]
  constructor <;> linarith [min_le_left (θ₁ - α₁) (α₂ - θ₂), min_le_right (θ₁ - α₁) (α₂ - θ₂),
    hφ.1, hφ.2]

omit [NormedSpace ℂ E] in
/-- The bound `O(|t|^{a - 1})` at `0` on closed subsectors, made explicit on a closed subsector
`θ₁ ≤ arg t ≤ θ₂`. -/
private theorem exists_norm_le_rpow_of_isBigO {q : ℂ → E} {α₁ α₂ a θ₁ θ₂ : ℝ}
    (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (h0 : ∀ δ > 0, q =O[𝓝[{t | t ≠ 0 ∧ α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}] 0]
      fun t => ‖t‖ ^ (a - 1))
    (h₁ : α₁ < θ₁) (h₂ : θ₂ < α₂) :
    ∃ ε > 0, ∃ C, ∀ r : ℝ, 0 < r → r < ε → ∀ φ ∈ Icc θ₁ θ₂,
      ‖q (r * cexp (φ * I))‖ ≤ C * r ^ (a - 1) := by
  obtain ⟨δ, hδ, hS⟩ := exists_mem_closedSubsector hα₁ hα₂ h₁ h₂
  obtain ⟨C, hC⟩ := (h0 δ hδ).bound
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hC)
  refine ⟨ε, hε, C, fun r hr hrε φ hφ => ?_⟩
  have h := hε' (by rwa [dist_zero_right, norm_ofReal_mul_exp_mul_I hr.le])
    ⟨mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _), hS r hr φ hφ⟩
  rwa [norm_ofReal_mul_exp_mul_I hr.le, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at h

omit [NormedSpace ℂ E] in
/-- The growth `O(exp (σ |t|))` at infinity on closed subsectors, made explicit on a closed
subsector `θ₁ ≤ arg t ≤ θ₂`. -/
private theorem exists_norm_le_exp_of_isBigO {q : ℂ → E} {α₁ α₂ σ θ₁ θ₂ : ℝ}
    (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (hgrowth : ∀ δ > 0, q =O[Bornology.cobounded ℂ ⊓ 𝓟 {t | α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}]
      fun t => Real.exp (σ * ‖t‖))
    (h₁ : α₁ < θ₁) (h₂ : θ₂ < α₂) :
    ∃ R C, ∀ r : ℝ, 0 < r → R ≤ r → ∀ φ ∈ Icc θ₁ θ₂,
      ‖q (r * cexp (φ * I))‖ ≤ C * Real.exp (σ * r) := by
  obtain ⟨δ, hδ, hS⟩ := exists_mem_closedSubsector hα₁ hα₂ h₁ h₂
  obtain ⟨C, hC⟩ := (hgrowth δ hδ).bound
  rw [eventually_inf_principal] at hC
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.1 hC
  refine ⟨R, C, fun r hr hRr φ hφ => ?_⟩
  have h := hR (show (r : ℂ) * cexp (φ * I) ∈ {x : ℂ | R ≤ ‖x‖} by
    rw [mem_ofPred_eq, norm_ofReal_mul_exp_mul_I hr.le]; exact hRr) (hS r hr φ hφ)
  rwa [norm_ofReal_mul_exp_mul_I hr.le, Real.norm_of_nonneg (Real.exp_pos _).le] at h

omit [NormedSpace ℂ E] in
/-- A function continuous on an open sector `α₁ < arg t < α₂`, which is `O(|t|^{a - 1})` at `0`
and `O(exp (σ |t|))` at infinity on the closed subsectors, is bounded by
`M (r^{a - 1} + 1) exp (σ r)` on each closed subsector `θ₁ ≤ arg t ≤ θ₂`. -/
private theorem exists_norm_le_of_isBigO {q : ℂ → E} {α₁ α₂ σ a θ₁ θ₂ : ℝ}
    (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (hq : ContinuousOn q {t | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂})
    (h0 : ∀ δ > 0, q =O[𝓝[{t | t ≠ 0 ∧ α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}] 0]
      fun t => ‖t‖ ^ (a - 1))
    (hgrowth : ∀ δ > 0, q =O[Bornology.cobounded ℂ ⊓ 𝓟 {t | α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}]
      fun t => Real.exp (σ * ‖t‖))
    (h₁ : α₁ < θ₁) (h₂ : θ₂ < α₂) :
    ∃ M, ∀ r : ℝ, 0 < r → ∀ φ ∈ Icc θ₁ θ₂,
      ‖q (r * cexp (φ * I))‖ ≤ M * ((r ^ (a - 1) + 1) * Real.exp (σ * r)) := by
  obtain ⟨ε, hε, C₀, hC₀⟩ := exists_norm_le_rpow_of_isBigO hα₁ hα₂ h0 h₁ h₂
  obtain ⟨R, C₁, hC₁⟩ := exists_norm_le_exp_of_isBigO hα₁ hα₂ hgrowth h₁ h₂
  -- in between, `q` is bounded on a compact piece of the closed subsector
  have hK : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) * cexp (p.2 * I)) '' (Icc ε R ×ˢ Icc θ₁ θ₂)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn <| hq.mono <| by
    rintro _ ⟨⟨r, φ⟩, ⟨hr, hφ⟩, rfl⟩
    exact ofReal_mul_cexp_mem_sector hα₁ hα₂ (hε.trans_le hr.1)
      ⟨h₁.trans_le hφ.1, hφ.2.trans_lt h₂⟩
  refine ⟨|C₀| * Real.exp (|σ| * ε) + |C₁| + |C₂| * Real.exp (|σ| * R), fun r hr φ hφ => ?_⟩
  have hrpow : 0 ≤ r ^ (a - 1) := Real.rpow_nonneg hr.le _
  have hexp : 0 < Real.exp (σ * r) := Real.exp_pos _
  -- `exp (|σ| ρ) exp (σ r) ≥ 1` for `r ≤ ρ`
  have hexp_ge : ∀ ρ, r ≤ ρ → 1 ≤ Real.exp (|σ| * ρ) * Real.exp (σ * r) := fun ρ hρ => by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith [neg_abs_le σ, abs_nonneg σ])
  set P := (r ^ (a - 1) + 1) * Real.exp (σ * r)
  have hP : Real.exp (σ * r) ≤ P := le_mul_of_one_le_left hexp.le (by linarith)
  have hP' : r ^ (a - 1) * Real.exp (σ * r) ≤ P :=
    mul_le_mul_of_nonneg_right (by linarith) hexp.le
  have hC₀' : 0 ≤ |C₀| * Real.exp (|σ| * ε) := by positivity
  have hC₂' : 0 ≤ |C₂| * Real.exp (|σ| * R) := by positivity
  -- in each of the three ranges of `r`, `‖q‖` is at most one summand of the constant times `P`
  suffices ∃ k ≤ |C₀| * Real.exp (|σ| * ε) + |C₁| + |C₂| * Real.exp (|σ| * R),
      ‖q (r * cexp (φ * I))‖ ≤ k * P by
    obtain ⟨k, hk, hqk⟩ := this
    exact hqk.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  rcases lt_or_ge r ε with hrε | hrε
  · refine ⟨|C₀| * Real.exp (|σ| * ε), by linarith [abs_nonneg C₁], ?_⟩
    calc ‖q (r * cexp (φ * I))‖ ≤ |C₀| * r ^ (a - 1) :=
          (hC₀ r hr hrε φ hφ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hrpow)
      _ ≤ |C₀| * r ^ (a - 1) * (Real.exp (|σ| * ε) * Real.exp (σ * r)) :=
        le_mul_of_one_le_right (by positivity) (hexp_ge ε hrε.le)
      _ = |C₀| * Real.exp (|σ| * ε) * (r ^ (a - 1) * Real.exp (σ * r)) := by ring
      _ ≤ |C₀| * Real.exp (|σ| * ε) * P := mul_le_mul_of_nonneg_left hP' hC₀'
  rcases le_or_gt R r with hRr | hrR
  · refine ⟨|C₁|, by linarith, ?_⟩
    calc ‖q (r * cexp (φ * I))‖ ≤ |C₁| * Real.exp (σ * r) :=
          (hC₁ r hr hRr φ hφ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hexp.le)
      _ ≤ |C₁| * P := mul_le_mul_of_nonneg_left hP (abs_nonneg _)
  · refine ⟨|C₂| * Real.exp (|σ| * R), by linarith [abs_nonneg C₁], ?_⟩
    calc ‖q (r * cexp (φ * I))‖ ≤ |C₂| :=
          (hC₂ _ ⟨(r, φ), ⟨⟨hrε, hrR.le⟩, hφ⟩, rfl⟩).trans (le_abs_self _)
      _ ≤ |C₂| * (Real.exp (|σ| * R) * Real.exp (σ * r)) :=
        le_mul_of_one_le_right (abs_nonneg _) (hexp_ge R hrR.le)
      _ = |C₂| * Real.exp (|σ| * R) * Real.exp (σ * r) := by ring
      _ ≤ |C₂| * Real.exp (|σ| * R) * P := mul_le_mul_of_nonneg_left hP hC₂'

/-- **Absolute convergence along the rays of a sector.** Let `q` be continuous on the open sector
`α₁ < arg t < α₂`, with `O(|t|^{a - 1})` behaviour at `0` (`0 < a`) and growth `O(exp (σ |t|))`
at infinity on its closed subsectors. Then along every ray `arg t = θ` of the sector the integral
`∫₀^∞ exp (-w r) q (r e^{iθ}) dr` converges absolutely for `σ < Re w`. -/
theorem integrableOn_cexp_neg_mul_smul_ray {q : ℂ → E} {α₁ α₂ σ a θ : ℝ}
    (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (hq : ContinuousOn q {t | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂}) (ha : 0 < a)
    (h0 : ∀ δ > 0, q =O[𝓝[{t | t ≠ 0 ∧ α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}] 0]
      fun t => ‖t‖ ^ (a - 1))
    (hgrowth : ∀ δ > 0, q =O[Bornology.cobounded ℂ ⊓ 𝓟 {t | α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}]
      fun t => Real.exp (σ * ‖t‖))
    (hθ : θ ∈ Ioo α₁ α₂) {w : ℂ} (hw : σ < w.re) :
    IntegrableOn (fun r : ℝ => cexp (-(w * r)) • q (r * cexp (θ * I))) (Ioi 0) := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_isBigO hα₁ hα₂ hq h0 hgrowth hθ.1 hθ.2 (θ₂ := θ)
  have hb : 0 < w.re - σ := by linarith
  have hdom : IntegrableOn (fun r : ℝ => M * (r ^ (a - 1) * Real.exp (-(w.re - σ) * r) +
      Real.exp (-(w.re - σ) * r))) (Ioi 0) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := a - 1) (p := 1) (by linarith)
      one_pos hb
    simp only [Real.rpow_one] at h1
    exact (h1.add (exp_neg_integrableOn_Ioi 0 hb)).const_mul M
  refine hdom.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) => ?_)
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (by fun_prop : Continuous fun r : ℝ => cexp (-(w * r))).continuousOn.smul
      (hq.comp (by fun_prop) fun r (hr : 0 < r) => ofReal_mul_cexp_mem_sector hα₁ hα₂ hr hθ)
  · rw [norm_smul, norm_exp, neg_re, re_mul_ofReal]
    calc Real.exp (-(w.re * r)) * ‖q (r * cexp (θ * I))‖
        ≤ Real.exp (-(w.re * r)) * (M * ((r ^ (a - 1) + 1) * Real.exp (σ * r))) :=
          mul_le_mul_of_nonneg_left (hM r hr θ ⟨le_rfl, le_rfl⟩) (Real.exp_pos _).le
      _ = M * (r ^ (a - 1) * Real.exp (-(w.re - σ) * r) + Real.exp (-(w.re - σ) * r)) := by
        rw [show -(w.re - σ) * r = -(w.re * r) + σ * r by ring, Real.exp_add]
        ring

/-- **Absolute convergence along a ray under an exponential bound.** If `q` is continuous along
the open ray of argument `θ` and `‖q (r e^{iθ})‖ ≤ K exp (σ r)` there, then the integral
`∫₀^∞ exp (-w r) q (r e^{iθ}) dr` converges absolutely for `σ < Re w`. -/
theorem integrableOn_cexp_neg_mul_smul_ray_of_norm_le {q : ℂ → E} {θ K σ : ℝ}
    (hq : ContinuousOn (fun r : ℝ => q (r * cexp (θ * I))) (Ioi 0))
    (hbound : ∀ r : ℝ, 0 < r → ‖q (r * cexp (θ * I))‖ ≤ K * Real.exp (σ * r)) {w : ℂ}
    (hw : σ < w.re) :
    IntegrableOn (fun r : ℝ => cexp (-(w * r)) • q (r * cexp (θ * I))) (Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 (sub_pos.2 hw)).const_mul K).mono'
    (((by fun_prop : Continuous fun r : ℝ => cexp (-(w * r))).continuousOn.smul
      hq).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) => ?_)
  rw [norm_smul, norm_exp, neg_re, re_mul_ofReal]
  calc Real.exp (-(w.re * r)) * ‖q (r * cexp (θ * I))‖
      ≤ Real.exp (-(w.re * r)) * (K * Real.exp (σ * r)) :=
        mul_le_mul_of_nonneg_left (hbound r hr) (Real.exp_pos _).le
    _ = K * Real.exp (-(w.re - σ) * r) := by
      rw [show -(w.re - σ) * r = -(w.re * r) + σ * r by ring, Real.exp_add]
      ring

/-! ### The logarithmic coordinate along the ray -/

/-- The integrand of `rayLaplace q θ ζ` after the substitution `r = e^x`, written as a function
of `w = x + iθ`, a logarithm of `r e^{iθ}`. -/
private theorem cexp_sub_cexp_smul_eq (q : ℂ → E) (θ x : ℝ) (ζ : ℂ) :
    cexp (x + θ * I - cexp (ζ + (x + θ * I))) • q (cexp (x + θ * I)) =
      cexp (θ * I) • Real.exp x •
        (cexp (-(cexp (ζ + θ * I) * Real.exp x)) • q (Real.exp x * cexp (θ * I))) := by
  have h1 : cexp (x + θ * I) = Real.exp x * cexp (θ * I) := by rw [exp_add, ofReal_exp]
  have h2 : cexp (ζ + (x + θ * I)) = cexp (ζ + θ * I) * Real.exp x := by
    rw [ofReal_exp, ← exp_add]
    congr 1
    ring
  rw [h1, h2, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  rw [sub_eq_add_neg, exp_add (x + θ * I), h1]
  ring

private theorem rayLaplace_eq_integral_cexp_sub_cexp_smul (q : ℂ → E) (θ : ℝ) (ζ : ℂ) :
    rayLaplace q θ ζ =
      ∫ x : ℝ, cexp (x + θ * I - cexp (ζ + (x + θ * I))) • q (cexp (x + θ * I)) := by
  simp_rw [cexp_sub_cexp_smul_eq, integral_smul, rayLaplace_def]
  rw [integral_comp_exp (fun r : ℝ => cexp (-(cexp (ζ + θ * I) * r)) • q (r * cexp (θ * I)))]

private theorem integrable_cexp_sub_cexp_smul {q : ℂ → E} {θ : ℝ} {ζ : ℂ}
    (h : IntegrableOn (fun r : ℝ => cexp (-(cexp (ζ + θ * I) * r)) • q (r * cexp (θ * I)))
      (Ioi 0)) :
    Integrable fun x : ℝ => cexp (x + θ * I - cexp (ζ + (x + θ * I))) • q (cexp (x + θ * I)) := by
  simp_rw [cexp_sub_cexp_smul_eq]
  exact ((integrable_comp_exp
    (fun r : ℝ => cexp (-(cexp (ζ + θ * I) * r)) • q (r * cexp (θ * I)))).2 h).smul _

/-! ### Gluing -/

/-- Between two directions `θ` and `θ'` whose strips contain `ζ`, `Re (exp (ζ + iy))` stays above
its smaller value at the two ends. -/
private theorem min_re_cexp_le_re_cexp {ζ : ℂ} {θ θ' y : ℝ} (hθ : |ζ.im + θ| < π / 2)
    (hθ' : |ζ.im + θ'| < π / 2) (hy : y ∈ [[θ, θ']]) :
    min (cexp (ζ + θ * I)).re (cexp (ζ + θ' * I)).re ≤ (cexp (ζ + y * I)).re := by
  have him : ∀ φ : ℝ, (cexp (ζ + φ * I)).re = Real.exp ζ.re * Real.cos (ζ.im + φ) := fun φ => by
    simp [exp_re]
  rw [him, him, him, ← mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have habs : |ζ.im + y| ≤ max |ζ.im + θ| |ζ.im + θ'| := by
    rcases mem_uIcc.1 hy with hy | hy
    · exact abs_le_max_abs_abs (by linarith [hy.1]) (by linarith [hy.2])
    · rw [max_comm]; exact abs_le_max_abs_abs (by linarith [hy.1]) (by linarith [hy.2])
  rw [← Real.cos_abs (ζ.im + y)]
  rcases le_total |ζ.im + θ| |ζ.im + θ'| with h | h
  · rw [max_eq_right h] at habs
    refine (min_le_right _ _).trans ?_
    rw [← Real.cos_abs (ζ.im + θ')]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs
  · rw [max_eq_left h] at habs
    refine (min_le_left _ _).trans ?_
    rw [← Real.cos_abs (ζ.im + θ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs

/-- The integrand `e^{w - e^{ζ + w}} q (e^w)` of the logarithmic coordinate is holomorphic on the
strip `α₁ < Im w < α₂` when `q` is holomorphic on the sector `α₁ < arg t < α₂` inside `[-π, π]`. -/
private theorem differentiableOn_cexp_sub_cexp_smul {q : ℂ → E} {α₁ α₂ : ℝ} (hα₁ : -π ≤ α₁)
    (hα₂ : α₂ ≤ π) (hq : DifferentiableOn ℂ q {t | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂}) (ζ : ℂ) :
    DifferentiableOn ℂ (fun w => cexp (w - cexp (ζ + w)) • q (cexp w))
      {w : ℂ | α₁ < w.im ∧ w.im < α₂} := by
  refine (by fun_prop : Differentiable ℂ fun w => cexp (w - cexp (ζ + w))).differentiableOn.smul
    (hq.comp (by fun_prop) fun w hw => ?_)
  have h := ofReal_mul_cexp_mem_sector hα₁ hα₂ (Real.exp_pos w.re) hw
  rwa [ofReal_exp, ← exp_add, re_add_im] at h

/-- On the line `Im w = y`, the integrand `e^{w - e^{ζ + w}} q (e^w)` of the logarithmic
coordinate is bounded by `M (u^a + u) exp (-(c - σ) u)` at `u = e^{Re w}` when
`c ≤ Re (exp (ζ + iy))` and `‖q (u e^{iy})‖ ≤ M (u^{a - 1} + 1) exp (σ u)`. -/
private theorem norm_cexp_sub_cexp_smul_le {q : ℂ → E} {ζ : ℂ} {M a σ c x y : ℝ}
    (hq : ‖q (Real.exp x * cexp (y * I))‖ ≤
      M * ((Real.exp x ^ (a - 1) + 1) * Real.exp (σ * Real.exp x)))
    (hc : c ≤ (cexp (ζ + y * I)).re) :
    ‖cexp (x + y * I - cexp (ζ + (x + y * I))) • q (cexp (x + y * I))‖ ≤
      M * (Real.exp x ^ a + Real.exp x) * Real.exp (-(c - σ) * Real.exp x) := by
  set u := Real.exp x
  have hu : 0 < u := Real.exp_pos x
  have h1 : cexp (x + y * I) = u * cexp (y * I) := by rw [exp_add, ofReal_exp]
  have h2 : (cexp (ζ + (x + y * I))).re = u * (cexp (ζ + y * I)).re := by
    rw [show ζ + (x + y * I) = x + (ζ + y * I) by ring, exp_add, ← ofReal_exp, re_ofReal_mul]
  have h3 : (x + y * I - cexp (ζ + (x + y * I))).re = x - u * (cexp (ζ + y * I)).re := by
    rw [sub_re, h2]; simp
  calc ‖cexp (x + y * I - cexp (ζ + (x + y * I))) • q (cexp (x + y * I))‖
      = Real.exp (x - u * (cexp (ζ + y * I)).re) * ‖q (u * cexp (y * I))‖ := by
        rw [norm_smul, norm_exp, h3, h1]
    _ ≤ Real.exp (x - u * c) * (M * ((u ^ (a - 1) + 1) * Real.exp (σ * u))) :=
        mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) hq (norm_nonneg _) (Real.exp_pos _).le
    _ = M * (u ^ a + u) * Real.exp (-(c - σ) * u) := by
        rw [show x - u * c = x + -(c * u) by ring, Real.exp_add,
          show -(c - σ) * u = -(c * u) + σ * u by ring, Real.exp_add, Real.rpow_sub_one hu.ne']
        field_simp
        ring

/-- For `0 < a` and `0 < b`, `M (u^a + u) exp (-b u)` at `u = e^x` tends to `0` both as
`x → ∞` and as `x → -∞`. -/
private theorem tendsto_mul_rpow_add_mul_exp_comp_exp {M a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto ((fun u => M * (u ^ a + u) * Real.exp (-b * u)) ∘ Real.exp) atTop (𝓝 0) ∧
      Tendsto ((fun u => M * (u ^ a + u) * Real.exp (-b * u)) ∘ Real.exp) atBot (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb).add
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb)).const_mul M
    simp only [Real.rpow_one, add_zero, mul_zero] at h
    exact (h.congr fun u => by ring).comp Real.tendsto_exp_atTop
  · have hcont : Continuous fun u : ℝ => M * (u ^ a + u) * Real.exp (-b * u) := by
      have : Continuous fun u : ℝ => u ^ a := Real.continuous_rpow_const ha.le
      fun_prop
    simpa [Real.zero_rpow ha.ne'] using (hcont.tendsto 0).comp Real.tendsto_exp_atBot

/-- **Gluing of Laplace integrals along neighbouring rays** (DLMF §2.4(i)). Let `q` be
holomorphic on the open sector `α₁ < arg t < α₂` inside `[-π, π]`, with `O(|t|^{a - 1})`
behaviour at `0` (`0 < a`) and growth `O(exp (σ |t|))` at infinity on its closed subsectors.
Then the Laplace integrals along any two rays of the sector agree on the intersection of their
strips. -/
theorem eqOn_rayLaplace {q : ℂ → E} {α₁ α₂ σ a θ θ' : ℝ}
    (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (hq : DifferentiableOn ℂ q {t | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂}) (ha : 0 < a)
    (h0 : ∀ δ > 0, q =O[𝓝[{t | t ≠ 0 ∧ α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}] 0]
      fun t => ‖t‖ ^ (a - 1))
    (hgrowth : ∀ δ > 0, q =O[Bornology.cobounded ℂ ⊓ 𝓟 {t | α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}]
      fun t => Real.exp (σ * ‖t‖))
    (hθ : θ ∈ Ioo α₁ α₂) (hθ' : θ' ∈ Ioo α₁ α₂) :
    EqOn (rayLaplace q θ) (rayLaplace q θ') (rayLaplaceDomain σ θ ∩ rayLaplaceDomain σ θ') := by
  wlog hle : θ ≤ θ' generalizing θ θ'
  · exact fun ζ hζ => (this hθ' hθ (le_of_not_ge hle) ⟨hζ.2, hζ.1⟩).symm
  rintro ζ ⟨hζ, hζ'⟩
  rw [mem_rayLaplaceDomain] at hζ hζ'
  set f : ℂ → E := fun w => cexp (w - cexp (ζ + w)) • q (cexp w)
  set c := min (cexp (ζ + θ * I)).re (cexp (ζ + θ' * I)).re
  -- the bound on `f` along vertical segments, which tends to `0` at both ends
  obtain ⟨M, hM⟩ := exists_norm_le_of_isBigO hα₁ hα₂ hq.continuousOn h0 hgrowth hθ.1 hθ'.2
  set H : ℝ → ℝ := fun u => M * (u ^ a + u) * Real.exp (-(c - σ) * u)
  have hbound : ∀ x : ℝ, ∀ y ∈ Icc θ θ', ‖f (x + y * I)‖ ≤ (H ∘ Real.exp) x := fun x y hy =>
    norm_cexp_sub_cexp_smul_le (hM _ (Real.exp_pos x) y hy)
      (min_re_cexp_le_re_cexp hζ.1 hζ'.1 (Icc_subset_uIcc hy))
  obtain ⟨hHtop, hHbot⟩ :=
    tendsto_mul_rpow_add_mul_exp_comp_exp (M := M) ha (by linarith [lt_min hζ.2 hζ'.2] : 0 < c - σ)
  -- shift the vertical line `Re z = -θ` to `Re z = -θ'` for `F z = f (-i z)`, which carries
  -- the vertical lines to the horizontal lines `Im w = θ` and `Im w = θ'`
  have hrot : ∀ x y : ℝ, -I * ((x : ℂ) + y * I) = y + (-x : ℝ) * I := fun x y => by
    push_cast
    linear_combination (-(y : ℂ)) * I_sq
  have hF : DifferentiableOn ℂ (fun z => f (-I * z)) {z : ℂ | -θ' ≤ z.re ∧ z.re ≤ -θ} := by
    refine (differentiableOn_cexp_sub_cexp_smul hα₁ hα₂ hq ζ).comp (by fun_prop) fun z hz => ?_
    simp only [mem_ofPred_eq, neg_mul, neg_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add]
    constructor <;> linarith [hz.1, hz.2, hθ.1, hθ'.2]
  have hint : ∀ φ ∈ Ioo α₁ α₂, σ < (cexp (ζ + φ * I)).re →
      Integrable fun y : ℝ => f (-I * ((-φ : ℝ) + y * I)) := fun φ hφ hσφ => by
    simpa only [hrot, neg_neg] using integrable_cexp_sub_cexp_smul
      (integrableOn_cexp_neg_mul_smul_ray hα₁ hα₂ hq.continuousOn ha h0 hgrowth hφ hσφ)
  have hhor : Tendsto (fun T : ℝ => ∫ s : ℝ in -θ'..-θ, f (-I * (s + T * I))) (cocompact ℝ)
      (𝓝 0) := by
    have hG : Tendsto (H ∘ Real.exp) (cocompact ℝ) (𝓝 0) := by
      rw [cocompact_eq_atBot_atTop]; exact hHbot.sup hHtop
    refine squeeze_zero_norm (fun T => intervalIntegral.norm_integral_le_of_norm_le_const
      fun x hx => ?_) (by simpa using hG.mul_const |-θ - -θ'|)
    rw [hrot]
    have hx' := uIoc_subset_uIcc hx
    rw [uIcc_of_le (by linarith)] at hx'
    exact hbound T (-x) ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
  have h := TauCeti.Contour.integral_vertical_eq_of_differentiableOn (by linarith) hF.continuousOn
    (hF.mono fun z hz => ⟨hz.1.le, hz.2.le⟩) (hint θ hθ hζ.2) (hint θ' hθ' hζ'.2) hhor
  simp only [hrot, neg_neg] at h
  rw [rayLaplace_eq_integral_cexp_sub_cexp_smul, rayLaplace_eq_integral_cexp_sub_cexp_smul]
  exact h

/-- **Holomorphy and gluing of Laplace integrals along rays** (DLMF §2.4(i)). Let `q` be
holomorphic on the open sector `α₁ < arg t < α₂` inside `[-π, π]`, with `O(|t|^{a - 1})`
behaviour at `0` (`0 < a`) and growth `O(exp (σ |t|))` at infinity on its closed subsectors.
Then for any two directions `θ`, `θ'` of the sector, `rayLaplace q θ` is holomorphic on its strip
`rayLaplaceDomain σ θ` and agrees with `rayLaplace q θ'` on the intersection of their strips. -/
theorem rayLaplace_differentiableOn_and_eqOn {q : ℂ → E} {α₁ α₂ σ a θ θ' : ℝ}
    (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (hq : DifferentiableOn ℂ q {t | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂}) (ha : 0 < a)
    (h0 : ∀ δ > 0, q =O[𝓝[{t | t ≠ 0 ∧ α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}] 0]
      fun t => ‖t‖ ^ (a - 1))
    (hgrowth : ∀ δ > 0, q =O[Bornology.cobounded ℂ ⊓ 𝓟 {t | α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}]
      fun t => Real.exp (σ * ‖t‖))
    (hθ : θ ∈ Ioo α₁ α₂) (hθ' : θ' ∈ Ioo α₁ α₂) :
    DifferentiableOn ℂ (rayLaplace q θ) (rayLaplaceDomain σ θ) ∧
      EqOn (rayLaplace q θ) (rayLaplace q θ') (rayLaplaceDomain σ θ ∩ rayLaplaceDomain σ θ') :=
  ⟨differentiableOn_rayLaplace fun _ hw =>
      integrableOn_cexp_neg_mul_smul_ray hα₁ hα₂ hq.continuousOn ha h0 hgrowth hθ hw,
    eqOn_rayLaplace hα₁ hα₂ hq ha h0 hgrowth hθ hθ'⟩

/-! ### Watson's lemma along a ray -/

/-- The expansion `q (t) ∼ ∑ c_s t^{α_s - 1}` on the closed subsectors gives, along the ray
`t = r e^{iθ}`, the expansion `e^{iθ} q (r e^{iθ}) ∼ ∑ c_s e^{iθ α_s} r^{α_s - 1}` as `r → 0+`. -/
private theorem isBigO_cexp_mul_comp_ray_sub_sum {q : ℂ → ℂ} {α₁ α₂ θ : ℝ} {α c : ℕ → ℂ}
    (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (hexp : ∀ δ > 0, ∀ N, (fun t => q t - ∑ s ∈ Finset.range N, c s * t ^ (α s - 1))
      =O[𝓝[{t | t ≠ 0 ∧ α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}] 0] fun t => ‖t‖ ^ ((α N).re - 1))
    (hθ : θ ∈ Ioo α₁ α₂) (N : ℕ) :
    (fun r : ℝ => cexp (θ * I) * q (r * cexp (θ * I)) -
      ∑ s ∈ Finset.range N, c s * cexp (θ * I * α s) * (r : ℂ) ^ (α s - 1))
      =O[𝓝[>] 0] fun r => r ^ ((α N).re - 1) := by
  have hθπ : θ ∈ Ioc (-π) π := ⟨hα₁.trans_lt hθ.1, (hθ.2.trans_le hα₂).le⟩
  obtain ⟨δ, hδ, hS⟩ := exists_mem_closedSubsector hα₁ hα₂ hθ.1 hθ.2 (θ₂ := θ)
  have hray : Tendsto (fun r : ℝ => (r : ℂ) * cexp (θ * I)) (𝓝[>] 0)
      (𝓝[{t | t ≠ 0 ∧ α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun r (hr : 0 < r) =>
      ⟨mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _), hS r hr θ ⟨le_rfl, le_rfl⟩⟩⟩
    have h : Continuous fun r : ℝ => (r : ℂ) * cexp (θ * I) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (((hexp δ hδ N).comp_tendsto hray).const_mul_left (cexp (θ * I))).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have harg : arg ((r : ℂ) * cexp (θ * I)) = arg (r : ℂ) + θ := by
      rw [arg_ofReal_mul_exp_mul_I hr hθπ, arg_ofReal_of_nonneg hr.le, zero_add]
    simp only [Function.comp_apply, mul_exp_mul_I_cpow_of_arg_eq harg]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show θ * I * α s = θ * I * (α s - 1) + θ * I by ring, exp_add]
    ring
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [Function.comp_apply, norm_ofReal_mul_exp_mul_I hr.le]

/-- **Watson's lemma along a rotated ray, in logarithmic coordinates.** Let `q` be continuous on
the open sector `α₁ < arg t < α₂` inside `[-π, π]`, with the expansion
`q (t) ∼ ∑ c_s t^{α_s - 1}` at `0` (`0 < Re α_s`) and growth `O(exp (σ |t|))` at infinity on its
closed subsectors. Then for every direction `θ` of the sector and every `δ > 0`,
`rayLaplace q θ ζ ∼ ∑ Γ(α_s) c_s exp (-α_s ζ)` as `Re ζ → ∞` with `|Im ζ + θ| ≤ π / 2 - δ`.
In `z = exp ζ` this is `∫₀^{∞ e^{iθ}} e^{-z t} q (t) dt ∼ ∑ Γ(α_s) c_s z^{-α_s}` (DLMF §2.4(i)),
where `z^{-α_s}` means the branch `exp (-α_s ζ)` fixed by `ζ`; it is the principal power when
`-π < Im ζ ≤ π`, and can differ from it otherwise. -/
theorem hasAsymptoticExpansion_rayLaplace {q : ℂ → ℂ} {α₁ α₂ σ θ δ : ℝ} {α c : ℕ → ℂ}
    (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (hq : ContinuousOn q {t | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂}) (hα : ∀ s, 0 < (α s).re)
    (hexp : ∀ δ > 0, ∀ N, (fun t => q t - ∑ s ∈ Finset.range N, c s * t ^ (α s - 1))
      =O[𝓝[{t | t ≠ 0 ∧ α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}] 0] fun t => ‖t‖ ^ ((α N).re - 1))
    (hgrowth : ∀ δ > 0, q =O[Bornology.cobounded ℂ ⊓ 𝓟 {t | α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}]
      fun t => Real.exp (σ * ‖t‖))
    (hθ : θ ∈ Ioo α₁ α₂) (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap re atTop ⊓ 𝓟 {ζ | |ζ.im + θ| ≤ π / 2 - δ})
      (fun s ζ => cexp (-(α s * ζ))) (fun s => Gamma (α s) * c s) (rayLaplace q θ) := by
  -- the function on the positive axis whose Laplace integral is `rayLaplace q θ`
  set p : ℝ → ℂ := fun r => cexp (θ * I) * q (r * cexp (θ * I))
  -- its absolute convergence
  have hint : IntegrableOn (fun r => Real.exp (-(σ + 1) * r) • p r) (Ioi 0) := by
    have h : IntegrableOn (fun r : ℝ => cexp (θ * I) *
        (cexp (-(((σ + 1 : ℝ) : ℂ) * r)) • q (r * cexp (θ * I)))) (Ioi 0) :=
      (integrableOn_cexp_neg_mul_smul_ray hα₁ hα₂ hq (hα 0)
        (fun δ hδ => by simpa using hexp δ hδ 0) hgrowth hθ (by simp)).const_mul _
    refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [p, real_smul, ofReal_exp, smul_eq_mul, ofReal_neg, ofReal_mul, neg_mul]
    ring
  -- Watson's lemma in the sector `|arg z| ≤ π / 2 - δ`, pulled back along `z = exp (ζ + iθ)`
  have hW := hasAsymptoticExpansion_laplace_sector_of_re_pos hα hδ hint
    (isBigO_cexp_mul_comp_ray_sub_sum hα₁ hα₂ hexp hθ)
  have hstrip : ∀ᶠ ζ in comap re atTop ⊓ 𝓟 {ζ : ℂ | |ζ.im + θ| ≤ π / 2 - δ},
      |ζ.im + θ| ≤ π / 2 - δ := mem_inf_of_right (mem_principal_self _)
  -- in the logarithmic coordinate, `z ^ (-α_s) = e^{-iθ α_s} exp (-α_s ζ)`
  have h := (hW.comp_tendsto (tendsto_exp_add_mul_I_cobounded_sector θ (π / 2 - δ))).smul_scale
    (ψ := fun s ζ => cexp (-(α s * ζ))) (κ := fun s => cexp (-(α s * (θ * I)))) fun s => by
      filter_upwards [hstrip] with ζ hζ
      have := abs_le.1 hζ
      rw [exp_cpow (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos]),
        ← exp_add]
      congr 1
      ring
  refine (h.congr' (Eventually.of_forall fun ζ => ?_)).congr_coeff fun s => ?_
  · simp only [Function.comp_apply, rayLaplace_def, p, smul_eq_mul, ← integral_const_mul]
    congr 1 with r
    ring
  · have hκ : cexp (-(α s * (θ * I))) * cexp (θ * I * α s) = 1 := by
      rw [← exp_add, show -(α s * (θ * I)) + θ * I * α s = 0 by ring, exp_zero]
    calc cexp (-(α s * (θ * I))) • (Gamma (α s) * (c s * cexp (θ * I * α s)))
        = Gamma (α s) * c s * (cexp (-(α s * (θ * I))) * cexp (θ * I * α s)) := by
          rw [smul_eq_mul]; ring
      _ = Gamma (α s) * c s := by rw [hκ, mul_one]

/-- For `0 < Re α` and `0 < Re w`, the integrand `e^{-w r} q (r e^{iθ})` of `rayLaplace`, with
`q (t) = t^{α - 1}`, is absolutely integrable on `(0, ∞)` in every direction `θ`. -/
theorem integrableOn_cexp_neg_mul_smul_ray_cpow {α w : ℂ} (hα : 0 < α.re) (θ : ℝ)
    (hw : 0 < w.re) :
    IntegrableOn (fun r : ℝ => cexp (-(w * r)) • ((r : ℂ) * cexp (θ * I)) ^ (α - 1)) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((integrableOn_cpow_mul_exp_neg_mul_Ioi hα hw).mul_const
    (cexp (θ * I) ^ (α - 1))) (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  simp only [ofReal_mul_cpow hr.le, smul_eq_mul]
  ring

/-- For `q (t) = t^{α - 1}` with `0 < Re α`, the Laplace integral along every ray `θ ∈ (-π, π]` is
`Γ(α) exp (-α ζ)` on the strip `|Im ζ + θ| < π / 2`: the value does not depend on `θ`, and the
expansion of `hasAsymptoticExpansion_rayLaplace` has the single term `Γ(α) exp (-α ζ)`. -/
theorem rayLaplace_cpow_sub_one {α ζ : ℂ} {θ : ℝ} (hα : 0 < α.re) (hθ : θ ∈ Ioc (-π) π)
    (hζ : |ζ.im + θ| < π / 2) :
    rayLaplace (fun t => t ^ (α - 1)) θ ζ = Gamma α * cexp (-(α * ζ)) := by
  have him := abs_lt.1 hζ
  have hre := re_exp_pos_of_abs_im_lt (x := ζ + θ * I) (by simpa using hζ)
  have hint :
      ∫ r in Ioi (0 : ℝ), cexp (-(cexp (ζ + θ * I) * r)) • ((r : ℂ) * cexp (θ * I)) ^ (α - 1) =
        cexp (θ * I * (α - 1)) * (Gamma α * cexp (ζ + θ * I) ^ (-α)) := by
    rw [← integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hα hre, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    have harg : arg ((r : ℂ) * cexp (θ * I)) = arg (r : ℂ) + θ := by
      rw [arg_ofReal_mul_exp_mul_I hr hθ, arg_ofReal_of_nonneg hr.le, zero_add]
    rw [smul_eq_mul, mul_exp_mul_I_cpow_of_arg_eq harg]
    ring
  rw [rayLaplace_def, hint, exp_cpow (by simp; linarith [Real.pi_pos])
    (by simp; linarith [Real.pi_pos]), smul_eq_mul]
  have hexp : θ * I + (θ * I * (α - 1) + -α * (ζ + θ * I)) = -(α * ζ) := by ring
  calc cexp (θ * I) * (cexp (θ * I * (α - 1)) * (Gamma α * cexp (-α * (ζ + θ * I))))
      = Gamma α * cexp (θ * I + (θ * I * (α - 1) + -α * (ζ + θ * I))) := by
        simp only [exp_add]
        ring
    _ = Gamma α * cexp (-(α * ζ)) := by rw [hexp]

end TauCeti
