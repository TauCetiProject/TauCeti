/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Deriv.Const
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Integral.SublevelGrowth

/-!
# Monotonicity of area for approximately holomorphic maps

Let `u` be a `C²` map from an open set `U ⊆ ℂ`, with coordinate `z = s + i t`, to a complex inner
product space `E`, and let `x₀` be a point of `E`. This file extends the monotonicity theorem for
holomorphic curves to maps which are holomorphic only up to an error that vanishes at `x₀`:

`‖∂ₛu + i ∂ₜu‖ ≤ C ‖u - x₀‖ ‖∂ₛu‖`.

If the sets `{z ∈ U | ‖u z - x₀‖ ≤ t}`, `t < r`, are compact, then `e^{4 C t} A(t) / t²` is
nondecreasing in `t ∈ (0, r)`, where `A(t)` is the integral of `‖∂ₛu‖²` over the preimage of the
ball of radius `t` around `x₀`. If moreover `u z₀ = x₀` and `u` is immersed at `z₀`, then
`π t² ≤ e^{4 C t} A(t)`.

The error term is what an almost complex structure `J` with variable coefficients produces: a
`J`-holomorphic curve, in complex linear coordinates for the constant structure `J x₀`, satisfies
the inequality with `C` proportional to the Lipschitz constant of `J`.

The proof is an application of Stokes' theorem. The one-form `Re ⟪i x, dx⟫` is a primitive of twice
the standard symplectic form. Cutting its pullback by `u - x₀` off by `φ(‖u - x₀‖²)` and integrating
its exterior derivative gives an identity for an arbitrary `C²` map
(`TauCeti.setIntegral_mul_re_inner_I_smul_fderiv_eq`). The error bound turns it into the inequality
`(2 - 4 C t) I(t) ≤ t I'(t)` for the smoothed area `I(t) = ∫_U χ(‖u - x₀‖² / t²) ‖∂ₛu‖²`, which
integrates to the monotonicity by `TauCeti.monotoneOn_exp_mul_setIntegral_sep_lt_div_pow`. At an
immersed point the derivative is conformal, so `A(t) / t²` is at least nearly `π` for small `t`.

## Main results

* `TauCeti.setIntegral_mul_re_inner_I_smul_fderiv_eq`: the cut-off Stokes identity.
* `TauCeti.monotoneOn_exp_mul_setIntegral_mul_norm_fderiv_sq_div_sq`: monotonicity of the area
  weighted by a cutoff.
* `TauCeti.monotoneOn_exp_mul_setIntegral_norm_fderiv_sq_div_sq`: monotonicity of
  `e^{4 C t} A(t) / t²`.
* `TauCeti.pi_mul_sq_le_exp_mul_setIntegral_norm_fderiv_sq`: the lower bound
  `π t² ≤ e^{4 C t} A(t)` at the image of an immersed point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Chapter 4 (the monotonicity lemma).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real derivative of `z ↦ ‖u z‖²`. -/
private theorem hasFDerivAt_norm_sq_comp {u : ℂ → E} {z : ℂ} {u' : ℂ →L[ℝ] E}
    (hu : HasFDerivAt u u' z) :
    HasFDerivAt (fun z ↦ ‖u z‖ ^ 2)
      ((2 : ℝ) • reCLM ∘L (innerSL ℂ (u z)).restrictScalars ℝ ∘L u') z := by
  have h := reCLM.hasFDerivAt.comp z (hu.inner ℂ hu)
  have h1 : (fun z ↦ ‖u z‖ ^ 2) = ⇑reCLM ∘ fun t ↦ ⟪u t, u t⟫_ℂ := by
    ext z; simp [← Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
  rw [h1]
  refine h.congr_fderiv ?_
  ext v
  · simpa [two_mul] using inner_re_symm (𝕜 := ℂ) _ _

/-- The component in the direction `w` of the one-form `φ(‖u‖²) Re ⟪i u, du⟫`, the pullback by `u`
of a radially cut off primitive of twice the standard symplectic form. -/
private def radialForm (φ : ℝ → ℝ) (u : ℂ → E) (w z : ℂ) : ℝ :=
  φ (‖u z‖ ^ 2) * re ⟪I • u z, fderiv ℝ u z w⟫_ℂ

/-- The partial derivatives of the components of `TauCeti.radialForm`. -/
private theorem fderiv_radialForm {U : Set ℂ} {u : ℂ → E} {φ : ℝ → ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hφ : ContDiff ℝ 1 φ) {z : ℂ} (hz : z ∈ U) (v w : ℂ) :
    fderiv ℝ (radialForm φ u w) z v =
      deriv φ (‖u z‖ ^ 2) * (2 * re ⟪u z, fderiv ℝ u z v⟫_ℂ) * re ⟪I • u z, fderiv ℝ u z w⟫_ℂ +
      φ (‖u z‖ ^ 2) * (re ⟪I • fderiv ℝ u z v, fderiv ℝ u z w⟫_ℂ +
        re ⟪I • u z, fderiv ℝ (fderiv ℝ u) z v w⟫_ℂ) := by
  have hu2 : ContDiffAt ℝ 2 u z := hu.contDiffAt (hU.mem_nhds hz)
  have h1 : HasFDerivAt u (fderiv ℝ u z) z := (hu2.differentiableAt two_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
    ((hu2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h3 := (hφ.differentiable one_ne_zero (‖u z‖ ^ 2)).hasDerivAt.comp_hasFDerivAt z
    (hasFDerivAt_norm_sq_comp h1)
  have h4 := reCLM.hasFDerivAt.comp z
    ((h1.const_smul I).inner ℂ (h2.clm_apply (hasFDerivAt_const w z)))
  have h5 : HasFDerivAt (radialForm φ u w) _ z := h3.mul h4
  rw [h5.fderiv]
  simp
  ring

/-- The exterior derivative of `TauCeti.radialForm`: the second derivatives of `u` cancel. -/
private theorem fderiv_radialForm_sub {U : Set ℂ} {u : ℂ → E} {φ : ℝ → ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hφ : ContDiff ℝ 1 φ) {z : ℂ} (hz : z ∈ U) :
    fderiv ℝ (radialForm φ u I) z 1 - fderiv ℝ (radialForm φ u 1) z I =
      2 * (φ (‖u z‖ ^ 2) * re ⟪I • fderiv ℝ u z 1, fderiv ℝ u z I⟫_ℂ) +
      2 * (deriv φ (‖u z‖ ^ 2) *
        (re ⟪u z, fderiv ℝ u z 1⟫_ℂ * re ⟪I • u z, fderiv ℝ u z I⟫_ℂ -
          re ⟪u z, fderiv ℝ u z I⟫_ℂ * re ⟪I • u z, fderiv ℝ u z 1⟫_ℂ)) := by
  have hsymm : fderiv ℝ (fderiv ℝ u) z 1 I = fderiv ℝ (fderiv ℝ u) z I 1 :=
    (hu.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp) 1 I
  have hre : re ⟪I • fderiv ℝ u z I, fderiv ℝ u z 1⟫_ℂ =
      -re ⟪I • fderiv ℝ u z 1, fderiv ℝ u z I⟫_ℂ := by
    simpa [inner_smul_left] using inner_im_symm (𝕜 := ℂ) (fderiv ℝ u z I) (fderiv ℝ u z 1)
  rw [fderiv_radialForm hU hu hφ hz, fderiv_radialForm hU hu hφ hz, hsymm, hre]
  ring

omit [InnerProductSpace ℂ E] in
/-- A density `ψ(‖u‖²) g`, for `ψ` vanishing beyond `ρ`, is integrable on `U` when the sublevel set
`{‖u‖² ≤ ρ}` is compact. -/
private theorem integrableOn_comp_norm_sq_mul {U : Set ℂ} {u : ℂ → E} {ψ : ℝ → ℝ} {g : ℂ → ℝ}
    {ρ : ℝ} (hU : IsOpen U) (hu : ContinuousOn u U) (hψ : Continuous ψ) (hg : ContinuousOn g U)
    (hψρ : ∀ s, ρ < s → ψ s = 0) (hK : IsCompact {z ∈ U | ‖u z‖ ^ 2 ≤ ρ}) :
    IntegrableOn (fun z ↦ ψ (‖u z‖ ^ 2) * g z) U := by
  have hc : ContinuousOn (fun z ↦ ψ (‖u z‖ ^ 2) * g z) U := by fun_prop
  refine ((hc.mono (sep_subset _ _)).integrableOn_compact hK).of_forall_sdiff_eq_zero
    hU.measurableSet fun z hz ↦ ?_
  simp [hψρ _ (not_le.1 fun h ↦ hz.2 ⟨hz.1, h⟩)]

/-- The identity `TauCeti.setIntegral_mul_re_inner_I_smul_fderiv_eq` centred at the origin. -/
private theorem setIntegral_mul_re_inner_I_smul_fderiv_eq_aux {U : Set ℂ} {u : ℂ → E} {φ : ℝ → ℝ}
    {ρ : ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hφ : ContDiff ℝ 1 φ)
    (hφρ : ∀ s, ρ < s → φ s = 0) (hK : IsCompact {z ∈ U | ‖u z‖ ^ 2 ≤ ρ}) :
    ∫ z in U, φ (‖u z‖ ^ 2) * re ⟪I • fderiv ℝ u z 1, fderiv ℝ u z I⟫_ℂ =
      -∫ z in U, deriv φ (‖u z‖ ^ 2) *
        (re ⟪u z, fderiv ℝ u z 1⟫_ℂ * re ⟪I • u z, fderiv ℝ u z I⟫_ℂ -
          re ⟪u z, fderiv ℝ u z I⟫_ℂ * re ⟪I • u z, fderiv ℝ u z 1⟫_ℂ) := by
  have hcu : ContinuousOn u U := hu.continuousOn
  have hdu : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU le_rfl
  have h1 : ContinuousOn (fun z ↦ fderiv ℝ u z 1) U :=
    hdu.continuousOn.clm_apply continuousOn_const
  have hI : ContinuousOn (fun z ↦ fderiv ℝ u z I) U :=
    hdu.continuousOn.clm_apply continuousOn_const
  have hF (w v : ℂ) := integrableOn_and_setIntegral_fderiv_apply_eq_zero (μ := volume)
    (u := radialForm φ u w) hU
    ((hφ.comp_contDiffOn ((contDiff_norm_sq ℂ).comp_contDiffOn (hu.of_le one_le_two))).mul
      (reCLM.contDiff.comp_contDiffOn (((hu.of_le one_le_two).const_smul I).inner ℂ
        (hdu.clm_apply contDiffOn_const)))) hK (sep_subset _ _)
    (fun z hz ↦ by_contra fun h ↦ hz.2 (by
      simp [radialForm, hφρ _ (not_le.1 fun h' ↦ h ⟨hz.1, h'⟩)])) v
  have hA := integrableOn_comp_norm_sq_mul (g := fun z ↦
    re ⟪I • fderiv ℝ u z 1, fderiv ℝ u z I⟫_ℂ) hU hcu hφ.continuous (by fun_prop) hφρ hK
  have hB := integrableOn_comp_norm_sq_mul (g := fun z ↦
    re ⟪u z, fderiv ℝ u z 1⟫_ℂ * re ⟪I • u z, fderiv ℝ u z I⟫_ℂ -
      re ⟪u z, fderiv ℝ u z I⟫_ℂ * re ⟪I • u z, fderiv ℝ u z 1⟫_ℂ) hU hcu
    (hφ.continuous_deriv le_rfl) (by fun_prop)
    (fun s hs ↦ deriv_eq_zero_of_forall_le_eq (fun t ht ↦ hφρ t (hs.trans_le ht)) le_rfl) hK
  have key := integral_sub (hF I 1).1 (hF 1 I).1
  rw [(hF I 1).2, (hF 1 I).2, sub_zero, setIntegral_congr_fun hU.measurableSet
    fun z hz ↦ fderiv_radialForm_sub hU hu hφ hz,
    integral_add (hA.const_mul 2) (hB.const_mul 2), integral_const_mul, integral_const_mul] at key
  linarith

/-- **The cut-off Stokes identity.** Let `u` be a `C²` map from an open set `U ⊆ ℂ` to a complex
inner product space, `x₀` a point, and `φ` a `C¹` cutoff vanishing on `(ρ, ∞)` such that the
sublevel set `{z ∈ U | ‖u z - x₀‖² ≤ ρ}` is compact. Write `x = u - x₀`. Then

`∫_U φ(‖x‖²) Re ⟪i ∂ₛu, ∂ₜu⟫`
`  = -∫_U φ'(‖x‖²) (Re ⟪x, ∂ₛu⟫ Re ⟪i x, ∂ₜu⟫ - Re ⟪x, ∂ₜu⟫ Re ⟪i x, ∂ₛu⟫)`.

The left side is the pullback of the standard symplectic form, weighted by the cutoff. No
Cauchy–Riemann equation is assumed. -/
theorem setIntegral_mul_re_inner_I_smul_fderiv_eq {U : Set ℂ} {u : ℂ → E} {x₀ : E} {φ : ℝ → ℝ}
    {ρ : ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hφ : ContDiff ℝ 1 φ)
    (hφρ : ∀ s, ρ < s → φ s = 0) (hK : IsCompact {z ∈ U | ‖u z - x₀‖ ^ 2 ≤ ρ}) :
    ∫ z in U, φ (‖u z - x₀‖ ^ 2) * re ⟪I • fderiv ℝ u z 1, fderiv ℝ u z I⟫_ℂ =
      -∫ z in U, deriv φ (‖u z - x₀‖ ^ 2) *
        (re ⟪u z - x₀, fderiv ℝ u z 1⟫_ℂ * re ⟪I • (u z - x₀), fderiv ℝ u z I⟫_ℂ -
          re ⟪u z - x₀, fderiv ℝ u z I⟫_ℂ * re ⟪I • (u z - x₀), fderiv ℝ u z 1⟫_ℂ) := by
  have key := setIntegral_mul_re_inner_I_smul_fderiv_eq_aux hU (hu.sub contDiffOn_const) hφ hφρ hK
  simpa only [fderiv_sub_const] using key

/-- If `b` is `i a` up to an error of size `δ ‖a‖`, the area `Re ⟪i a, b⟫` spanned by `a` and `b`
is at least `(1 - δ) ‖a‖²`. -/
private theorem one_sub_mul_norm_sq_le_re_inner {a b : E} {δ : ℝ} (h : ‖a + I • b‖ ≤ δ * ‖a‖) :
    (1 - δ) * ‖a‖ ^ 2 ≤ re ⟪I • a, b⟫_ℂ := by
  have hb : b = I • a - I • (a + I • b) := by
    rw [smul_add, smul_smul, I_mul_I, neg_one_smul]; abel
  have h1 : re ⟪I • a, b⟫_ℂ = ‖a‖ ^ 2 - re ⟪a, a + I • b⟫_ℂ := by
    conv_lhs => rw [hb]
    rw [inner_sub_right, inner_smul_left_eq_star_smul, inner_smul_right,
      inner_smul_left_eq_star_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow, sub_eq_add_neg]
  have h2 : re ⟪a, a + I • b⟫_ℂ ≤ ‖a‖ * (δ * ‖a‖) :=
    (re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by gcongr))
  rw [h1]
  linarith

/-- If `b` is `i a` up to an error of size `δ ‖a‖`, the area of the projection of the parallelogram
spanned by `a` and `b` to the complex line of `x`, scaled by `‖x‖²`, is at most
`(1 + δ) ‖x‖² ‖a‖²`. -/
private theorem re_inner_mul_re_inner_sub_le {x a b : E} {δ : ℝ} (h : ‖a + I • b‖ ≤ δ * ‖a‖) :
    re ⟪x, a⟫_ℂ * re ⟪I • x, b⟫_ℂ - re ⟪x, b⟫_ℂ * re ⟪I • x, a⟫_ℂ ≤
      (1 + δ) * (‖x‖ ^ 2 * ‖a‖ ^ 2) := by
  have hb : ⟪x, b⟫_ℂ = I * ⟪x, a⟫_ℂ - I * ⟪x, a + I • b⟫_ℂ := by
    rw [inner_add_right, inner_smul_right, mul_add, ← mul_assoc I I, I_mul_I]; ring
  have hp : ‖⟪x, a⟫_ℂ‖ ≤ ‖x‖ * ‖a‖ := norm_inner_le_norm _ _
  have hm : ‖⟪x, a + I • b⟫_ℂ‖ ≤ ‖x‖ * (δ * ‖a‖) := (norm_inner_le_norm _ _).trans (by gcongr)
  have h1 : re ⟪x, a⟫_ℂ * re ⟪I • x, b⟫_ℂ - re ⟪x, b⟫_ℂ * re ⟪I • x, a⟫_ℂ =
      ‖⟪x, a⟫_ℂ‖ ^ 2 - re ((starRingEnd ℂ) ⟪x, a⟫_ℂ * ⟪x, a + I • b⟫_ℂ) := by
    rw [inner_smul_left, inner_smul_left, hb, Complex.sq_norm, normSq_apply]
    simp only [mul_re, mul_im, sub_re, sub_im, conj_re, conj_im, I_re, I_im]
    ring
  have h2 : -re ((starRingEnd ℂ) ⟪x, a⟫_ℂ * ⟪x, a + I • b⟫_ℂ) ≤
      (‖x‖ * ‖a‖) * (‖x‖ * (δ * ‖a‖)) := by
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ?_)
    rw [norm_mul, norm_conj]
    gcongr
  rw [h1]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hp 2]

/-- The arithmetic of the almost-Euler inequality. -/
private theorem two_sub_mul_le {x A T : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A)
    (h : (1 - x) * A ≤ (1 + x) * T) : (2 - 4 * x) * A ≤ 2 * T := by
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 1 + x)
  nlinarith [mul_nonneg (sq_nonneg x) hA]

/-- **The monotonicity inequality.** For a nonincreasing cutoff `φ` vanishing beyond `t²`, the
identity `TauCeti.setIntegral_mul_re_inner_I_smul_fderiv_eq` bounds the weighted area
`∫_U φ(‖u - x₀‖²) ‖∂ₛu‖²` by `-∫_U φ'(‖u - x₀‖²) ‖u - x₀‖² ‖∂ₛu‖²`, up to factors `1 ∓ C t`. -/
private theorem one_sub_mul_setIntegral_le {U : Set ℂ} {u : ℂ → E} {x₀ : E} {C t : ℝ} {φ : ℝ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hC : 0 ≤ C)
    (hCR : ∀ z ∈ U, ‖fderiv ℝ u z 1 + I • fderiv ℝ u z I‖ ≤ C * ‖u z - x₀‖ * ‖fderiv ℝ u z 1‖)
    (hφ : ContDiff ℝ 1 φ) (hφa : Antitone φ) (hφ0 : ∀ s, 0 ≤ φ s) (hφρ : ∀ s, t ^ 2 < s → φ s = 0)
    (ht : 0 < t) (hK : IsCompact {z ∈ U | ‖u z - x₀‖ ^ 2 ≤ t ^ 2}) :
    (1 - C * t) * ∫ z in U, φ (‖u z - x₀‖ ^ 2) * ‖fderiv ℝ u z 1‖ ^ 2 ≤
      (1 + C * t) * -∫ z in U, deriv φ (‖u z - x₀‖ ^ 2) *
        (‖u z - x₀‖ ^ 2 * ‖fderiv ℝ u z 1‖ ^ 2) := by
  have hcu : ContinuousOn (fun z ↦ u z - x₀) U := hu.continuousOn.sub continuousOn_const
  have hdu : ContinuousOn (fderiv ℝ u) U := hu.continuousOn_fderiv_of_isOpen hU one_le_two
  have h1 : ContinuousOn (fun z ↦ fderiv ℝ u z 1) U := hdu.clm_apply continuousOn_const
  have hI : ContinuousOn (fun z ↦ fderiv ℝ u z I) U := hdu.clm_apply continuousOn_const
  have hint {ψ : ℝ → ℝ} {g : ℂ → ℝ} (hψ : Continuous ψ) (hψρ : ∀ s, t ^ 2 < s → ψ s = 0)
      (hg : ContinuousOn g U) : IntegrableOn (fun z ↦ ψ (‖u z - x₀‖ ^ 2) * g z) U :=
    integrableOn_comp_norm_sq_mul hU hcu hψ hg hψρ hK
  have hdφc : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hdφρ : ∀ s, t ^ 2 < s → deriv φ s = 0 := fun s hs ↦
    deriv_eq_zero_of_forall_le_eq (fun t ht ↦ hφρ t (hs.trans_le ht)) le_rfl
  -- On the support of the cutoff the defect is at most `C t ‖∂ₛu‖`.
  have hδ {z : ℂ} (hz : z ∈ U) (hzt : ‖u z - x₀‖ ^ 2 ≤ t ^ 2) :
      ‖fderiv ℝ u z 1 + I • fderiv ℝ u z I‖ ≤ C * t * ‖fderiv ℝ u z 1‖ :=
    (hCR z hz).trans (by
      gcongr
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht.le two_ne_zero).1 hzt)
  calc (1 - C * t) * ∫ z in U, φ (‖u z - x₀‖ ^ 2) * ‖fderiv ℝ u z 1‖ ^ 2
      ≤ ∫ z in U, φ (‖u z - x₀‖ ^ 2) * re ⟪I • fderiv ℝ u z 1, fderiv ℝ u z I⟫_ℂ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on ((hint hφ.continuous hφρ (by fun_prop)).const_mul _)
          (hint hφ.continuous hφρ (by fun_prop)) hU.measurableSet fun z hz ↦ ?_
        rcases le_or_gt (‖u z - x₀‖ ^ 2) (t ^ 2) with hzt | hzt
        · rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (one_sub_mul_norm_sq_le_re_inner (hδ hz hzt)) (hφ0 _)
        · simp [hφρ _ hzt]
    _ = _ := setIntegral_mul_re_inner_I_smul_fderiv_eq hU hu hφ hφρ hK
    _ ≤ _ := by
        rw [mul_neg, neg_le_neg_iff, ← integral_const_mul]
        refine setIntegral_mono_on ((hint hdφc hdφρ (by fun_prop)).const_mul _)
          (hint hdφc hdφρ (by fun_prop)) hU.measurableSet fun z hz ↦ ?_
        rcases le_or_gt (‖u z - x₀‖ ^ 2) (t ^ 2) with hzt | hzt
        · rw [mul_left_comm]
          exact mul_le_mul_of_nonpos_left (re_inner_mul_re_inner_sub_le (hδ hz hzt))
            hφa.deriv_nonpos
        · simp [hdφρ _ hzt]

/-- **The almost-Euler inequality.** The weighted area `I(t) = ∫_U χ(‖u - x₀‖² / t²) ‖∂ₛu‖²`
satisfies `(2 - 4 C t) I(t) ≤ t I'(t)`: this is `TauCeti.one_sub_mul_setIntegral_le` for the cutoff
`χ(· / t²)`. -/
private theorem two_sub_mul_setIntegral_le {U : Set ℂ} {u : ℂ → E} {x₀ : E} {C t : ℝ} {χ : ℝ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hC : 0 ≤ C)
    (hCR : ∀ z ∈ U, ‖fderiv ℝ u z 1 + I • fderiv ℝ u z I‖ ≤ C * ‖u z - x₀‖ * ‖fderiv ℝ u z 1‖)
    (hχ : ContDiff ℝ 1 χ) (hχa : Antitone χ) (hχ1 : ∀ s, 1 < s → χ s = 0) (ht : 0 < t)
    (hK : IsCompact {z ∈ U | ‖u z - x₀‖ ≤ t}) :
    (2 - 4 * (C * t)) * ∫ z in U, χ (‖u z - x₀‖ ^ 2 / t ^ 2) * ‖fderiv ℝ u z 1‖ ^ 2 ≤
      t * ∫ z in U, deriv χ (‖u z - x₀‖ ^ 2 / t ^ 2) * (-2 * ‖u z - x₀‖ ^ 2 / t ^ 3) *
        ‖fderiv ℝ u z 1‖ ^ 2 := by
  have ht2 : 0 < t ^ 2 := by positivity
  set φ : ℝ → ℝ := fun s ↦ χ (s / t ^ 2)
  have hφ : ContDiff ℝ 1 φ := hχ.comp (contDiff_id.div_const _)
  have hφa : Antitone φ := hχa.comp_monotone fun a b hab ↦ by gcongr
  have hφρ : ∀ s, t ^ 2 < s → φ s = 0 := fun s hs ↦ hχ1 _ ((one_lt_div ht2).2 hs)
  have hφ0 (s : ℝ) : 0 ≤ φ s :=
    (hφρ (max s (t ^ 2 + 1)) (by linarith [le_max_right s (t ^ 2 + 1)])) ▸ hφa (le_max_left _ _)
  have hdφ (s : ℝ) : deriv φ s = deriv χ (s / t ^ 2) / t ^ 2 := by
    have := ((hχ.differentiable one_ne_zero) (s / t ^ 2)).hasDerivAt.comp s
      ((hasDerivAt_id s).div_const (t ^ 2))
    exact this.deriv.trans (by simp [div_eq_mul_inv])
  have hK' : IsCompact {z ∈ U | ‖u z - x₀‖ ^ 2 ≤ t ^ 2} := by
    simpa [pow_le_pow_iff_left₀ (norm_nonneg _) ht.le two_ne_zero] using hK
  have hRHS : t * ∫ z in U, deriv χ (‖u z - x₀‖ ^ 2 / t ^ 2) * (-2 * ‖u z - x₀‖ ^ 2 / t ^ 3) *
        ‖fderiv ℝ u z 1‖ ^ 2 =
      2 * -∫ z in U, deriv φ (‖u z - x₀‖ ^ 2) * (‖u z - x₀‖ ^ 2 * ‖fderiv ℝ u z 1‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [hdφ]
    field_simp
  rw [hRHS]
  exact two_sub_mul_le (by positivity)
    (integral_nonneg fun z ↦ mul_nonneg (hφ0 _) (sq_nonneg _))
    (one_sub_mul_setIntegral_le hU hu hC hCR hφ hφa hφ0 hφρ ht hK')

/-- **Monotonicity of the weighted area of an approximately holomorphic map.** Suppose that
`‖∂ₛu + i ∂ₜu‖ ≤ C ‖u - x₀‖ ‖∂ₛu‖` on an open set `U ⊆ ℂ` and that the sublevel sets
`{z ∈ U | ‖u z - x₀‖ ≤ t}`, `t < r`, are compact. For a nonincreasing `C¹` cutoff `χ` vanishing on
`(1, ∞)`, the quantity `e^{4 C t} (∫_U χ(‖u - x₀‖² / t²) ‖∂ₛu‖²) / t²` is nondecreasing in
`t ∈ (0, r)`. -/
theorem monotoneOn_exp_mul_setIntegral_mul_norm_fderiv_sq_div_sq {U : Set ℂ} {u : ℂ → E} {x₀ : E}
    {C r : ℝ} {χ : ℝ → ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hC : 0 ≤ C)
    (hCR : ∀ z ∈ U, ‖fderiv ℝ u z 1 + I • fderiv ℝ u z I‖ ≤ C * ‖u z - x₀‖ * ‖fderiv ℝ u z 1‖)
    (hχ : ContDiff ℝ 1 χ) (hχa : Antitone χ) (hχ1 : ∀ s, 1 < s → χ s = 0)
    (hK : ∀ t < r, IsCompact {z ∈ U | ‖u z - x₀‖ ≤ t}) :
    MonotoneOn (fun t ↦ Real.exp (4 * C * t) *
      (∫ z in U, χ (‖u z - x₀‖ ^ 2 / t ^ 2) * ‖fderiv ℝ u z 1‖ ^ 2) / t ^ 2) (Ioo 0 r) := by
  have hdu : ContinuousOn (fderiv ℝ u) U := hu.continuousOn_fderiv_of_isOpen hU one_le_two
  have hcu : ContinuousOn u U := hu.continuousOn
  refine monotoneOn_exp_mul_setIntegral_comp_sq_div_sq_mul_div_pow hU (by fun_prop)
    ((hdu.clm_apply continuousOn_const).norm.pow 2) (fun _ _ ↦ norm_nonneg _) hχ hχ1 hK
    fun t ht ↦ ?_
  simpa [mul_assoc] using two_sub_mul_setIntegral_le hU hu hC hCR hχ hχa hχ1 ht.1 (hK t ht.2)

/-- **Monotonicity of the area of an approximately holomorphic map.** Suppose that
`‖∂ₛu + i ∂ₜu‖ ≤ C ‖u - x₀‖ ‖∂ₛu‖` on an open set `U ⊆ ℂ` and that the sublevel sets
`{z ∈ U | ‖u z - x₀‖ ≤ t}`, `t < r`, are compact. Let `A(t)` be the integral of `‖∂ₛu‖²` over the
preimage of the open ball of radius `t` around `x₀`. Then `e^{4 C t} A(t) / t²` is nondecreasing in
`t ∈ (0, r)`. -/
theorem monotoneOn_exp_mul_setIntegral_norm_fderiv_sq_div_sq {U : Set ℂ} {u : ℂ → E} {x₀ : E}
    {C r : ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hC : 0 ≤ C)
    (hCR : ∀ z ∈ U, ‖fderiv ℝ u z 1 + I • fderiv ℝ u z I‖ ≤ C * ‖u z - x₀‖ * ‖fderiv ℝ u z 1‖)
    (hK : ∀ t < r, IsCompact {z ∈ U | ‖u z - x₀‖ ≤ t}) :
    MonotoneOn (fun t ↦ Real.exp (4 * C * t) *
      (∫ z in {z ∈ U | ‖u z - x₀‖ < t}, ‖fderiv ℝ u z 1‖ ^ 2) / t ^ 2) (Ioo 0 r) := by
  have hdu : ContinuousOn (fderiv ℝ u) U := hu.continuousOn_fderiv_of_isOpen hU one_le_two
  have hcu : ContinuousOn u U := hu.continuousOn
  refine monotoneOn_exp_mul_setIntegral_sep_lt_div_pow hU (by fun_prop)
    ((hdu.clm_apply continuousOn_const).norm.pow 2) (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ sq_nonneg _) hK fun χ hχ hχa hχ1 t ht ↦ ?_
  simpa [mul_assoc] using two_sub_mul_setIntegral_le hU hu hC hCR hχ hχa hχ1 ht.1 (hK t ht.2)

/-- A real-linear map on `ℂ` intertwining the multiplications by `i` is conformal. -/
private theorem norm_apply_eq_mul_of_apply_I_eq {L : ℂ →L[ℝ] E} (hL : L I = I • L 1) (ζ : ℂ) :
    ‖L ζ‖ = ‖L 1‖ * ‖ζ‖ := by
  have h : L ζ = ζ • L 1 := by
    conv_lhs => rw [← re_add_im ζ, show ((ζ.re : ℂ) + ζ.im * I) = ζ.re • (1 : ℂ) + ζ.im • I by simp,
      map_add, map_smul, map_smul, hL]
    conv_rhs => rw [← re_add_im ζ, add_smul, mul_smul, coe_smul, coe_smul]
  rw [h, norm_smul, mul_comm]

/-- **Lower density at an immersed point.** For small `s`, the area of `u` over the preimage of the
ball of radius `s` around `u z₀` is at least `π ((1 - ε) / (1 + ε))² s²`: the disc of radius
`s / ((1 + ε) ‖∂ₛu(z₀)‖)` around `z₀` is mapped into the ball, and `‖∂ₛu‖ ≥ (1 - ε) ‖∂ₛu(z₀)‖` on
it. -/
private theorem eventually_le_setIntegral_norm_fderiv_sq {U : Set ℂ} {u : ℂ → E} {z₀ : ℂ} {r : ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hz₀ : z₀ ∈ U) (hr : 0 < r)
    (hCR₀ : fderiv ℝ u z₀ I = I • fderiv ℝ u z₀ 1) (hne : fderiv ℝ u z₀ 1 ≠ 0)
    (hK : ∀ t < r, IsCompact {z ∈ U | ‖u z - u z₀‖ ≤ t}) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), π * ((1 - ε) / (1 + ε)) ^ 2 * s ^ 2 ≤
      ∫ z in {z ∈ U | ‖u z - u z₀‖ < s}, ‖fderiv ℝ u z 1‖ ^ 2 := by
  obtain ⟨hε0, hε1⟩ := hε
  set N := ‖fderiv ℝ u z₀ 1‖
  have hN : 0 < N := norm_pos_iff.2 hne
  have hdu : ContinuousOn (fun z ↦ fderiv ℝ u z 1) U :=
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hUz : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  have h1 : ∀ᶠ z in 𝓝 z₀, ‖u z - u z₀‖ ≤ (1 + ε) * N * ‖z - z₀‖ := by
    filter_upwards [((hu.contDiffAt hUz).differentiableAt one_ne_zero).hasFDerivAt.isLittleO.def
      (mul_pos hε0 hN)] with z hz
    calc ‖u z - u z₀‖ ≤ ‖u z - u z₀ - fderiv ℝ u z₀ (z - z₀)‖ + ‖fderiv ℝ u z₀ (z - z₀)‖ := by
          simpa using norm_add_le (u z - u z₀ - fderiv ℝ u z₀ (z - z₀)) (fderiv ℝ u z₀ (z - z₀))
      _ ≤ ε * N * ‖z - z₀‖ + N * ‖z - z₀‖ := by
          rw [norm_apply_eq_mul_of_apply_I_eq hCR₀]
          gcongr
      _ = _ := by ring
  have h2 : ∀ᶠ z in 𝓝 z₀, (1 - ε) * N < ‖fderiv ℝ u z 1‖ :=
    (hdu.continuousAt hUz).norm.eventually (lt_mem_nhds (by nlinarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and h2).and hUz)
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < min r (δ * ((1 + ε) * N)) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [hs, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
  set R := s / ((1 + ε) * N)
  have hR : 0 < R := by positivity
  have hRδ : R < δ := (div_lt_iff₀ (by positivity)).2 (hs.trans_le (min_le_right _ _))
  have hsub : ball z₀ R ⊆ {z ∈ U | ‖u z - u z₀‖ < s} := fun z hz ↦ by
    obtain ⟨⟨hz1, -⟩, hzU⟩ := hball z (ball_subset_ball hRδ.le hz)
    refine ⟨hzU, hz1.trans_lt ?_⟩
    rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hz
    linarith
  have hint : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) {z ∈ U | ‖u z - u z₀‖ < s} :=
    (((hdu.norm.pow 2).mono (sep_subset _ _)).integrableOn_compact
      (hK s (hs.trans_le (min_le_left _ _)))).mono_set fun _ hz ↦ ⟨hz.1, hz.2.le⟩
  have hvol : volume.real (ball z₀ R) = π * R ^ 2 := by
    simp [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, hR.le, mul_comm]
  calc π * ((1 - ε) / (1 + ε)) ^ 2 * s ^ 2 = ∫ _ in ball z₀ R, ((1 - ε) * N) ^ 2 := by
        rw [setIntegral_const, hvol, smul_eq_mul]
        simp only [R]
        field_simp
    _ ≤ ∫ z in ball z₀ R, ‖fderiv ℝ u z 1‖ ^ 2 := by
        refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
          (hint.mono_set hsub) measurableSet_ball fun z hz ↦ ?_
        have := (hball z (ball_subset_ball hRδ.le hz)).1.2
        gcongr
    _ ≤ _ := setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (ae_of_all _ hsub)

/-- **Lower area bound for an approximately holomorphic map.** Suppose that
`‖∂ₛu + i ∂ₜu‖ ≤ C ‖u - u z₀‖ ‖∂ₛu‖` on an open set `U ⊆ ℂ` containing `z₀`, that `∂ₛu(z₀) ≠ 0`, and
that the sublevel sets `{z ∈ U | ‖u z - u z₀‖ ≤ t}`, `t < r`, are compact. Then the integral `A(t)`
of `‖∂ₛu‖²` over the preimage of the open ball of radius `t` around `u z₀` satisfies
`π t² ≤ e^{4 C t} A(t)` for `0 < t < r`. -/
theorem pi_mul_sq_le_exp_mul_setIntegral_norm_fderiv_sq {U : Set ℂ} {u : ℂ → E} {z₀ : ℂ}
    {C r t : ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hC : 0 ≤ C)
    (hCR : ∀ z ∈ U,
      ‖fderiv ℝ u z 1 + I • fderiv ℝ u z I‖ ≤ C * ‖u z - u z₀‖ * ‖fderiv ℝ u z 1‖)
    (hz₀ : z₀ ∈ U) (hne : fderiv ℝ u z₀ 1 ≠ 0)
    (hK : ∀ t < r, IsCompact {z ∈ U | ‖u z - u z₀‖ ≤ t}) (ht : t ∈ Ioo 0 r) :
    π * t ^ 2 ≤ Real.exp (4 * C * t) *
      ∫ z in {z ∈ U | ‖u z - u z₀‖ < t}, ‖fderiv ℝ u z 1‖ ^ 2 := by
  have hCR₀ : fderiv ℝ u z₀ I = I • fderiv ℝ u z₀ 1 := by
    have h : fderiv ℝ u z₀ 1 + I • fderiv ℝ u z₀ I = 0 := by simpa using hCR z₀ hz₀
    rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  rw [← le_div_iff₀ (by have := ht.1; positivity)]
  -- Compare with small radii, where the density is almost `π`, and let `ε → 0`.
  have hlim : Tendsto (fun ε : ℝ ↦ π * ((1 - ε) / (1 + ε)) ^ 2) (𝓝[>] 0) (𝓝 π) := by
    have : ContinuousAt (fun ε : ℝ ↦ π * ((1 - ε) / (1 + ε)) ^ 2) 0 := by
      fun_prop (disch := norm_num)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  obtain ⟨s, hs, hst⟩ := ((eventually_le_setIntegral_norm_fderiv_sq hU (hu.of_le one_le_two) hz₀
    (ht.1.trans ht.2) hCR₀ hne hK hε).and (Ioo_mem_nhdsGT ht.1)).exists
  have hs0 : 0 < s := hst.1
  refine le_trans ?_ (monotoneOn_exp_mul_setIntegral_norm_fderiv_sq_div_sq hU hu hC hCR hK
    ⟨hst.1, hst.2.trans ht.2⟩ ht hst.2.le)
  rw [le_div_iff₀ (by positivity)]
  exact hs.trans (le_mul_of_one_le_left (integral_nonneg fun _ ↦ sq_nonneg _)
    (Real.one_le_exp (by positivity)))

end TauCeti
