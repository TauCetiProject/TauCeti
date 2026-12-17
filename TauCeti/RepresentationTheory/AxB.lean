/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.AffineKernel
public import TauCeti.GroupTheory.SpecificGroups.Affine.AxB
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# The positive affine group in Mellin coordinates

The operators `R_λ(a,b) f(x) = exp(λ b x) f(a x)` form a representation on functions on
the line. For `Re(-λb) > 0` and `c < Re w`, the Mellin transform on the positive half-line
turns these operators into integral operators with kernel `TauCeti.affineGammaKernel`.
The kernel includes the factor `1/(2πi)`, so parametrizing the contour by `z = c + is`
leaves a factor `i` in front of the integral.

We use Cahen–Mellin inversion (`Asymptotics.integral_Gamma_mul_cpow_neg`) on the exponential
multiplier. Thus `TauCeti.AxB.hasMellin_affineAction` only requires absolute convergence
of the input Mellin transform on the chosen line. In particular, the kernel acts on locally
integrable functions with compact support in the open half-line
(`TauCeti.AxB.mellin_affineAction_eq_integral`).

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, §§3.4.1–3.4.3, pp. 128–132.
* The action and kernel identity follow the conventions of B. Braams, lean-SFVK,
  <https://github.com/bjbraams/lean-SFVK>, `SFVK/AffineHeisenberg/Affine.lean`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti.AxB

variable {E : Type*}

/-- The operators `(R_λ(a, b) f)(x) = e^{λ b x} f(a x)` of the `ax + b` group on functions on the
line. -/
def affineAction [SMul ℂ E] (lam : ℂ) (g : AxB) (f : ℝ → E) (x : ℝ) : E :=
  cexp (lam * g.b * x) • f (g.a * x)

/-- The value of `R_λ(g) f` at a point. -/
@[simp]
theorem affineAction_apply [SMul ℂ E] (lam : ℂ) (g : AxB) (f : ℝ → E) (x : ℝ) :
    affineAction lam g f x = cexp (lam * g.b * x) • f (g.a * x) :=
  (rfl)

/-- **Representation law**: `R_λ(gh) = R_λ(g) R_λ(h)` on all functions. -/
theorem affineAction_mul [MulAction ℂ E] (lam : ℂ) (g h : AxB) (f : ℝ → E) :
    affineAction lam (g * h) f = affineAction lam g (affineAction lam h f) := by
  funext x
  have hx : g.a * h.a * x = h.a * (g.a * x) := by ring
  simp only [affineAction_apply, mul_a, mul_b, smul_smul, ← Complex.exp_add, hx]
  push_cast
  ring_nf

/-- The identity acts trivially: `R_λ(1) f = f`. -/
@[simp]
theorem affineAction_one [MulAction ℂ E] (lam : ℂ) (f : ℝ → E) : affineAction lam 1 f = f := by
  funext x
  simp

variable {lam w : ℂ} {g : AxB} {c : ℝ}

/-- Separate the exponential inversion kernel at `w - z` from the power `x ^ w`.
The dilation in the input power cancels the dilation in the Gamma kernel. -/
private theorem affineGammaKernel_mul_cpow (lam w z : ℂ) (g : AxB) {x : ℝ} (hx : 0 < x) :
    affineGammaKernel lam g.a g.b w z * ((g.a * x : ℝ) : ℂ) ^ z =
      (x : ℂ) ^ w / (2 * π * I) *
        (Gamma (w - z) * ((x : ℂ) * (-lam * g.b)) ^ (-(w - z))) := by
  have ha := ofReal_ne_zero.mpr g.a_ne_zero
  have hx' := ofReal_ne_zero.mpr hx.ne'
  have hxw : (x : ℂ) ^ w ≠ 0 := cpow_ne_zero_iff.mpr (.inl hx')
  rw [affineGammaKernel_def, ofReal_mul, ofReal_mul_cpow g.a_pos.le,
    div_ofReal_cpow g.a_pos.le, ofReal_mul_cpow hx.le, neg_sub,
    cpow_sub _ _ ha, cpow_sub _ _ hx', cpow_neg]
  field_simp

/-- The Gamma kernel applied to the powers `(ax)^z` recovers the multiplier times `x^w`,
with absolute convergence on every line to the left of `w`. -/
theorem integral_affineGammaKernel_mul_cpow (hlam : 0 < (-lam * g.b).re) (hc : c < w.re)
    {x : ℝ} (hx : 0 < x) :
    Integrable (fun s : ℝ ↦ affineGammaKernel lam g.a g.b w (c + s * I) *
      ((g.a * x : ℝ) : ℂ) ^ ((c : ℂ) + s * I)) ∧
    I * (∫ s : ℝ, affineGammaKernel lam g.a g.b w (c + s * I) *
      ((g.a * x : ℝ) : ℂ) ^ ((c : ℂ) + s * I)) = (x : ℂ) ^ w * exp (lam * g.b * x) := by
  have hrate : 0 < ((x : ℂ) * (-lam * g.b)).re := by
    rw [re_ofReal_mul]
    exact mul_pos hx hlam
  obtain ⟨hi, he⟩ := Asymptotics.integral_Gamma_mul_cpow_neg (sub_pos.mpr hc) hrate
  have hline (s : ℝ) : w - ((c : ℂ) + s * I) =
      ((w.re - c : ℝ) : ℂ) + ((w.im - s : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  simp only [affineGammaKernel_mul_cpow lam w _ g hx, hline]
  refine ⟨(hi.comp_sub_left w.im).const_mul _, ?_⟩
  rw [← integral_sub_left_eq_self _ volume w.im] at he
  rw [integral_const_mul, he]
  have harg : -((x : ℂ) * (-lam * g.b)) = lam * g.b * x := by ring
  rw [harg]
  field_simp

/-- Absolute convergence of the affine Gamma kernel on the contour `Re z = c`. -/
theorem verticalIntegrable_affineGammaKernel (hlam : 0 < (-lam * g.b).re) (hc : c < w.re) :
    VerticalIntegrable (affineGammaKernel lam g.a g.b w) c := by
  simpa only [VerticalIntegrable, mul_inv_cancel₀ g.a_ne_zero, ofReal_one, one_cpow, mul_one] using
    (integral_affineGammaKernel_mul_cpow hlam hc (inv_pos.mpr g.a_pos)).1

variable {f : ℝ → ℂ}

/-- Joint absolute convergence for the interchange of the contour and half-line integrals. -/
private theorem integrable_kernel_prod (hlam : 0 < (-lam * g.b).re) (hc : c < w.re)
    (hf : MellinConvergent f c) :
    Integrable (Function.uncurry fun (s x : ℝ) ↦
      affineGammaKernel lam g.a g.b w (c + s * I) *
        (((g.a * x : ℝ) : ℂ) ^ ((c : ℂ) + s * I) • f (g.a * x))) (volume.prod multHaar) := by
  have hK := verticalIntegrable_affineGammaKernel hlam hc
  rw [VerticalIntegrable] at hK
  have hd : MeasurePreserving (g.a * ·) multHaar multHaar :=
    ⟨measurable_const_mul _, map_multHaar_mul_left g.a_pos⟩
  have hF := (hd.integrable_comp_emb (measurableEmbedding_mulLeft₀ g.a_ne_zero)).2
    (integrable_multHaar_cpow_smul_iff.mpr hf)
  have hfm := (aestronglyMeasurable_volume_Ioi_iff_multHaar.mp
    hf.locallyIntegrableOn.aestronglyMeasurable).comp_measurePreserving hd
  have hp : Measurable fun p : ℝ × ℝ ↦
      ((g.a * p.2 : ℝ) : ℂ) ^ ((c : ℂ) + p.1 * I) := by fun_prop
  refine (hK.mul_prod hF).mono (hK.aestronglyMeasurable.comp_fst.mul
    (hp.aestronglyMeasurable.smul hfm.comp_snd)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_pos_multHaar] with p hx
  -- On the contour the modulus of the power is independent of the height.
  have hax := mul_pos g.a_pos hx
  simp only [Function.uncurry, Function.comp_apply, norm_mul, norm_smul,
    norm_cpow_eq_rpow_re_of_pos hax, add_re, mul_I_re, ofReal_im, neg_zero, add_zero, le_refl]

/-- In the other order of integration, dilation invariance of `dx/x` gives the Mellin
transform of the input function. -/
private theorem integral_kernel_multHaar (lam w z : ℂ) (g : AxB) (f : ℝ → ℂ) :
    (∫ x, affineGammaKernel lam g.a g.b w z *
      (((g.a * x : ℝ) : ℂ) ^ z • f (g.a * x)) ∂multHaar) =
      affineGammaKernel lam g.a g.b w z * mellin f z := by
  have hd : MeasurePreserving (g.a * ·) multHaar multHaar :=
    ⟨measurable_const_mul _, map_multHaar_mul_left g.a_pos⟩
  rw [integral_const_mul, hd.integral_comp (measurableEmbedding_mulLeft₀ g.a_ne_zero)
    (fun y ↦ (y : ℂ) ^ z • f y), integral_multHaar_cpow_smul]

/-- Absolute convergence of the kernel integral acting on the input Mellin transform. -/
theorem verticalIntegrable_affineGammaKernel_mul_mellin (hlam : 0 < (-lam * g.b).re)
    (hc : c < w.re) (hf : MellinConvergent f c) :
    VerticalIntegrable (fun z ↦ affineGammaKernel lam g.a g.b w z * mellin f z) c := by
  simpa only [VerticalIntegrable, Function.uncurry_apply_pair, integral_kernel_multHaar] using
    (integrable_kernel_prod hlam hc hf).integral_prod_left

/-- The Mellin transform of `R_λ(g) f` converges at `w` and is given by the affine Gamma
kernel on `Re z = c` whenever the input transform converges absolutely there, `c < Re w`
and `Re(-λb) > 0`. -/
theorem hasMellin_affineAction (hlam : 0 < (-lam * g.b).re) (hc : c < w.re)
    (hf : MellinConvergent f c) :
    HasMellin (affineAction lam g f) w
      (I * ∫ s : ℝ, affineGammaKernel lam g.a g.b w (c + s * I) * mellin f (c + s * I)) := by
  have hi := integrable_kernel_prod hlam hc hf
  have he : (fun x : ℝ ↦ (x : ℂ) ^ w • affineAction lam g f x) =ᵐ[multHaar]
      fun x ↦ I * ∫ s : ℝ, affineGammaKernel lam g.a g.b w (c + s * I) *
        (((g.a * x : ℝ) : ℂ) ^ ((c : ℂ) + s * I) • f (g.a * x)) := by
    filter_upwards [ae_pos_multHaar] with x hx
    simp only [affineAction_apply, smul_eq_mul, ← mul_assoc, integral_mul_const,
      (integral_affineGammaKernel_mul_cpow hlam hc hx).2]
  refine ⟨integrable_multHaar_cpow_smul_iff.mp
    ((hi.integral_prod_right.const_mul I).congr he.symm), ?_⟩
  rw [← integral_multHaar_cpow_smul, integral_congr_ae he, integral_const_mul,
    ← integral_integral_swap hi]
  simp only [integral_kernel_multHaar]

/-- The Gamma-kernel formula for locally integrable functions with compact positive closed
support (Vilenkin–Klimyk, Vol. 1, §3.4.2 (10)). -/
theorem mellin_affineAction_eq_integral (hlam : 0 < (-lam * g.b).re) (hc : c < w.re)
    (hf : LocallyIntegrableOn f (Ioi 0)) (hfs : IsCompact (tsupport f ∩ Ioi 0)) :
    mellin (affineAction lam g f) w =
      I * ∫ s : ℝ, affineGammaKernel lam g.a g.b w (c + s * I) * mellin f (c + s * I) :=
  (hasMellin_affineAction hlam hc (hf.mellinConvergent_of_isCompact_tsupport_inter_Ioi hfs c)).2

end TauCeti.AxB
