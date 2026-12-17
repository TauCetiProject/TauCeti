/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.StripBounds
public import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.AffineKernel
public import TauCeti.RepresentationTheory.AxB.Basic
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# The positive affine group in Mellin coordinates

Suppose the Mellin transform of `f` converges absolutely on `Re z = c`, `c < Re w` and
`Re(-λb) > 0`. Then `TauCeti.AxB.mellin_affineAction_eq_integral` expresses the Mellin
transform of `R_λ(a,b) f` at `w` as an integral against `TauCeti.affineGammaKernel`.
The kernel includes the factor `1/(2πi)`, so parametrizing the contour by `z = c + is`
leaves a factor `i` in front of the integral. For absolute convergence of the contour integral,
apply `Complex.VerticalIntegrable.smul_mellin` to `TauCeti.verticalIntegrable_affineGammaKernel`.

The power integral `TauCeti.integral_affineGammaKernel_mul_cpow` supplies Cahen–Mellin
inversion of the exponential multiplier. Dilation invariance of `dx/x` then recovers the
input Mellin transform after interchanging the integrals.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, §§3.4.1–3.4.3, pp. 128–132.
* The action and kernel identity follow the conventions of B. Braams, lean-SFVK,
  <https://github.com/bjbraams/lean-SFVK>, `SFVK/AffineHeisenberg/Affine.lean`.
-/

public section

noncomputable section

open Complex MeasureTheory

namespace TauCeti.AxB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {lam w : ℂ} {g : AxB} {c : ℝ} {f : ℝ → E}

/-- Joint absolute convergence for the interchange of the contour and half-line integrals. -/
private theorem integrable_kernel_prod
    (hK : VerticalIntegrable (affineGammaKernel lam g.a g.b w) c)
    (hf : MellinConvergent f c) :
    Integrable (Function.uncurry fun (s x : ℝ) ↦
      affineGammaKernel lam g.a g.b w (c + s * I) •
        (((g.a * x : ℝ) : ℂ) ^ ((c : ℂ) + s * I) • f (g.a * x))) (volume.prod multHaar) := by
  rw [VerticalIntegrable] at hK
  have hd := measurePreserving_mul_left_multHaar g.a_pos
  have hF := (hd.integrable_comp_emb (measurableEmbedding_mulLeft₀ g.a_ne_zero)).2
    (integrable_multHaar_cpow_smul_iff.mpr hf)
  have hfm := (aestronglyMeasurable_volume_Ioi_iff_multHaar.mp
    hf.locallyIntegrableOn.aestronglyMeasurable).comp_measurePreserving hd
  have hp : Measurable fun p : ℝ × ℝ ↦
      ((g.a * p.2 : ℝ) : ℂ) ^ ((c : ℂ) + p.1 * I) := by fun_prop
  refine (hK.smul_prod hF).mono (hK.aestronglyMeasurable.comp_fst.smul
    (hp.aestronglyMeasurable.smul hfm.comp_snd)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_pos_multHaar] with p hx
  -- The modulus of the power is independent of the height.
  have hre : ((c : ℂ) + p.1 * I).re = c := by simp
  dsimp only [Function.uncurry, Function.comp_apply]
  simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos (mul_pos g.a_pos hx), hre, ofReal_re, le_refl]

/-- In the other order of integration, dilation invariance of `dx/x` gives the Mellin
transform of the input function. -/
private theorem integral_kernel_multHaar (lam w z : ℂ) (g : AxB) (f : ℝ → E) :
    (∫ x, affineGammaKernel lam g.a g.b w z •
      (((g.a * x : ℝ) : ℂ) ^ z • f (g.a * x)) ∂multHaar) =
      affineGammaKernel lam g.a g.b w z • mellin f z := by
  have hd := measurePreserving_mul_left_multHaar g.a_pos
  rw [integral_smul, hd.integral_comp (measurableEmbedding_mulLeft₀ g.a_ne_zero)
    (fun y ↦ (y : ℂ) ^ z • f y), integral_multHaar_cpow_smul]

/-- The Mellin transform of `R_λ(g) f` converges at `w` and equals the Gamma-kernel integral
on `Re z = c` if the input transform converges absolutely there, `c < Re w` and `Re(-λb) > 0`
(Vilenkin–Klimyk, Vol. 1, §3.4.2 (10)). Project `.2` for the equality. In an incomplete
space the convergence assertion still holds and both Bochner integrals are zero by definition.

For `hf : LocallyIntegrableOn f (Ioi 0)` and `hfs : IsCompact (tsupport f ∩ Ioi 0)`, use
`hf.mellinConvergent_of_isCompact_tsupport_inter_Ioi hfs c` for input convergence. -/
theorem mellin_affineAction_eq_integral (hlam : 0 < (-lam * g.b).re)
    (hc : c < w.re) (hf : MellinConvergent f c) :
    HasMellin (affineAction lam g f) w
      (I • ∫ s : ℝ, affineGammaKernel lam g.a g.b w (c + s * I) • mellin f (c + s * I)) := by
  have hK := verticalIntegrable_affineGammaKernel g.a_pos hlam (w := w) (c := c)
    fun n ↦ ((neg_nonpos.mpr n.cast_nonneg).trans_lt (sub_pos.mpr hc)).ne'
  have hi := integrable_kernel_prod hK hf
  refine ⟨integrable_multHaar_cpow_smul_iff.mp ?_, ?_⟩
  · -- Scalar inversion bounds the norm even when the target space is incomplete.
    have hfm := ((MellinConvergent.comp_mul_left g.a_pos).mpr hf).locallyIntegrableOn
    have hm := aestronglyMeasurable_volume_Ioi_iff_multHaar.mp hfm.aestronglyMeasurable
    have hw : Measurable fun x : ℝ ↦ (x : ℂ) ^ w * exp (lam * g.b * x) := by fun_prop
    simp only [affineAction_apply, smul_smul]
    refine hi.integral_norm_prod_right.mono' (hw.aestronglyMeasurable.smul hm) ?_
    filter_upwards [ae_pos_multHaar] with x hx
    simp only [Function.uncurry_apply_pair, smul_smul, norm_smul, integral_mul_const,
      ← integral_affineGammaKernel_mul_cpow g.a_pos hlam hc hx, norm_mul I, norm_I, one_mul]
    exact mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (norm_nonneg _)
  by_cases hE : CompleteSpace E
  case neg => simp only [mellin, integral_of_not_completeSpace hE, smul_zero]
  have he : (fun x : ℝ ↦ (x : ℂ) ^ w • affineAction lam g f x) =ᵐ[multHaar]
      fun x ↦ I • ∫ s : ℝ, affineGammaKernel lam g.a g.b w (c + s * I) •
        (((g.a * x : ℝ) : ℂ) ^ ((c : ℂ) + s * I) • f (g.a * x)) := by
    filter_upwards [ae_pos_multHaar] with x hx
    simp only [affineAction_apply, smul_smul, integral_smul_const,
      integral_affineGammaKernel_mul_cpow g.a_pos hlam hc hx]
  rw [← integral_multHaar_cpow_smul, integral_congr_ae he, integral_smul,
    ← integral_integral_swap hi]
  simp only [integral_kernel_multHaar]

end TauCeti.AxB
