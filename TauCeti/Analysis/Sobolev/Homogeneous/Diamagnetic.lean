/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.H1
import TauCeti.Analysis.Sobolev.WeakDeriv.PointwiseNorm
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The diamagnetic inequality on `\dot H^1(E)`

For `f = u + i v` in the complex homogeneous space `\dot H^1(E)`, `dim E ≥ 3`, the modulus `|f|`
lies in the real space `D^{1,2}_0(E)`, and its gradient is pointwise bounded by the complex
gradient of `f`:

`|∇|f|| ≤ |∇f|` almost everywhere, so `‖∇|f|‖₂ ≤ ‖∇f‖₂`

(`TauCeti.HomogeneousH1.exists_sobolevEmbeddingTopL_ae_eq_norm`). This is the form of the
diamagnetic inequality, with no magnetic potential, that carries real results on `D^{1,2}_0(E)` to
complex functions: `|f|` has the same `L^{2*}` norm as `f` and no larger gradient, so a real
Sobolev inequality `‖w‖_{2*} ≤ C ‖∇w‖₂` holds for complex `f` with the same constant.

## Proof

Write `f = u + i v` with `u, v ∈ D^{1,2}_0(E)`, and let `a = ∇u`, `b = ∇v`. The complex function
`u + i v` has weak derivative `⟪a, ·⟫ + i ⟪b, ·⟫`, so by the weak derivative of the pointwise norm
(`TauCeti.HasWeakFDerivOn.norm`) its modulus has weak gradient

`∇|f| = |f|⁻¹ (u a + v b)`,

which vanishes where `f` does. The Cauchy–Schwarz inequality in `ℝ²` gives
`|u a + v b| ≤ |f| (|a|² + |b|²)^{1/2} = |f| |∇f|`. Since `|f| ∈ L^{2*}(E)` and its weak gradient
is in `L²(E; E)`, it lies in the range of the real Sobolev embedding
(`TauCeti.D1p0.exists_sobolevEmbeddingL_ae_eq_of_hasWeakFDerivOn`).

## Main declarations

* `TauCeti.HomogeneousH1.exists_sobolevEmbeddingTopL_ae_eq_norm`: the diamagnetic inequality.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, AMS (2001),
  Theorem 6.17 and Theorem 7.21.
* C. E. Kenig and F. Merle, *Global well-posedness, scattering and blow-up for the
  energy-critical, focusing, non-linear Schrödinger equation in the radial case*, Invent. Math.
  166 (2006), 645–675, for the sharp Sobolev inequality on complex `\dot H^1(ℝ^d)`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module TopologicalSpace WithLp
open scoped ENNReal InnerProductSpace

/-- The pointwise Cauchy–Schwarz bound behind the diamagnetic inequality: for `s, t ∈ ℝ` and
`a, b ∈ X`, with `z = s + i t`, `‖|z|⁻¹ (s • a + t • b)‖² ≤ ‖a‖² + ‖b‖²`. -/
private theorem norm_inv_smul_smul_add_smul_sq_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (s t : ℝ) (a b : X) :
    ‖‖(s : ℂ) + Complex.I * t‖⁻¹ • (s • a + t • b)‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hsq : ‖(s : ℂ) + Complex.I * t‖ ^ 2 = s ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im]
    ring
  rcases (norm_nonneg ((s : ℂ) + Complex.I * t)).eq_or_lt with h | h
  · rw [← h, inv_zero, zero_smul, norm_zero, sq, mul_zero]
    positivity
  have hle : ‖s • a + t • b‖ ≤ |s| * ‖a‖ + |t| * ‖b‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
  have hcs : (|s| * ‖a‖ + |t| * ‖b‖) ^ 2 ≤
      ‖(s : ℂ) + Complex.I * t‖ ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [hsq, ← sq_abs s, ← sq_abs t]
    nlinarith [sq_nonneg (|s| * ‖b‖ - |t| * ‖a‖)]
  rw [norm_smul, norm_inv, norm_norm, mul_pow, inv_pow, inv_mul_le_iff₀ (pow_pos h 2)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans hcs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The weak gradient of the modulus of `u + i v`, for real `u` and `v` with weak gradients `a`
and `b`: `∇|u + i v| = |u + i v|⁻¹ (u a + v b)`. -/
private theorem hasWeakFDerivOn_norm_ofReal_add_I_mul {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {u v : E → ℝ} {a b : E → E} (hu : HasWeakFDerivOn μ Ω u fun x ↦ innerSL ℝ (a x))
    (hv : HasWeakFDerivOn μ Ω v fun x ↦ innerSL ℝ (b x)) :
    HasWeakFDerivOn μ Ω (fun x ↦ ‖(u x : ℂ) + Complex.I * v x‖) fun x ↦
      innerSL ℝ (‖(u x : ℂ) + Complex.I * v x‖⁻¹ • (u x • a x + v x • b x)) := by
  -- The complex function `u + i v` has weak derivative `⟪a, ·⟫ + i ⟪b, ·⟫`.
  have hφ : HasWeakFDerivOn μ Ω (fun x ↦ (u x : ℂ) + Complex.I * v x) fun x ↦
      Complex.ofRealCLM.comp (innerSL ℝ (a x)) +
        (Complex.I • Complex.ofRealCLM).comp (innerSL ℝ (b x)) := by
    convert (hu.clm_comp Complex.ofRealCLM).add (hv.clm_comp (Complex.I • Complex.ofRealCLM))
      using 1
    funext x
    simp
  convert hφ.norm using 1
  funext x
  ext w
  simp [Complex.inner]
  ring

namespace HomogeneousH1

/-- Integrating a pointwise bound `|∇w| ≤ |∇f|` bounds the norm of `w ∈ D^{1,2}_0(E)` by that of
`f ∈ \dot H^1(E)`. -/
private theorem norm_le_of_ae_norm_le {w : D1p0 (volume : Measure E) ⊤ 2} {f : HomogeneousH1 E}
    (h : ∀ᵐ x, ‖(w : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x‖ ≤ ‖gradient f x‖) :
    ‖w‖ ≤ ‖f‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, D1p0.inner_def, norm_sq_eq_integral]
  simp only [Opens.coe_top, Measure.restrict_univ, real_inner_self_eq_norm_sq]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ by positivity) ?_
    (h.mono fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) hx 2)
  exact (integrable_inner_gradient f f).re.congr
    (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _)

variable {q : ℝ≥0∞}

/-- **The diamagnetic inequality on `\dot H^1(E)`.** For `f ∈ \dot H^1(E)`, the modulus `|f|` of
the function `f` represents an element `w` of the real space `D^{1,2}_0(E)`, whose gradient is
pointwise bounded by the complex gradient of `f`: `|∇|f|| ≤ |∇f|` almost everywhere. In
particular `‖∇|f|‖₂ ≤ ‖∇f‖₂`. -/
theorem exists_sobolevEmbeddingTopL_ae_eq_norm (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (f : HomogeneousH1 E) :
    ∃ w : D1p0 (volume : Measure E) ⊤ 2,
      (D1p0.sobolevEmbeddingTopL hexp w : E → ℝ) =ᵐ[volume]
          (fun x ↦ ‖sobolevEmbeddingL hexp f x‖) ∧
        (∀ᵐ x, ‖(w : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x‖ ≤ ‖gradient f x‖) ∧
        ‖w‖ ≤ ‖f‖ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hrestr := Measure.restrict_coe_opens_top (volume : Measure E)
  set u := D1p0.sobolevEmbeddingL (mu := (volume : Measure E)) hexp f.ofLp.re
  set v := D1p0.sobolevEmbeddingL (mu := (volume : Measure E)) hexp f.ofLp.im
  set a : E → E := fun x ↦ (f.ofLp.re : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x
  set b : E → E := fun x ↦ (f.ofLp.im : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x
  set φ : E → ℂ := fun x ↦ (u x : ℂ) + Complex.I * v x
  -- The modulus `|φ|` of `φ = u + i v` has weak gradient `G = |φ|⁻¹ (u a + v b)`.
  set G : E → E := fun x ↦ ‖φ x‖⁻¹ • (u x • a x + v x • b x)
  have hG : HasWeakFDerivOn volume ⊤ (fun x ↦ ‖φ x‖) fun x ↦ innerSL ℝ (G x) :=
    hasWeakFDerivOn_norm_ofReal_add_I_mul (D1p0.hasWeakFDerivOn_sobolevEmbeddingL hq hexp _)
      (D1p0.hasWeakFDerivOn_sobolevEmbeddingL hq hexp _)
  have hGsq (x : E) : ‖G x‖ ^ 2 ≤ ‖a x‖ ^ 2 + ‖b x‖ ^ 2 :=
    norm_inv_smul_smul_add_smul_sq_le (u x) (v x) (a x) (b x)
  have hGle (x : E) : ‖G x‖ ≤ ‖gradient f x‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [complexification_norm_sq_eq, ofLp_gradient_re, ofLp_gradient_im]
    exact hGsq x
  -- The modulus is in `L^q`, and its gradient in `L²`.
  have hφae : sobolevEmbeddingL hexp f =ᵐ[volume] φ := coeFn_sobolevEmbeddingL hexp f
  have hnorm : MemLp (fun x ↦ ‖φ x‖) q volume :=
    (Lp.memLp (sobolevEmbeddingL hexp f)).norm.ae_eq (hφae.mono fun x hx ↦ by simp [hx])
  have ham : AEStronglyMeasurable a volume := (Lp.aestronglyMeasurable _).mono_measure hrestr.ge
  have hbm : AEStronglyMeasurable b volume := (Lp.aestronglyMeasurable _).mono_measure hrestr.ge
  have hGm : AEStronglyMeasurable G volume :=
    ((measurable_inv.comp_aemeasurable (by fun_prop)).aestronglyMeasurable).smul
      ((((Lp.aestronglyMeasurable u).mono_measure hrestr.ge).smul ham).add
        (((Lp.aestronglyMeasurable v).mono_measure hrestr.ge).smul hbm))
  have hGL : MemLp G 2 volume := by
    have hab : MemLp (fun x ↦ ‖a x‖ + ‖b x‖) 2 volume :=
      ((Lp.memLp _).mono_measure hrestr.ge).norm.add ((Lp.memLp _).mono_measure hrestr.ge).norm
    refine hab.of_le hGm (.of_forall fun x ↦ ?_)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [hGsq x, norm_nonneg (a x), norm_nonneg (b x)]
  obtain ⟨w, hw, hwG⟩ :=
    D1p0.exists_sobolevEmbeddingL_ae_eq_of_hasWeakFDerivOn hq hexp hnorm hGL hG
  have hwle : ∀ᵐ x, ‖(w : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x‖ ≤
      ‖gradient f x‖ := hwG.mono fun x hx ↦ hx ▸ hGle x
  refine ⟨w, ?_, hwle, norm_le_of_ae_norm_le hwle⟩
  rw [D1p0.coeFn_sobolevEmbeddingTopL]
  filter_upwards [hw, hφae] with x h₁ h₂
  rw [h₁, h₂]

end HomogeneousH1

end TauCeti
