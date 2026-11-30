/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.JetOperator
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Analysis.Complex.Wirtinger.Regularity
import TauCeti.Analysis.Complex.Wirtinger.Weak
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import TauCeti.MeasureTheory.Measure.Haar.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# `W^{1,p}` estimates on the cylinder from `W^{1,2}` estimates

Let `F` be a finite-dimensional complex inner product space and let
`D ξ = M (ξ, ∂s ξ, ∂t ξ) = ∂s ξ + i ∂t ξ + B ξ` be a first-order operator on sections of the trivial
bundle with fibre `F` over the cylinder `ℝ × S¹`, with continuous coefficient field `M` and
zeroth-order term bounded on the strip, `‖B‖ ≤ K`. This is the form of the stationary
linearized Floer operator `∂s + i (∂t - S_t)` in a unitary frame, the model of every Floer operator
on a cylindrical end. This file proves that if `D` bounds the `W^{1,2}` norm of every test section,

`‖jet ξ‖_{L²} ≤ C₀ ‖D ξ‖_{L²}`,

then for every `2 < p < ∞` it bounds the `W^{1,p}` norm, `‖jet ξ‖_{Lᵖ} ≤ C ‖D ξ‖_{Lᵖ}`
(`TauCeti.CylinderSobolev.exists_eLpNorm_jet_le_mul_eLpNorm_of_two_lt`). Hence the realization of
`D` on `W^{1,p}(ℝ × S¹, F)` is bounded below
(`TauCeti.CylinderSobolev.exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_two_lt`),
injective and with closed range
(`TauCeti.CylinderSobolev.injective_jetOperator_comp_subtypeL_of_two_lt`,
`TauCeti.CylinderSobolev.isClosed_range_jetOperator_comp_subtypeL_of_two_lt`). The nonlinear Floer
section and the gluing of Floer solutions are formed on `W^{1,p}` with `p > 2`, where elements are
continuous sections, whereas invertibility of the stationary operators at nondegenerate orbits is
proved on `W^{1,2}` by Hilbert space methods.

## The argument

The domain is cut into the windows `(c - r, c + r) × [0, 1]` of the strip, for all centres
`c ∈ ℝ`; integrating over `c` turns an integral over the windows of radius `r` into `2 r` times the
integral over the strip (Tonelli), so it suffices to prove the estimate window by window with
constants independent of `c`.

* **Local estimate.** The interior Calderón–Zygmund estimate for `\bar∂`
  (`TauCeti.exists_eLpNorm_le_of_hasWeakConjWirtingerDerivOn`), on a fixed rectangle of `ℂ` and
  applied to the translates of `ξ`, bounds the `Lᵖ` norm of the jet on the window of radius `1` by
  the `Lᵖ` norms of `D ξ` and of `ξ` on the window of radius `2`.
* **Interpolation.** Morrey's estimate bounds `sup ‖ξ‖` on the window of radius `2` by the `Lᵖ`
  norm of the jet on the window of radius `3`, so `∫ ‖ξ‖ᵖ ≤ (sup ‖ξ‖)^(p - 2) ∫ ‖ξ‖²` is at most
  `ε` times that norm plus a power of the `L²` norm of `ξ` on the window, for every `ε > 0`.
* **Weighted `L²` estimate.** Multiplying `ξ` by the weight `w(s - c) = (1 + (δ (s - c))²)⁻¹`,
  whose derivative is at most `δ w`, changes `D ξ` by a term that is absorbed when
  `δ C₀ ≤ 1 / 2`; so the `L²` norm of `ξ` on the window about `c` is controlled by the `L²` norm of
  `w(s - c) D ξ` on the whole strip. Hölder's inequality for the finite measure `w² ds dt` turns
  its power `p / 2` into `∫ w(s - c)² ‖D ξ‖ᵖ`, and `∫ w(s - c)² dc = ∫ w²` is finite.

Integrating the three window estimates over `c` and choosing `ε` small absorbs the jet term on the
right into the left, which is finite for a test section.

## Main results

* `TauCeti.CylinderSobolev.exists_eLpNorm_jet_le_mul_eLpNorm_of_two_lt`: the `W^{1,p}` estimate
  for test sections.
* `TauCeti.CylinderSobolev.exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_two_lt`,
  `TauCeti.CylinderSobolev.injective_jetOperator_comp_subtypeL_of_two_lt`,
  `TauCeti.CylinderSobolev.isClosed_range_jetOperator_comp_subtypeL_of_two_lt`: the realization on
  `W^{1,p}(ℝ × S¹, F)` is bounded below, injective and has closed range.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix B (the Calderón–Zygmund inequality, interior
  elliptic estimates and the Sobolev embedding).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm theory of operators `∂s + J ∂t + S` on the
  cylinder in `W^{1,p}`.
-/

public section

open Complex Function Metric MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

open StripSobolev (jet stripMeasure jet_apply jet_smul_fst jetLp coeFn_jetLp norm_jetLp
  eLpNorm_le_eLpNorm_jet
  eLpNorm_fderiv_le_two_mul_eLpNorm_jet continuous_jet)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Reading `ℂ` as `ℝ × ℝ` after a horizontal translation by `c`: the integral over
`((· + c) ⁻¹' s) ×ℂ t` of `g (w.re + c, w.im)` is the integral of `g` over `s × t`. -/
private theorem setLIntegral_reProdIm_comp_add (g : ℝ × ℝ → ℝ≥0∞) (c : ℝ) (s t : Set ℝ) :
    ∫⁻ w in ((· + c) ⁻¹' s) ×ℂ t, g (w.re + c, w.im) = ∫⁻ z in s ×ˢ t, g z := by
  set φ : ℂ → ℝ × ℝ := fun w ↦ (w.re + c, w.im)
  have hφ : φ = (· + ((c, 0) : ℝ × ℝ)) ∘ measurableEquivRealProd := by
    ext w <;> simp [φ, measurableEquivRealProd_apply]
  have hmp : MeasurePreserving φ volume volume := by
    rw [hφ]
    exact (measurePreserving_add_right volume ((c, 0) : ℝ × ℝ)).comp
      volume_preserving_equiv_real_prod
  have hemb : MeasurableEmbedding φ := by
    rw [hφ]
    exact (measurableEmbedding_addRight _).comp measurableEquivRealProd.measurableEmbedding
  have hpre : φ ⁻¹' (s ×ˢ t) = ((· + c) ⁻¹' s) ×ℂ t := by
    ext w
    simp [φ, mem_reProdIm]
  rw [← hpre]
  exact hmp.setLIntegral_comp_preimage_emb hemb g (s ×ˢ t)

/-- A function of period one in `t` has at most three times its integral over `s × [0, 1]` on
`s × (-1, 2)`. -/
private theorem setLIntegral_prod_Ioo_neg_one_two_le {g : ℝ × ℝ → ℝ≥0∞}
    (hg : ∀ s t, g (s, t + 1) = g (s, t)) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ z in s ×ˢ Ioo (-1) 2, g z ≤ 3 * ∫⁻ z in s ×ˢ Icc 0 1, g z := by
  have hper : Periodic g ((0 : ℝ), (1 : ℝ)) := fun z ↦ by
    obtain ⟨a, b⟩ := z
    simpa using hg a b
  have h := hper.setLIntegral_prod_Ico_intCast_add_natCast hs (-1) 3
  push_cast at h
  calc ∫⁻ z in s ×ˢ Ioo (-1) 2, g z ≤ ∫⁻ z in s ×ˢ Ico (-1 : ℝ) (-1 + 3), g z :=
        lintegral_mono_set (prod_mono le_rfl fun x hx ↦ ⟨hx.1.le, by linarith [hx.2]⟩)
    _ = 3 * ∫⁻ z in s ×ˢ Ico 0 1, g z := h
    _ ≤ 3 * ∫⁻ z in s ×ˢ Icc 0 1, g z := by
        gcongr
        exact Ico_subset_Icc_self

/-- The integral over the rectangle `[-1, 1] × [0, 1]` of `ℂ` of `g (w.re + c, w.im)` is the
integral of `g` over the window `[c - 1, c + 1] × [0, 1]` of the strip. -/
private theorem setLIntegral_reProdIm_Icc_comp_add (g : ℝ × ℝ → ℝ≥0∞) (c : ℝ) :
    ∫⁻ w in Icc (-1) 1 ×ℂ Icc 0 1, g (w.re + c, w.im) =
      ∫⁻ z in Icc (c - 1) (c + 1) ×ˢ Icc 0 1, g z := by
  have h := setLIntegral_reProdIm_comp_add g c (Icc (c - 1) (c + 1)) (Icc 0 1)
  rwa [preimage_add_const_Icc, sub_sub_cancel_left, add_sub_cancel_left] at h

/-- For `g` of period one in `t`, the integral over the rectangle `(-2, 2) × (-1, 2)` of `ℂ` of
`g (w.re + c, w.im)` is at most three times the integral of `g` over the window
`(c - 2, c + 2) × [0, 1]` of the strip. -/
private theorem setLIntegral_reProdIm_Ioo_comp_add_le {g : ℝ × ℝ → ℝ≥0∞}
    (hg : ∀ s t, g (s, t + 1) = g (s, t)) (c : ℝ) :
    ∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2, g (w.re + c, w.im) ≤
      3 * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, g z := by
  have h := setLIntegral_reProdIm_comp_add g c (Ioo (c - 2) (c + 2)) (Ioo (-1) 2)
  rw [preimage_add_const_Ioo, sub_sub_cancel_left, add_sub_cancel_left] at h
  exact h.trans_le (setLIntegral_prod_Ioo_neg_one_two_le hg measurableSet_Ioo)

/-- The pointwise bound `‖a‖ ≤ ‖b‖ + ‖c‖`, raised to the power `q ≥ 1` in `ℝ≥0∞`. -/
private theorem enorm_rpow_le_two_rpow_mul {E G H : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup G] [NormedAddCommGroup H] {a : E} {b : G} {c : H} (h : ‖a‖ ≤ ‖b‖ + ‖c‖)
    {q : ℝ} (hq : 1 ≤ q) :
    ‖a‖ₑ ^ q ≤ 2 ^ (q - 1) * (‖b‖ₑ ^ q + ‖c‖ₑ ^ q) := by
  have h' : ‖a‖ₑ ≤ ‖b‖ₑ + ‖c‖ₑ := by
    simpa only [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      using ENNReal.ofReal_le_ofReal h
  exact (ENNReal.rpow_le_rpow h' (by linarith)).trans
    (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)

/-- **The interior estimate on a rectangle of `ℂ`.** For `1 < p < ∞` there is a constant `A` such
that every `C¹` map `u : ℂ → F` satisfies `∫_K ‖u‖ᵖ + ∫_K ‖Du‖ᵖ ≤ A (∫_Ω ‖\bar∂u‖ᵖ + ∫_Ω ‖u‖ᵖ)` for
the rectangles `K = [-1, 1] × [0, 1]` and `Ω = (-2, 2) × (-1, 2)`: the interior Calderón–Zygmund
estimate `TauCeti.exists_eLpNorm_le_of_hasWeakConjWirtingerDerivOn` in integral form. -/
private theorem exists_setLIntegral_rpow_le_conjWirtingerDeriv {p : ℝ≥0} (hp : 1 < p) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ u : ℂ → F, ContDiff ℝ 1 u →
      (∫⁻ w in Icc (-1) 1 ×ℂ Icc 0 1, ‖u w‖ₑ ^ (p : ℝ)) +
          ∫⁻ w in Icc (-1) 1 ×ℂ Icc 0 1, ‖fderiv ℝ u w‖ₑ ^ (p : ℝ) ≤
        A * ((∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2, ‖conjWirtingerDeriv u w 1‖ₑ ^ (p : ℝ)) +
          ∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2, ‖u w‖ₑ ^ (p : ℝ)) := by
  have hq : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set Ω : TopologicalSpace.Opens ℂ := ⟨Ioo (-2) 2 ×ℂ Ioo (-1) 2, isOpen_Ioo.reProdIm isOpen_Ioo⟩
  set K : Set ℂ := Icc (-1) 1 ×ℂ Icc 0 1
  have hKΩ : K ⊆ Ω := fun w hw ↦ by
    simp only [K, Ω, TopologicalSpace.Opens.coe_mk, mem_reProdIm, mem_Icc, mem_Ioo] at hw ⊢
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨Ω', -, -, hΩ', C, hC⟩ := exists_eLpNorm_le_of_hasWeakConjWirtingerDerivOn (F := F)
    (p := (p : ℝ≥0∞)) (by exact_mod_cast hp) ENNReal.coe_ne_top
    (isCompact_Icc.reProdIm isCompact_Icc) hKΩ
  have h2 : (2 : ℝ≥0∞) ^ ((p : ℝ) - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  refine ⟨1 + (C : ℝ≥0∞) ^ (p : ℝ) * 2 ^ ((p : ℝ) - 1), ENNReal.add_ne_top.2 ⟨by simp,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) h2⟩,
    fun u hu ↦ ?_⟩
  have hDu : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hfc : Continuous fun w ↦ conjWirtingerDeriv u w 1 := by
    simp only [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
    fun_prop
  have hest := hC u _ (fderiv ℝ u) hu.continuous.memLpLoc hfc.memLpLoc
    (hasWeakConjWirtingerDerivOn_of_contDiffOn hu.contDiffOn)
    (hasWeakFDerivOn_of_differentiableOn (hDu.continuousOn.locallyIntegrableOn
      Ω.isOpen.measurableSet) fun w _ ↦ (hu.differentiable one_ne_zero) w)
  set X := ∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2, ‖conjWirtingerDeriv u w 1‖ₑ ^ (p : ℝ)
  set Y := ∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2, ‖u w‖ₑ ^ (p : ℝ)
  -- The derivative of `u` on `K`, by the interior estimate.
  have hX : eLpNorm (fun w ↦ conjWirtingerDeriv u w 1) p (volume.restrict Ω) ^ (p : ℝ) = X :=
    eLpNorm_nnreal_pow_eq_lintegral hp0 hfc.aestronglyMeasurable
  have hY : eLpNorm u p (volume.restrict Ω) ^ (p : ℝ) = Y :=
    eLpNorm_nnreal_pow_eq_lintegral hp0 hu.continuous.aestronglyMeasurable
  have hmono {g : ℂ → F} : eLpNorm g p (volume.restrict Ω') ≤ eLpNorm g p (volume.restrict Ω) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono (subset_closure.trans hΩ') le_rfl)
  have hDuK : ∫⁻ w in K, ‖fderiv ℝ u w‖ₑ ^ (p : ℝ) ≤
      (C : ℝ≥0∞) ^ (p : ℝ) * 2 ^ ((p : ℝ) - 1) * (X + Y) := by
    rw [← eLpNorm_nnreal_pow_eq_lintegral hp0 hDu.aestronglyMeasurable, ← hX, ← hY]
    calc eLpNorm (fderiv ℝ u) p (volume.restrict K) ^ (p : ℝ)
        ≤ ((C : ℝ≥0∞) * (eLpNorm (fun w ↦ conjWirtingerDeriv u w 1) p (volume.restrict Ω) +
            eLpNorm u p (volume.restrict Ω))) ^ (p : ℝ) :=
          ENNReal.rpow_le_rpow (hest.trans (mul_le_mul_right (add_le_add hmono hmono) _))
            (by linarith)
      _ ≤ _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_assoc]
          gcongr
          exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
  calc (∫⁻ w in K, ‖u w‖ₑ ^ (p : ℝ)) + ∫⁻ w in K, ‖fderiv ℝ u w‖ₑ ^ (p : ℝ)
      ≤ Y + (C : ℝ≥0∞) ^ (p : ℝ) * 2 ^ ((p : ℝ) - 1) * (X + Y) :=
        add_le_add (lintegral_mono_set hKΩ) hDuK
    _ ≤ (X + Y) + (C : ℝ≥0∞) ^ (p : ℝ) * 2 ^ ((p : ℝ) - 1) * (X + Y) := by
        gcongr; exact le_add_self
    _ = _ := by ring

omit [FiniteDimensional ℂ F] in
/-- The translate `w ↦ ξ (w.re + c, w.im)` of a section, read on `ℂ`: its derivatives along `1`
and `I` are the partial derivatives `∂s ξ` and `∂t ξ`. -/
private theorem fderiv_comp_equivRealProdCLM_add {ξ : ℝ × ℝ → F} (hξ : ContDiff ℝ 1 ξ) (c : ℝ)
    (w : ℂ) :
    fderiv ℝ (fun w ↦ ξ (equivRealProdCLM w + ((c, 0) : ℝ × ℝ))) w 1 =
        fderiv ℝ ξ (w.re + c, w.im) (1, 0) ∧
      fderiv ℝ (fun w ↦ ξ (equivRealProdCLM w + ((c, 0) : ℝ × ℝ))) w I =
        fderiv ℝ ξ (w.re + c, w.im) (0, 1) := by
  have hφ : equivRealProdCLM w + ((c, 0) : ℝ × ℝ) = (w.re + c, w.im) := by simp
  have h : HasFDerivAt (fun w ↦ ξ (equivRealProdCLM w + ((c, 0) : ℝ × ℝ)))
      ((fderiv ℝ ξ (equivRealProdCLM w + ((c, 0) : ℝ × ℝ))).comp
        (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) w :=
    ((hξ.differentiable one_ne_zero) _).hasFDerivAt.comp w
      (equivRealProdCLM.hasFDerivAt.add_const ((c, 0) : ℝ × ℝ))
  rw [h.fderiv, hφ]
  simp

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- If a real-linear map `D : ℂ → F` reads the partial derivatives of `ξ` at `z` along `1` and
`I`, then `‖jet ξ z‖ ≤ ‖ξ z‖ + ‖D‖`. -/
private theorem norm_jet_le_of_fderiv_apply [NormedSpace ℝ F] {ξ : ℝ × ℝ → F} {z : ℝ × ℝ}
    {D : ℂ →L[ℝ] F} (h₁ : D 1 = fderiv ℝ ξ z (1, 0)) (h₂ : D I = fderiv ℝ ξ z (0, 1)) :
    ‖jet ξ z‖ ≤ ‖ξ z‖ + ‖D‖ := by
  have h₁' := D.le_opNorm 1
  have h₂' := D.le_opNorm I
  rw [h₁, norm_one, mul_one] at h₁'
  rw [h₂, Complex.norm_I, mul_one] at h₂'
  rw [jet_apply, Prod.norm_mk, Prod.norm_mk]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (max_le
    (h₁'.trans (le_add_of_nonneg_left (norm_nonneg _)))
    (h₂'.trans (le_add_of_nonneg_left (norm_nonneg _))))

/-- **The local `Lᵖ` estimate on the cylinder.** For `1 < p < ∞` there is a constant `A` such
that every `C¹` section `ξ` of period one in `t` satisfies, on every window `[c - 1, c + 1]` of the
strip,

`∫_{[c - 1, c + 1] × [0, 1]} ‖jet ξ‖ᵖ ≤ A (∫_{(c - 2, c + 2) × [0, 1]} ‖∂s ξ + i ∂t ξ‖ᵖ +
  ∫_{(c - 2, c + 2) × [0, 1]} ‖ξ‖ᵖ)`.

This is the interior Calderón–Zygmund estimate for `\bar∂` on a fixed rectangle of `ℂ`, applied to
the translates of `ξ` and read on the strip through periodicity. -/
private theorem exists_setLIntegral_jet_le {p : ℝ≥0} (hp : 1 < p) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ ξ : ℝ × ℝ → F, ContDiff ℝ 1 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ c : ℝ, ∫⁻ z in Icc (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ) ≤
        A * ((∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
            ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ)) +
          ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ)) := by
  have hq : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  obtain ⟨A, hA, hAu⟩ := exists_setLIntegral_rpow_le_conjWirtingerDeriv (F := F) hp
  refine ⟨2 ^ ((p : ℝ) - 1) * A * 3, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) hA) (by simp), fun ξ hξ hper c ↦ ?_⟩
  -- The translate `u` of `ξ`, read on `ℂ`.
  set u : ℂ → F := fun w ↦ ξ (equivRealProdCLM w + ((c, 0) : ℝ × ℝ))
  have hφ (w : ℂ) : equivRealProdCLM w + ((c, 0) : ℝ × ℝ) = (w.re + c, w.im) := by simp
  have hu : ContDiff ℝ 1 u := hξ.comp (equivRealProdCLM.contDiff.add contDiff_const)
  have hd := fderiv_comp_equivRealProdCLM_add hξ c
  -- Pointwise, the jet of `ξ` is controlled by `u` and `Du`, and `\bar∂u` by `∂s ξ + i ∂t ξ`.
  have hjet (w : ℂ) : ‖jet ξ (w.re + c, w.im)‖ ≤ ‖u w‖ + ‖fderiv ℝ u w‖ := by
    rw [show u w = ξ (w.re + c, w.im) from congrArg ξ (hφ w)]
    exact norm_jet_le_of_fderiv_apply (hd w).1 (hd w).2
  have hcr (w : ℂ) : ‖conjWirtingerDeriv u w 1‖ₑ ^ (p : ℝ) ≤
      ‖fderiv ℝ ξ (w.re + c, w.im) (1, 0) + I • fderiv ℝ ξ (w.re + c, w.im) (0, 1)‖ₑ ^ (p : ℝ) := by
    refine ENNReal.rpow_le_rpow ?_ (by linarith)
    rw [conjWirtingerDeriv_apply, smul_eq_mul, mul_one, (hd w).1, (hd w).2, eNorm_smul]
    exact mul_le_of_le_one_left zero_le (by simp [eNorm_eq_nnNorm])
  calc ∫⁻ z in Icc (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ)
      = ∫⁻ w in Icc (-1) 1 ×ℂ Icc 0 1, ‖jet ξ (w.re + c, w.im)‖ₑ ^ (p : ℝ) :=
        (setLIntegral_reProdIm_Icc_comp_add _ c).symm
    _ ≤ 2 ^ ((p : ℝ) - 1) * ((∫⁻ w in Icc (-1) 1 ×ℂ Icc 0 1, ‖u w‖ₑ ^ (p : ℝ)) +
          ∫⁻ w in Icc (-1) 1 ×ℂ Icc 0 1, ‖fderiv ℝ u w‖ₑ ^ (p : ℝ)) := by
        rw [← lintegral_add_left (hu.continuous.eNorm.measurable.pow_const _),
          ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))]
        exact lintegral_mono fun w ↦ enorm_rpow_le_two_rpow_mul (hjet w) hq
    _ ≤ 2 ^ ((p : ℝ) - 1) * (A * ((∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2,
          ‖conjWirtingerDeriv u w 1‖ₑ ^ (p : ℝ)) +
          ∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2, ‖u w‖ₑ ^ (p : ℝ))) := by gcongr; exact hAu u hu
    _ ≤ 2 ^ ((p : ℝ) - 1) * (A * (3 * (∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
            ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ)) +
          3 * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ))) := by
        gcongr
        · refine (lintegral_mono hcr).trans (setLIntegral_reProdIm_Ioo_comp_add_le (g := fun z ↦
            ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ)) (fun s t ↦ ?_) c)
          have h := jet_add_one_of_periodic hper s t
          simp only [jet_apply, Prod.mk.injEq] at h
          rw [h.2.1, h.2.2]
        · simp only [u, hφ]
          exact setLIntegral_reProdIm_Ioo_comp_add_le (g := fun z ↦ ‖ξ z‖ₑ ^ (p : ℝ))
            (fun s t ↦ by rw [hper]) c
    _ = _ := by ring

/-- A function of period one in `t` has at most three times its integral over the window
`(z.1 - 1, z.1 + 1) × [0, 1]` on the unit ball about `z`, which lies in three periods of the
window. -/
private theorem setLIntegral_ball_le_three_mul {g : ℝ × ℝ → ℝ≥0∞}
    (hg : ∀ s t, g (s, t + 1) = g (s, t)) (z : ℝ × ℝ) :
    ∫⁻ y in ball z 1, g y ≤ 3 * ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Icc 0 1, g y := by
  set n : ℤ := ⌊z.2 - 1⌋
  have hsub : ball z 1 ⊆ Ioo (z.1 - 1) (z.1 + 1) ×ˢ Ico (n : ℝ) (n + (3 : ℕ)) := by
    intro y hy
    simp only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hy
    have h₁ := Int.floor_le (z.2 - 1)
    have h₂ := Int.lt_floor_add_one (z.2 - 1)
    simp only [mem_prod, mem_Ioo, mem_Ico, Nat.cast_ofNat]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hper : Periodic g ((0 : ℝ), (1 : ℝ)) := fun y ↦ by
    obtain ⟨a, b⟩ := y
    simpa using hg a b
  calc ∫⁻ y in ball z 1, g y
      ≤ ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Ico (n : ℝ) (n + (3 : ℕ)), g y :=
        lintegral_mono_set hsub
    _ = 3 * ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Ico 0 1, g y := by
        rw [hper.setLIntegral_prod_Ico_intCast_add_natCast measurableSet_Ioo]
        norm_num
    _ ≤ 3 * ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Icc 0 1, g y := by
        gcongr
        exact Ico_subset_Icc_self

/-- **Morrey's estimate on windows of the cylinder.** For `p > 2` there is a constant `A` such that
every `C¹` section `ξ` of period one in `t` satisfies
`‖ξ z‖ᵖ ≤ A ∫_{(s - 1, s + 1) × [0, 1]} ‖jet ξ‖ᵖ` at every point `z = (s, t)`. -/
private theorem exists_enorm_rpow_le_setLIntegral_jet {p : ℝ≥0} (hp : 2 < p) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ ξ : ℝ × ℝ → F, ContDiff ℝ 1 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z : ℝ × ℝ, ‖ξ z‖ₑ ^ (p : ℝ) ≤
        A * ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Icc 0 1, ‖jet ξ y‖ₑ ^ (p : ℝ) := by
  set q : ℝ := (p : ℝ)
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp.le
  have hq : 0 ≤ q := p.coe_nonneg
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp' : (Module.finrank ℝ (ℝ × ℝ) : ℝ≥0) < p := by
    rw [Module.finrank_prod, Module.finrank_self]
    exact_mod_cast hp
  obtain ⟨C, hC⟩ := exists_enorm_le_mul_eLpNorm_add_eLpNorm_fderiv (μ := volume) (F := F) hp1 hp'
    1 (measure_ball_pos volume (0 : ℝ × ℝ) one_pos).ne'
  refine ⟨(3 * C : ℝ≥0∞) ^ q * 3, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq (ENNReal.mul_ne_top (by simp) (by simp))) (by simp),
    fun ξ hξ hper z ↦ ?_⟩
  set N := eLpNorm (jet ξ) p (volume.restrict (ball z 1))
  have h₁ : ‖ξ z‖ₑ ≤ 3 * C * N := by
    have hder := eLpNorm_fderiv_le_two_mul_eLpNorm_jet (μ := volume.restrict (ball z 1))
      (hξ.continuous_fderiv one_ne_zero).aestronglyMeasurable p
    have hval := eLpNorm_le_eLpNorm_jet (μ := volume.restrict (ball z 1))
      hξ.continuous.aestronglyMeasurable p
    calc ‖ξ z‖ₑ ≤ C * (eLpNorm ξ p (volume.restrict (ball z 1)) +
          eLpNorm (fderiv ℝ ξ) p (volume.restrict (ball z 1))) :=
          hC _ ξ z isOpen_ball ((convex_ball z 1).starConvex (mem_ball_self one_pos))
            hξ.contDiffOn (by rw [inter_self, Measure.addHaar_ball_center volume z])
      _ ≤ C * (N + 2 * N) := by gcongr
      _ = 3 * C * N := by ring
  have hball := setLIntegral_ball_le_three_mul (g := fun y ↦ ‖jet ξ y‖ₑ ^ q)
    (fun a b ↦ by simp only [jet_add_one_of_periodic hper a b]) z
  calc ‖ξ z‖ₑ ^ q ≤ (3 * C * N) ^ q := ENNReal.rpow_le_rpow h₁ hq
    _ = (3 * C : ℝ≥0∞) ^ q * ∫⁻ y in ball z 1, ‖jet ξ y‖ₑ ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq,
          eLpNorm_nnreal_pow_eq_lintegral hp0 (continuous_jet hξ).aestronglyMeasurable]
    _ ≤ (3 * C : ℝ≥0∞) ^ q * (3 * ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Icc 0 1,
          ‖jet ξ y‖ₑ ^ q) := by gcongr
    _ = (3 * C : ℝ≥0∞) ^ q * 3 * ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Icc 0 1,
          ‖jet ξ y‖ₑ ^ q := by ring

/-! ### A weighted `W^{1,2}` estimate -/

/-- The weight `(1 + (δ u)²)⁻¹`, whose logarithmic derivative is at most `δ` and whose square is
integrable. -/
private noncomputable def weight (δ u : ℝ) : ℝ := (1 + (δ * u) ^ 2)⁻¹

private theorem weight_pos (δ u : ℝ) : 0 < weight δ u := by
  unfold weight; positivity

private theorem weight_le_one (δ u : ℝ) : weight δ u ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

private theorem contDiff_weight (δ : ℝ) : ContDiff ℝ ⊤ (weight δ) := by
  unfold weight
  exact (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)).inv fun u ↦ by positivity

private theorem hasDerivAt_weight (δ u : ℝ) :
    HasDerivAt (weight δ) (-(2 * δ * (δ * u)) * weight δ u ^ 2) u := by
  have h : HasDerivAt (fun y ↦ 1 + (δ * y) ^ 2) (2 * δ * (δ * u)) u := by
    convert (((hasDerivAt_id' u).const_mul δ).pow 2).const_add 1 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  exact (h.inv (by positivity)).congr_deriv (by simp [weight, div_eq_mul_inv, inv_pow])

/-- The derivative of the weight is at most `|δ|` times the weight. -/
private theorem abs_deriv_weight_le (δ u : ℝ) :
    |-(2 * δ * (δ * u)) * weight δ u ^ 2| ≤ |δ| * weight δ u := by
  have hw := weight_pos δ u
  have hx : |δ * u| / (1 + (δ * u) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_abs (δ * u), sq_nonneg (|δ * u| - 1)]
  have h₁ : |2 * δ * (δ * u)| * weight δ u ≤ |δ| := by
    rw [abs_mul, abs_mul, abs_two, mul_assoc, weight, ← div_eq_mul_inv]
    calc 2 * |δ| * (|δ * u| / (1 + (δ * u) ^ 2)) ≤ 2 * |δ| * (1 / 2) := by gcongr
      _ = |δ| := by ring
  rw [abs_mul, abs_neg, abs_of_pos (pow_pos hw 2), sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ hw.le

private theorem integrable_weight_sq {δ : ℝ} (hδ : δ ≠ 0) :
    Integrable fun u ↦ weight δ u ^ 2 := by
  refine (integrable_inv_one_add_sq.comp_mul_left' hδ).mono'
    ((contDiff_weight δ).continuous.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall
      fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_left (weight_pos δ u).le (weight_le_one δ u)

/-- Absorbing half of the left-hand side: `E ≤ X + E / 2` with `E` finite gives `E ≤ 2 X`. -/
private theorem le_two_mul_of_le_add_inv_two_mul {E X : ℝ≥0∞} (hE : E ≠ ∞)
    (h : E ≤ X + 2⁻¹ * E) : E ≤ 2 * X := by
  have h' : 2⁻¹ * E + 2⁻¹ * E ≤ X + 2⁻¹ * E := by
    rwa [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h'' := (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by simp) hE)).1 h'
  calc E = 2 * (2⁻¹ * E) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * X := by gcongr

/-- The slope `δ = (2 C₀ + 1)⁻¹` of the weight satisfies `δ ≤ 1` and `C₀ δ ≤ 1 / 2`. -/
private theorem coe_inv_two_mul_add_one_le (C₀ : ℝ≥0) :
    (((2 * C₀ + 1)⁻¹ : ℝ≥0) : ℝ) ≤ 1 ∧ (C₀ : ℝ≥0∞) * ((2 * C₀ + 1)⁻¹ : ℝ≥0) ≤ 2⁻¹ := by
  have h : (C₀ : ℝ) * (2 * (C₀ : ℝ) + 1)⁻¹ ≤ 2⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨by push_cast; exact inv_le_one_of_one_le₀ (by linarith [C₀.coe_nonneg]), ?_⟩
  have h' : C₀ * (2 * C₀ + 1)⁻¹ ≤ 2⁻¹ := by exact_mod_cast h
  rw [← ENNReal.coe_mul, ← ENNReal.coe_two, ← ENNReal.coe_inv two_ne_zero]
  exact_mod_cast h'

omit [FiniteDimensional ℂ F] in
/-- The jet of the weighted section `η = w(s - c) ξ` is `w(s - c) jet ξ` plus the commutator term
`(0, w'(s - c) ξ, 0)`, whose norm is at most `δ ‖jet η‖`. -/
private theorem jet_weight_smul {δ : ℝ≥0} (c : ℝ) {ξ : ℝ × ℝ → F} (hξ : ContDiff ℝ 1 ξ)
    (z : ℝ × ℝ) :
    jet (fun z ↦ weight δ (z.1 - c) • ξ z) z = weight δ (z.1 - c) • jet ξ z +
        (0, (-(2 * δ * (δ * (z.1 - c))) * weight δ (z.1 - c) ^ 2) • ξ z, 0) ∧
      ‖(-(2 * δ * (δ * (z.1 - c))) * weight δ (z.1 - c) ^ 2) • ξ z‖ ≤
        δ * ‖jet (fun z ↦ weight δ (z.1 - c) • ξ z) z‖ := by
  refine ⟨jet_smul_fst ((hasDerivAt_weight δ (z.1 - c)).comp_sub_const z.1 c)
    ((hξ.differentiable one_ne_zero) z), ?_⟩
  have hd := abs_deriv_weight_le δ (z.1 - c)
  rw [abs_of_nonneg δ.coe_nonneg] at hd
  calc ‖(-(2 * δ * (δ * (z.1 - c))) * weight δ (z.1 - c) ^ 2) • ξ z‖
      ≤ δ * weight δ (z.1 - c) * ‖ξ z‖ := by rw [norm_smul, Real.norm_eq_abs]; gcongr
    _ = δ * ‖weight δ (z.1 - c) • ξ z‖ := by
        rw [mul_assoc, norm_smul, Real.norm_of_nonneg (weight_pos δ (z.1 - c)).le]
    _ ≤ δ * ‖jet (fun z ↦ weight δ (z.1 - c) • ξ z) z‖ := by
        gcongr; exact StripSobolev.norm_le_norm_jet (fun z ↦ weight δ (z.1 - c) • ξ z) z

/-- The `W^{1,2}` estimate applied to the weighted section `η = w(s - c) ξ`, with the commutator
of `D` and the weight absorbed: `‖jet η‖₂ ≤ 2 C₀ ‖w(s - c) D ξ‖₂` for `δ = (2 C₀ + 1)⁻¹`. -/
private theorem eLpNorm_jet_weight_smul_le {M : ℝ × ℝ → F × F × F →L[ℝ] F}
    (hM0 : ∀ z v, M z (0, v, 0) = v) {C₀ : ℝ≥0}
    (h2 : ∀ ξ ∈ testSection F, eLpNorm (jet ξ) 2 stripMeasure ≤
      C₀ * eLpNorm (fun z ↦ M z (jet ξ z)) 2 stripMeasure)
    {ξ : ℝ × ℝ → F} (hξ : ξ ∈ testSection F) (c : ℝ) :
    eLpNorm (jet fun z ↦ weight ((2 * C₀ + 1)⁻¹ : ℝ≥0) (z.1 - c) • ξ z) 2 stripMeasure ≤
      2 * (C₀ * eLpNorm (fun z ↦ weight ((2 * C₀ + 1)⁻¹ : ℝ≥0) (z.1 - c) • M z (jet ξ z)) 2
        stripMeasure) := by
  set δ : ℝ≥0 := (2 * C₀ + 1)⁻¹
  have hξ1 : ContDiff ℝ 1 ξ := (mem_testSection_iff.1 hξ).1.of_le (by norm_num)
  set η : ℝ × ℝ → F := fun z ↦ weight δ (z.1 - c) • ξ z
  have hη : η ∈ testSection F := smul_comp_fst_mem_testSection
    (((contDiff_weight δ).comp (contDiff_id.sub contDiff_const)).of_le le_top) hξ
  set d : ℝ × ℝ → F := fun z ↦ (-(2 * δ * (δ * (z.1 - c))) * weight δ (z.1 - c) ^ 2) • ξ z
  have hdc : Continuous d := by
    have := (contDiff_weight δ).continuous
    have := hξ1.continuous
    fun_prop
  have hDη : (fun z ↦ M z (jet η z)) = fun z ↦ weight δ (z.1 - c) • M z (jet ξ z) + d z := by
    funext z
    rw [(jet_weight_smul c hξ1 z).1, map_add, map_smul, hM0]
  have hd : eLpNorm d 2 stripMeasure ≤ δ * eLpNorm (jet η) 2 stripMeasure := by
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := jet η) (c := δ) (μ := stripMeasure)
      hdc.aestronglyMeasurable (Filter.Eventually.of_forall (jet_weight_smul c hξ1 · |>.2)) 2
    rwa [ENNReal.ofReal_coe_nnreal] at h
  refine le_two_mul_of_le_add_inv_two_mul (memLp_jet hη 2).eLpNorm_ne_top ?_
  calc eLpNorm (jet η) 2 stripMeasure ≤ C₀ * eLpNorm (fun z ↦ M z (jet η z)) 2 stripMeasure :=
        h2 η hη
    _ ≤ C₀ * (eLpNorm (fun z ↦ weight δ (z.1 - c) • M z (jet ξ z)) 2 stripMeasure +
          δ * eLpNorm (jet η) 2 stripMeasure) := by
        rw [hDη]
        gcongr
        exact (eLpNorm_add_le (f := fun z ↦ weight δ (z.1 - c) • M z (jet ξ z)) (g := d)
          (by norm_num)).trans (add_le_add le_rfl hd)
    _ = C₀ * eLpNorm (fun z ↦ weight δ (z.1 - c) • M z (jet ξ z)) 2 stripMeasure +
          C₀ * δ * eLpNorm (jet η) 2 stripMeasure := by ring
    _ ≤ C₀ * eLpNorm (fun z ↦ weight δ (z.1 - c) • M z (jet ξ z)) 2 stripMeasure +
          2⁻¹ * eLpNorm (jet η) 2 stripMeasure := by
        gcongr; exact (coe_inv_two_mul_add_one_le C₀).2

/-- **The weighted `W^{1,2}` estimate.** Let `D ξ = M (jet ξ)` be a first-order operator whose
coefficient field acts on the `∂s` slot of a jet by the identity, and suppose that `D` bounds the
`W^{1,2}` norm of every test section: `‖jet ξ‖₂ ≤ C₀ ‖D ξ‖₂`. Then the same bound holds, with the
constant `4 C₀`, after multiplying both sides by the weight `w(s - c) = (1 + (δ (s - c))²)⁻¹`,
`δ = (2 C₀ + 1)⁻¹`, for every centre `c`: the commutator of `D` with the weight is the
multiplication by `w'`, which is at most `δ w` and is absorbed. -/
private theorem eLpNorm_weight_smul_jet_le {M : ℝ × ℝ → F × F × F →L[ℝ] F}
    (hM0 : ∀ z v, M z (0, v, 0) = v) {C₀ : ℝ≥0}
    (h2 : ∀ ξ ∈ testSection F, eLpNorm (jet ξ) 2 stripMeasure ≤
      C₀ * eLpNorm (fun z ↦ M z (jet ξ z)) 2 stripMeasure)
    {ξ : ℝ × ℝ → F} (hξ : ξ ∈ testSection F) (c : ℝ) :
    eLpNorm (fun z ↦ weight ((2 * C₀ + 1)⁻¹ : ℝ≥0) (z.1 - c) • jet ξ z) 2 stripMeasure ≤
      4 * C₀ * eLpNorm (fun z ↦ weight ((2 * C₀ + 1)⁻¹ : ℝ≥0) (z.1 - c) • M z (jet ξ z)) 2
        stripMeasure := by
  set δ : ℝ≥0 := (2 * C₀ + 1)⁻¹
  have hξ1 : ContDiff ℝ 1 ξ := (mem_testSection_iff.1 hξ).1.of_le (by norm_num)
  have hwc : Continuous fun z : ℝ × ℝ ↦ weight δ (z.1 - c) :=
    (contDiff_weight δ).continuous.comp (continuous_fst.sub continuous_const)
  -- The weighted jet of `ξ` is the jet of `w ξ` up to the commutator term.
  have hpt (z : ℝ × ℝ) : ‖weight δ (z.1 - c) • jet ξ z‖ ≤
      2 * ‖jet (fun z ↦ weight δ (z.1 - c) • ξ z) z‖ := by
    obtain ⟨hj, hd⟩ := jet_weight_smul c hξ1 z
    rw [eq_sub_of_add_eq hj.symm]
    refine (norm_sub_le _ _).trans ?_
    have h0 : ‖((0 : F), (-(2 * δ * (δ * (z.1 - c))) * weight δ (z.1 - c) ^ 2) • ξ z, (0 : F))‖ =
        ‖(-(2 * δ * (δ * (z.1 - c))) * weight δ (z.1 - c) ^ 2) • ξ z‖ := by
      simp [Prod.norm_def]
    rw [h0]
    nlinarith [(coe_inv_two_mul_add_one_le C₀).1, norm_nonneg (jet (fun z ↦
      weight δ (z.1 - c) • ξ z) z)]
  calc eLpNorm (fun z ↦ weight δ (z.1 - c) • jet ξ z) 2 stripMeasure
      ≤ ENNReal.ofReal 2 * eLpNorm (jet fun z ↦ weight δ (z.1 - c) • ξ z) 2 stripMeasure :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hwc.smul (continuous_jet hξ1)).aestronglyMeasurable
          (Filter.Eventually.of_forall hpt) 2
    _ ≤ 2 * (2 * (C₀ * eLpNorm (fun z ↦ weight δ (z.1 - c) • M z (jet ξ z)) 2 stripMeasure)) := by
        rw [ENNReal.ofReal_ofNat]; gcongr; exact eLpNorm_jet_weight_smul_le hM0 h2 hξ c
    _ = _ := by ring

/-! ### Averaging over windows -/

/-- The integral over the window `(c - r, c + r) × [0, 1]` as an integral over the strip of a
function of `(c, z)`, measurable when `g` is. -/
private theorem setLIntegral_window_eq (g : ℝ × ℝ → ℝ≥0∞) (r c : ℝ) :
    ∫⁻ z in Ioo (c - r) (c + r) ×ˢ Icc 0 1, g z =
      ∫⁻ z, {x : ℝ × (ℝ × ℝ) | x.2.1 ∈ Ioo (x.1 - r) (x.1 + r)}.indicator (fun x ↦ g x.2) (c, z)
        ∂stripMeasure := by
  have hA : MeasurableSet (Ioo (c - r) (c + r) ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hset : Ioo (c - r) (c + r) ×ˢ Icc 0 1 =
      Ioo (c - r) (c + r) ×ˢ (univ : Set ℝ) ∩ (univ : Set ℝ) ×ˢ Icc 0 1 := by
    ext z; simp
  rw [hset, ← Measure.restrict_restrict hA, ← lintegral_indicator hA]
  refine lintegral_congr fun z ↦ ?_
  simp only [indicator, mem_prod, mem_univ, and_true, mem_ofPred_eq]

private theorem measurableSet_window (r : ℝ) :
    MeasurableSet {x : ℝ × (ℝ × ℝ) | x.2.1 ∈ Ioo (x.1 - r) (x.1 + r)} := by
  simp only [mem_Ioo]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

/-- The integral over a window of a measurable function is measurable in the centre. -/
private theorem measurable_setLIntegral_window {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) (r : ℝ) :
    Measurable fun c ↦ ∫⁻ z in Ioo (c - r) (c + r) ×ˢ Icc 0 1, g z := by
  simp_rw [setLIntegral_window_eq]
  exact ((hg.comp measurable_snd).indicator (measurableSet_window r)).lintegral_prod_right'

/-- **Averaging over windows.** The integrals of a measurable function over the windows
`(c - r) (c + r) × [0, 1]`, integrated over the centre `c`, give `2 r` times its integral over
the strip. -/
private theorem lintegral_setLIntegral_window {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) (r : ℝ) :
    ∫⁻ c, ∫⁻ z in Ioo (c - r) (c + r) ×ˢ Icc 0 1, g z =
      ENNReal.ofReal (2 * r) * ∫⁻ z, g z ∂stripMeasure := by
  simp_rw [setLIntegral_window_eq]
  rw [lintegral_lintegral_swap (μ := volume) (ν := stripMeasure)
    (f := fun c z ↦ {x : ℝ × (ℝ × ℝ) | x.2.1 ∈ Ioo (x.1 - r) (x.1 + r)}.indicator
      (fun x ↦ g x.2) (c, z))
    ((hg.comp measurable_snd).indicator (measurableSet_window r)).aemeasurable,
    ← lintegral_const_mul _ hg]
  refine lintegral_congr fun z ↦ ?_
  have h : (fun c ↦ {x : ℝ × (ℝ × ℝ) | x.2.1 ∈ Ioo (x.1 - r) (x.1 + r)}.indicator
      (fun x ↦ g x.2) (c, z)) = (Ioo (z.1 - r) (z.1 + r)).indicator fun _ ↦ g z := by
    funext c
    simp only [indicator, mem_ofPred_eq, mem_Ioo]
    congr 1
    exact propext ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  rw [h, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, mul_comm]
  congr 2
  ring

/-- The integral over the strip of a function of `s` alone is its integral over the line. -/
private theorem lintegral_comp_fst_stripMeasure {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, h z.1 ∂stripMeasure = ∫⁻ s, h s := by
  rw [stripMeasure_eq_prod, lintegral_prod (fun z : ℝ × ℝ ↦ h z.1)
    (hh.comp measurable_fst).aemeasurable]
  simp

/-! ### The estimate on a window -/

/-- `x ^ (1 - 1 / r) y ≤ x + y ^ r` for `r ≥ 1`: whichever of `x` and `y ^ r` is larger
dominates the product. -/
private theorem rpow_one_sub_inv_mul_le {r : ℝ} (hr : 1 ≤ r) (x y : ℝ≥0∞) :
    x ^ (1 - r⁻¹) * y ≤ x + y ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hθ : 0 ≤ 1 - r⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hr)
  rcases le_or_gt (y ^ r) x with h | h
  · have hy : y ≤ x ^ r⁻¹ := by
      simpa only [ENNReal.rpow_rpow_inv hr0.ne'] using
        ENNReal.rpow_le_rpow h (inv_nonneg.2 hr0.le)
    calc x ^ (1 - r⁻¹) * y ≤ x ^ (1 - r⁻¹) * x ^ r⁻¹ := by gcongr
      _ = x := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hθ (inv_nonneg.2 hr0.le), sub_add_cancel,
            ENNReal.rpow_one]
      _ ≤ x + y ^ r := le_self_add
  · have hx : x ^ (1 - r⁻¹) ≤ y ^ (r - 1) := by
      calc x ^ (1 - r⁻¹) ≤ (y ^ r) ^ (1 - r⁻¹) := ENNReal.rpow_le_rpow h.le hθ
        _ = y ^ (r - 1) := by
            rw [← ENNReal.rpow_mul]
            congr 1
            field_simp
    calc x ^ (1 - r⁻¹) * y ≤ y ^ (r - 1) * y := by gcongr
      _ = y ^ (r - 1) * y ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
      _ = y ^ r := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
      _ ≤ x + y ^ r := le_add_self

omit [FiniteDimensional ℂ F] in
/-- **Interpolation on a window.** By Morrey's estimate the supremum of `‖ξ‖` on the window of
radius `2` is controlled by the `Lᵖ` norm of the jet on the window of radius `3`, so the `Lᵖ`
norm of `ξ` on the smaller window is at most `ε` times that `Lᵖ` norm of the jet plus a power of
the `L²` norm of `ξ`, for every `ε > 0`. -/
private theorem setLIntegral_window_rpow_le {p : ℝ≥0} (hp : 2 < p) {ξ : ℝ × ℝ → F}
    (hξ : Continuous ξ) {A : ℝ≥0∞}
    (hA : ∀ z : ℝ × ℝ, ‖ξ z‖ₑ ^ (p : ℝ) ≤
      A * ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Icc 0 1, ‖jet ξ y‖ₑ ^ (p : ℝ))
    {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hεt : ε ≠ ∞) (c : ℝ) :
    ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ) ≤
      ε * A * (∫⁻ z in Ioo (c - 3) (c + 3) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ)) +
        (ε ^ (-(1 - ((p : ℝ) / 2)⁻¹)) *
          ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (2 : ℝ)) ^ ((p : ℝ) / 2) := by
  have hq : (2 : ℝ) < p := by exact_mod_cast hp
  have hθ : 0 ≤ 1 - ((p : ℝ) / 2)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
  have hqθ : (p : ℝ) * (1 - ((p : ℝ) / 2)⁻¹) = p - 2 := by field_simp
  generalize hθdef : 1 - ((p : ℝ) / 2)⁻¹ = θ at hθ hqθ ⊢
  generalize hJ : ∫⁻ z in Ioo (c - 3) (c + 3) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ) = J
  generalize hL : ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (2 : ℝ) = L
  -- Pointwise on the window, `‖ξ‖ᵖ = (‖ξ‖ᵖ)^θ ‖ξ‖² ≤ (A J)^θ ‖ξ‖²`.
  have hpt : ∀ z ∈ Ioo (c - 2) (c + 2) ×ˢ Icc (0 : ℝ) 1,
      ‖ξ z‖ₑ ^ (p : ℝ) ≤ (A * J) ^ θ * ‖ξ z‖ₑ ^ (2 : ℝ) := by
    intro z hz
    have hsplit : ‖ξ z‖ₑ ^ (p : ℝ) = (‖ξ z‖ₑ ^ (p : ℝ)) ^ θ * ‖ξ z‖ₑ ^ (2 : ℝ) := by
      rw [← ENNReal.rpow_mul, hqθ, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_two,
        sub_add_cancel]
    have hwin : ∫⁻ y in Ioo (z.1 - 1) (z.1 + 1) ×ˢ Icc 0 1, ‖jet ξ y‖ₑ ^ (p : ℝ) ≤ J :=
      hJ ▸ lintegral_mono_set (prod_mono (Ioo_subset_Ioo (by linarith [hz.1.1])
        (by linarith [hz.1.2])) le_rfl)
    rw [hsplit]
    gcongr
    exact (hA z).trans (by gcongr)
  have hint : ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ) ≤ (A * J) ^ θ * L := by
    rw [← hL, ← lintegral_const_mul _ (hξ.eNorm.measurable.pow_const _)]
    exact setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Icc) hpt
  have hεθ : ε ^ θ * ε ^ (-θ) = 1 := by
    rw [ENNReal.rpow_neg, ENNReal.mul_inv_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.2 hε0)
      hεt).ne' (ENNReal.rpow_ne_top_of_nonneg hθ hεt)]
  have heq : (ε * A * J) ^ θ * (ε ^ (-θ) * L) = (A * J) ^ θ * L := by
    rw [show (ε * A * J) ^ θ * (ε ^ (-θ) * L) = (ε ^ θ * ε ^ (-θ)) * ((A * J) ^ θ * L) by
      rw [mul_assoc ε A J, ENNReal.mul_rpow_of_nonneg _ _ hθ]; ring, hεθ, one_mul]
  have hyoung := rpow_one_sub_inv_mul_le ((one_le_div two_pos).2 hq.le) (ε * A * J)
    (ε ^ (-θ) * L)
  rw [hθdef] at hyoung
  exact hint.trans (heq.symm.trans_le hyoung)

/-- On the window `(c - 2, c + 2)`, the weight `w(s - c)` is at least `(1 + (2 δ)²)⁻¹`. -/
private theorem one_le_mul_weight {δ s c : ℝ} (hs : s ∈ Ioo (c - 2) (c + 2)) :
    1 ≤ (1 + (2 * δ) ^ 2) * weight δ (s - c) := by
  have h : (δ * (s - c)) ^ 2 ≤ (2 * δ) ^ 2 := by
    rw [mul_pow, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hs.1, hs.2]) (sq_nonneg δ)
  rw [weight, ← div_eq_mul_inv, one_le_div (by positivity)]
  linarith

/-- The `L²` norm of `ξ` on the window of radius `2` about `c` is controlled by the weighted
`L²` norm of `jet ξ`, since the weight `w(s - c)` is at least `(1 + (2 δ)²)⁻¹` there. -/
private theorem setLIntegral_window_sq_le {ξ f : ℝ × ℝ → F} (hξ : ContDiff ℝ 1 ξ) {δ : ℝ}
    {C : ℝ≥0∞} (c : ℝ)
    (hw : eLpNorm (fun z ↦ weight δ (z.1 - c) • jet ξ z) 2 stripMeasure ≤
      C * eLpNorm (fun z ↦ weight δ (z.1 - c) • f z) 2 stripMeasure) :
    ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (2 : ℝ) ≤
      (ENNReal.ofReal (1 + (2 * δ) ^ 2) * C) ^ (2 : ℝ) *
        eLpNorm (fun z ↦ weight δ (z.1 - c) • f z) 2 stripMeasure ^ (2 : ℝ) := by
  set a : ℝ≥0∞ := ENNReal.ofReal (1 + (2 * δ) ^ 2) with ha
  have hwc : Continuous fun z : ℝ × ℝ ↦ weight δ (z.1 - c) :=
    (contDiff_weight δ).continuous.comp (continuous_fst.sub continuous_const)
  have hpt : ∀ z ∈ Ioo (c - 2) (c + 2) ×ˢ Icc (0 : ℝ) 1,
      ‖ξ z‖ₑ ^ (2 : ℝ) ≤ a ^ (2 : ℝ) * ‖weight δ (z.1 - c) • jet ξ z‖ₑ ^ (2 : ℝ) := by
    intro z hz
    rw [← ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    gcongr
    have hle : ‖ξ z‖ ≤ (1 + (2 * δ) ^ 2) * ‖weight δ (z.1 - c) • jet ξ z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (weight_pos δ _).le, ← mul_assoc]
      exact (StripSobolev.norm_le_norm_jet ξ z).trans
        (le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_weight hz.1))
    rw [ha, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hle
  have hsq : ∫⁻ z, ‖weight δ (z.1 - c) • jet ξ z‖ₑ ^ (2 : ℝ) ∂stripMeasure =
      eLpNorm (fun z ↦ weight δ (z.1 - c) • jet ξ z) 2 stripMeasure ^ (2 : ℝ) := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := fun z ↦ weight δ (z.1 - c) • jet ξ z)
        two_ne_zero (hwc.smul (continuous_jet hξ)).aestronglyMeasurable).symm
  calc ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
          a ^ (2 : ℝ) * ‖weight δ (z.1 - c) • jet ξ z‖ₑ ^ (2 : ℝ) :=
        setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Icc) hpt
    _ ≤ ∫⁻ z, a ^ (2 : ℝ) * ‖weight δ (z.1 - c) • jet ξ z‖ₑ ^ (2 : ℝ) ∂stripMeasure :=
        lintegral_mono_set (prod_mono (subset_univ _) le_rfl)
    _ = a ^ (2 : ℝ) *
          eLpNorm (fun z ↦ weight δ (z.1 - c) • jet ξ z) 2 stripMeasure ^ (2 : ℝ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two
          ENNReal.ofReal_ne_top), hsq]
    _ ≤ a ^ (2 : ℝ) *
          (C * eLpNorm (fun z ↦ weight δ (z.1 - c) • f z) 2 stripMeasure) ^ (2 : ℝ) := by gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _
          zero_le_two, mul_assoc]

/-- **Hölder's inequality for the weight.** For the finite measure `ν = w(s - c)² ds dt`, of
total mass `∫ w²`, the `L²` norm of `f` is at most `(∫ w²)^(1/2 - 1/p)` times its `Lᵖ` norm, so
`‖w(s - c) f‖₂ᵖ ≤ (∫ w²)^(p/2 - 1) ∫ w(s - c)² ‖f‖ᵖ`. -/
private theorem eLpNorm_weight_smul_rpow_le {p : ℝ≥0} (hp : 2 < p) {f : ℝ × ℝ → F}
    (hf : Continuous f) (δ c : ℝ) :
    eLpNorm (fun z ↦ weight δ (z.1 - c) • f z) 2 stripMeasure ^ (p : ℝ) ≤
      (∫⁻ u, ENNReal.ofReal (weight δ u ^ 2)) ^ ((p : ℝ) / 2 - 1) *
        ∫⁻ z, ENNReal.ofReal (weight δ (z.1 - c) ^ 2) * ‖f z‖ₑ ^ (p : ℝ) ∂stripMeasure := by
  set ρ : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (weight δ (z.1 - c) ^ 2)
  have hwc : Continuous fun z : ℝ × ℝ ↦ weight δ (z.1 - c) :=
    (contDiff_weight δ).continuous.comp (continuous_fst.sub continuous_const)
  have hρ : Measurable ρ := (hwc.pow 2).measurable.ennreal_ofReal
  set ν := stripMeasure.withDensity ρ
  -- The weighted norm of `f` is the norm of `f` for the measure `ν`.
  have hν2 : eLpNorm (fun z ↦ weight δ (z.1 - c) • f z) 2 stripMeasure = eLpNorm f 2 ν := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := stripMeasure)
      (f := fun z ↦ weight δ (z.1 - c) • f z) two_ne_zero (hwc.smul hf).aestronglyMeasurable
    have h' := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := ν) two_ne_zero
      hf.aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h h'
    refine (ENNReal.rpow_left_injective two_ne_zero) ?_
    simp only
    rw [h, h', lintegral_withDensity_eq_lintegral_mul _ hρ (hf.eNorm.measurable.pow_const _)]
    refine lintegral_congr fun z ↦ ?_
    have hw0 := (weight_pos δ (z.1 - c)).le
    simp only [Pi.mul_apply, ρ, ← ofReal_norm, norm_smul, Real.norm_of_nonneg hw0,
      ENNReal.ofReal_mul hw0, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg hw0 zero_le_two, Real.rpow_two]
  have hνuniv : ν univ = ∫⁻ u, ENNReal.ofReal (weight δ u ^ 2) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_comp_fst_stripMeasure (h := fun s ↦ ENNReal.ofReal (weight δ (s - c) ^ 2))
        (((contDiff_weight δ).continuous.comp (continuous_id.sub continuous_const)).pow 2
          |>.measurable.ennreal_ofReal),
      lintegral_sub_right_eq_self (fun u ↦ ENNReal.ofReal (weight δ u ^ 2)) c]
  have hνp : eLpNorm f p ν ^ (p : ℝ) = ∫⁻ z, ρ z * ‖f z‖ₑ ^ (p : ℝ) ∂stripMeasure := by
    rw [eLpNorm_nnreal_pow_eq_lintegral (zero_lt_two.trans hp).ne' hf.aestronglyMeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hρ (hf.eNorm.measurable.pow_const _)]
    rfl
  have hhol : eLpNorm f 2 ν ≤ eLpNorm f p ν * ν univ ^ (1 / (2 : ℝ) - 1 / (p : ℝ)) := by
    simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν) (p := 2) (q := p)
      (by exact_mod_cast hp.le) hf.aestronglyMeasurable
  have hexp : (1 / (2 : ℝ) - 1 / (p : ℝ)) * p = (p : ℝ) / 2 - 1 := by field_simp
  rw [hν2, ← hνuniv, ← hνp]
  calc eLpNorm f 2 ν ^ (p : ℝ)
      ≤ (eLpNorm f p ν * ν univ ^ (1 / (2 : ℝ) - 1 / (p : ℝ))) ^ (p : ℝ) := by gcongr
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ p.coe_nonneg, ← ENNReal.rpow_mul, hexp,
          mul_comm]

/-- **The `L²` norm on a window by Hölder's inequality.** If the weighted estimate
`‖w_c jet ξ‖₂ ≤ C ‖w_c f‖₂` holds for the weight `w_c(s) = w(s - c)`, then the `L²` norm of `ξ` on
the window of radius `2` about `c`, raised to the power `p / 2`, is at most a constant times
`∫ w_c² ‖f‖ᵖ`: Hölder's inequality for the finite measure `w_c² ds dt`, whose total mass is
`∫ w²`. -/
private theorem rpow_setLIntegral_window_sq_le {p : ℝ≥0} (hp : 2 < p) {ξ f : ℝ × ℝ → F}
    (hξ : ContDiff ℝ 1 ξ) (hf : Continuous f) {δ : ℝ} {C : ℝ≥0∞} (c : ℝ)
    (hw : eLpNorm (fun z ↦ weight δ (z.1 - c) • jet ξ z) 2 stripMeasure ≤
      C * eLpNorm (fun z ↦ weight δ (z.1 - c) • f z) 2 stripMeasure) :
    (∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (2 : ℝ)) ^ ((p : ℝ) / 2) ≤
      (ENNReal.ofReal (1 + (2 * δ) ^ 2) * C) ^ (p : ℝ) *
        (∫⁻ u, ENNReal.ofReal (weight δ u ^ 2)) ^ ((p : ℝ) / 2 - 1) *
          ∫⁻ z, ENNReal.ofReal (weight δ (z.1 - c) ^ 2) * ‖f z‖ₑ ^ (p : ℝ) ∂stripMeasure := by
  calc (∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (2 : ℝ)) ^ ((p : ℝ) / 2)
      ≤ ((ENNReal.ofReal (1 + (2 * δ) ^ 2) * C) ^ (2 : ℝ) *
          eLpNorm (fun z ↦ weight δ (z.1 - c) • f z) 2 stripMeasure ^ (2 : ℝ)) ^
            ((p : ℝ) / 2) := by
        gcongr
        exact setLIntegral_window_sq_le hξ c hw
    _ = (ENNReal.ofReal (1 + (2 * δ) ^ 2) * C) ^ (p : ℝ) *
          eLpNorm (fun z ↦ weight δ (z.1 - c) • f z) 2 stripMeasure ^ (p : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_div_cancel₀ _ two_ne_zero]
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact eLpNorm_weight_smul_rpow_le hp hf δ c

omit [FiniteDimensional ℂ F] in
/-- **The local estimate with a zeroth-order term.** For `D ξ = ∂s ξ + i ∂t ξ + B ξ` with
`‖B‖ ≤ K`, the local estimate `TauCeti.CylinderSobolev.exists_setLIntegral_jet_le` bounds the
`Lᵖ` norm of the jet on the window of radius `1` by the `Lᵖ` norms of `D ξ` and of `ξ` on the window
of radius `2`. -/
private theorem setLIntegral_window_jet_le {p : ℝ≥0} (hp : 1 < p)
    {M : ℝ × ℝ → F × F × F →L[ℝ] F} (hMc : Continuous M) {B : ℝ × ℝ → F →L[ℝ] F}
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1) {K : ℝ≥0}
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K)
    {A : ℝ≥0∞} (hA : ∀ ξ : ℝ × ℝ → F, ContDiff ℝ 1 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ c : ℝ, ∫⁻ z in Icc (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ) ≤
        A * ((∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
            ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ)) +
          ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ)))
    {ξ : ℝ × ℝ → F} (hξ : ContDiff ℝ 1 ξ) (hper : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (c : ℝ) :
    ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ) ≤
      A * (2 ^ ((p : ℝ) - 1) + (2 ^ ((p : ℝ) - 1) * (K : ℝ≥0∞) ^ (p : ℝ) + 1)) *
        ((∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖M z (jet ξ z)‖ₑ ^ (p : ℝ)) +
          ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ)) := by
  have hq : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  set a : ℝ≥0∞ := 2 ^ ((p : ℝ) - 1)
  set b : ℝ≥0∞ := a * (K : ℝ≥0∞) ^ (p : ℝ) + 1
  have hD : Continuous fun z ↦ M z (jet ξ z) := hMc.clm_apply (continuous_jet hξ)
  -- Pointwise, `∂s ξ + i ∂t ξ = D ξ - B ξ`.
  have hpt (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ Icc 0 1) :
      ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ) ≤
      a * ‖M z (jet ξ z)‖ₑ ^ (p : ℝ) + a * (K : ℝ≥0∞) ^ (p : ℝ) * ‖ξ z‖ₑ ^ (p : ℝ) := by
    have hle : ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ ≤
        ‖M z (jet ξ z)‖ + ‖(K : ℝ) • ξ z‖ := by
      rw [hM, jet_apply, norm_smul, Real.norm_of_nonneg K.coe_nonneg]
      calc ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖
          = ‖(fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1) + B z (ξ z)) - B z (ξ z)‖ := by
            rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact ((B z).le_opNorm _).trans (by gcongr; exact hBK z hz)
    refine (enorm_rpow_le_two_rpow_mul hle hq).trans_eq ?_
    rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_add, ← mul_assoc]
    simp [a, eNorm_eq_nnNorm]
  have hG : ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
      ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ) ≤
      a * (∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖M z (jet ξ z)‖ₑ ^ (p : ℝ)) +
        a * (K : ℝ≥0∞) ^ (p : ℝ) * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ) := by
    refine (setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Icc) fun z hz ↦
      hpt z ⟨mem_univ _, hz.2⟩).trans_eq ?_
    rw [lintegral_add_left ((hD.eNorm.measurable.pow_const _).const_mul _),
      lintegral_const_mul _ (hD.eNorm.measurable.pow_const _),
      lintegral_const_mul _ (hξ.continuous.eNorm.measurable.pow_const _)]
  set Dw := ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖M z (jet ξ z)‖ₑ ^ (p : ℝ)
  set U := ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ)
  calc ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ)
      ≤ ∫⁻ z in Icc (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ) :=
        lintegral_mono_set (prod_mono Ioo_subset_Icc_self le_rfl)
    _ ≤ A * (a * Dw + a * (K : ℝ≥0∞) ^ (p : ℝ) * U + U) :=
        (hA ξ hξ hper c).trans (by gcongr)
    _ ≤ A * ((a + b) * Dw + (a + b) * U) := by
        gcongr A * ?_
        calc a * Dw + a * (K : ℝ≥0∞) ^ (p : ℝ) * U + U = a * Dw + b * U := by ring
          _ ≤ (a + b) * Dw + (a + b) * U := by gcongr <;> simp
    _ = A * (a + b) * (Dw + U) := by ring

/-- **Averaging the weight over the centre.** For a measurable `g`, integrating
`∫ w(s - c)² g` over the centre `c` gives `(∫ w²) ∫ g`. -/
private theorem lintegral_lintegral_weight_mul {δ : ℝ} {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ c, ∫⁻ z, ENNReal.ofReal (weight δ (z.1 - c) ^ 2) * g z ∂stripMeasure =
      (∫⁻ u, ENNReal.ofReal (weight δ u ^ 2)) * ∫⁻ z, g z ∂stripMeasure := by
  have hwm : Measurable fun x : ℝ × (ℝ × ℝ) ↦ ENNReal.ofReal (weight δ (x.2.1 - x.1) ^ 2) * g x.2 :=
    ((((contDiff_weight δ).continuous.comp (continuous_fst.comp continuous_snd |>.sub
      continuous_fst)).pow 2).measurable.ennreal_ofReal).mul (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap (μ := volume) (ν := stripMeasure)
    (f := fun c z ↦ ENNReal.ofReal (weight δ (z.1 - c) ^ 2) * g z) hwm.aemeasurable,
    ← lintegral_const_mul _ hg]
  refine lintegral_congr fun z ↦ ?_
  rw [lintegral_mul_const (g z) (f := fun c ↦ ENNReal.ofReal (weight δ (z.1 - c) ^ 2))
    (((contDiff_weight δ).continuous.comp (continuous_const.sub continuous_id)).pow 2
      |>.measurable.ennreal_ofReal)]
  congr 1
  exact lintegral_sub_left_eq_self (μ := volume) (fun u ↦ ENNReal.ofReal (weight δ u ^ 2)) z.1

/-! ### The estimate on the cylinder -/

omit [FiniteDimensional ℂ F] in
/-- **Integrating the window estimates over the centre.** Let `J = ∫ ‖jet ξ‖ᵖ` be finite and
`N = ∫ ‖f‖ᵖ`, and suppose that for every centre `c` the window estimates hold: `jet ξ` on the window
of radius `1` is controlled by `f` and `ξ` on the window of radius `2`, the `Lᵖ` norm of `ξ` there
by `ε` times that of the jet on the window of radius `3` plus a power of the `L²` norm of `ξ`, and
that power by `∫ w_c² ‖f‖ᵖ`. Integrating over `c` turns windows of radius `r` into `2 r` times the
whole strip and `∫ w_c²` into `∫ w²`, and if `6 A ε A' ≤ 1` the jet term on the right is absorbed:
`J ≤ (4 A + A E K I) N`. -/
private theorem lintegral_jet_rpow_le_of_window {p : ℝ≥0} {ξ f : ℝ × ℝ → F}
    (hξ : ContDiff ℝ 1 ξ) (hf : Continuous f) {δ : ℝ} {A A' ε E K I : ℝ≥0∞}
    (hA : A ≠ ∞) (hE : E ≠ ∞) (hK : K ≠ ∞) (hεA : A * (ε * A') * 6 ≤ 1)
    (hI : ∫⁻ u, ENNReal.ofReal (weight δ u ^ 2) = I)
    (hJ : ∫⁻ z, ‖jet ξ z‖ₑ ^ (p : ℝ) ∂stripMeasure ≠ ∞)
    (h₁ : ∀ c, ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ) ≤
      A * ((∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖f z‖ₑ ^ (p : ℝ)) +
        ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ)))
    (h₂ : ∀ c, ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ) ≤
      ε * A' * (∫⁻ z in Ioo (c - 3) (c + 3) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ)) +
        E * K * ∫⁻ z, ENNReal.ofReal (weight δ (z.1 - c) ^ 2) * ‖f z‖ₑ ^ (p : ℝ) ∂stripMeasure) :
    ∫⁻ z, ‖jet ξ z‖ₑ ^ (p : ℝ) ∂stripMeasure ≤
      (A * 4 + A * E * K * I) * ∫⁻ z, ‖f z‖ₑ ^ (p : ℝ) ∂stripMeasure := by
  set J := ∫⁻ z, ‖jet ξ z‖ₑ ^ (p : ℝ) ∂stripMeasure
  set N := ∫⁻ z, ‖f z‖ₑ ^ (p : ℝ) ∂stripMeasure
  have hjm : Measurable fun z ↦ ‖jet ξ z‖ₑ ^ (p : ℝ) :=
    (continuous_jet hξ).eNorm.measurable.pow_const _
  have hfm : Measurable fun z ↦ ‖f z‖ₑ ^ (p : ℝ) := hf.eNorm.measurable.pow_const _
  have hR := lintegral_lintegral_weight_mul (δ := δ) hfm
  rw [hI] at hR
  have hJ₁ := lintegral_setLIntegral_window hjm 1
  have hJ₃ := lintegral_setLIntegral_window hjm 3
  have hN₂ := lintegral_setLIntegral_window hfm 2
  norm_num at hJ₁ hJ₃ hN₂
  have hsum : 2 * J ≤ A * (4 * N + (ε * A' * (6 * J) + E * K * (I * N))) := by
    calc 2 * J = ∫⁻ c, ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ) := hJ₁.symm
      _ ≤ ∫⁻ c, A * ((∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖f z‖ₑ ^ (p : ℝ)) +
            (ε * A' * (∫⁻ z in Ioo (c - 3) (c + 3) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ)) +
              E * K * ∫⁻ z, ENNReal.ofReal (weight δ (z.1 - c) ^ 2) * ‖f z‖ₑ ^ (p : ℝ)
                ∂stripMeasure)) :=
          lintegral_mono fun c ↦ (h₁ c).trans (by gcongr; exact h₂ c)
      _ = A * (4 * N + (ε * A' * (6 * J) + E * K * (I * N))) := by
          rw [lintegral_const_mul' _ _ hA, lintegral_add_left
            (measurable_setLIntegral_window hfm 2), lintegral_add_left
            ((measurable_setLIntegral_window hjm 3).const_mul _),
            lintegral_const_mul _ (measurable_setLIntegral_window hjm 3),
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top hE hK), hR, hN₂, hJ₃]
  have habs : J + J ≤ J + (A * 4 + A * E * K * I) * N := by
    calc J + J = 2 * J := (two_mul J).symm
      _ ≤ A * (4 * N + (ε * A' * (6 * J) + E * K * (I * N))) := hsum
      _ = A * (ε * A') * 6 * J + (A * 4 + A * E * K * I) * N := by ring
      _ ≤ 1 * J + (A * 4 + A * E * K * I) * N := by gcongr
      _ = J + (A * 4 + A * E * K * I) * N := by rw [one_mul]
  exact (ENNReal.add_le_add_iff_left hJ).1 habs

/-- From `∫ ‖g‖ᵖ ≤ A ∫ ‖f‖ᵖ` with `A` finite to `‖g‖_p ≤ A^(1/p) ‖f‖_p`. -/
private theorem eLpNorm_le_of_lintegral_rpow_le {E G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup G] {μ : Measure (ℝ × ℝ)} {p : ℝ≥0} (hp : p ≠ 0) {A : ℝ≥0∞}
    (hA : A ≠ ∞) {g : ℝ × ℝ → E} {f : ℝ × ℝ → G} (hg : AEStronglyMeasurable g μ)
    (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ z, ‖g z‖ₑ ^ (p : ℝ) ∂μ ≤ A * ∫⁻ z, ‖f z‖ₑ ^ (p : ℝ) ∂μ) :
    eLpNorm g p μ ≤ (A ^ (p : ℝ)⁻¹).toNNReal * eLpNorm f p μ := by
  rw [eLpNorm_nnreal_eq_lintegral hp hg, eLpNorm_nnreal_eq_lintegral hp hf,
    ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA), one_div,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow h (by positivity)

/-- For finite `X`, the number `ε = (X + 1)⁻¹` is positive, finite and satisfies `X ε ≤ 1`. -/
private theorem inv_add_one_facts {X : ℝ≥0∞} (hX : X ≠ ∞) :
    (X + 1)⁻¹ ≠ 0 ∧ (X + 1)⁻¹ ≠ ∞ ∧ X * (X + 1)⁻¹ ≤ 1 := by
  have h : X + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hX, by simp⟩
  refine ⟨ENNReal.inv_ne_zero.2 h, ENNReal.inv_ne_top.2 (by simp), ?_⟩
  calc X * (X + 1)⁻¹ ≤ (X + 1) * (X + 1)⁻¹ := by gcongr; exact le_self_add
    _ = 1 := ENNReal.mul_inv_cancel (by simp) h

/-- **The `W^{1,p}` estimate from the `W^{1,2}` estimate.** Let `F` be a finite-dimensional complex
inner product space and `D ξ = M (jet ξ) = ∂s ξ + i ∂t ξ + B ξ` a first-order operator on the
cylinder with continuous coefficient field and bounded zeroth-order term `‖B‖ ≤ K`. If `D` bounds
the `W^{1,2}` norm of every test section, `‖jet ξ‖₂ ≤ C₀ ‖D ξ‖₂`, then for every `2 < p < ∞` it
bounds the `W^{1,p}` norm: `‖jet ξ‖_p ≤ C ‖D ξ‖_p`.

The interior Calderón–Zygmund estimate controls the jet on unit windows by `D ξ` and `ξ` on larger
windows. Morrey's estimate and the `L²` bound interpolate the `Lᵖ` norm of `ξ` on a window between
the `Lᵖ` norm of the jet and the `L²` norm of `ξ`, and a weighted form of the `W^{1,2}` estimate
with the weight `(1 + (δ (s - c))²)⁻¹` controls that `L²` norm by `D ξ`, away from `c` with a
square-integrable decay. Integrating over the centres `c` of the windows and absorbing the jet
term gives the estimate on the whole cylinder. -/
theorem exists_eLpNorm_jet_le_mul_eLpNorm_of_two_lt {M : ℝ × ℝ → F × F × F →L[ℝ] F}
    (hMc : Continuous M) {B : ℝ × ℝ → F →L[ℝ] F}
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1) {K : ℝ≥0}
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K)
    {C₀ : ℝ≥0} (h2 : ∀ ξ ∈ testSection F, eLpNorm (jet ξ) 2 stripMeasure ≤
      C₀ * eLpNorm (fun z ↦ M z (jet ξ z)) 2 stripMeasure)
    {p : ℝ≥0} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ ξ ∈ testSection F,
      eLpNorm (jet ξ) p stripMeasure ≤ C * eLpNorm (fun z ↦ M z (jet ξ z)) p stripMeasure := by
  have hp1 : 1 < p := one_lt_two.trans hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp1
  have hM0 : ∀ z v, M z (0, v, 0) = v := fun z v ↦ by simp [hM]
  obtain ⟨A₁, hA₁, hCZ⟩ := exists_setLIntegral_jet_le (F := F) hp1
  obtain ⟨A₃, hA₃, hMor⟩ := exists_enorm_rpow_le_setLIntegral_jet (F := F) hp
  set δ : ℝ≥0 := (2 * C₀ + 1)⁻¹
  have hδ : (δ : ℝ) ≠ 0 := by simp only [δ, ne_eq, NNReal.coe_eq_zero, inv_eq_zero]; positivity
  set I := ∫⁻ u, ENNReal.ofReal (weight δ u ^ 2)
  have hI : I ≠ ∞ := (integrable_weight_sq hδ).lintegral_lt_top.ne
  set A₂ := A₁ * (2 ^ ((p : ℝ) - 1) + (2 ^ ((p : ℝ) - 1) * (K : ℝ≥0∞) ^ (p : ℝ) + 1))
  have hq1 : 0 ≤ (p : ℝ) - 1 := by linarith [show (1 : ℝ) < p by exact_mod_cast hp1]
  have hq2 : 0 ≤ (p : ℝ) / 2 - 1 := by linarith [show (2 : ℝ) < p by exact_mod_cast hp]
  have hA₂ : A₂ ≠ ∞ := by finiteness
  obtain ⟨hε0, hεt, hεA⟩ := inv_add_one_facts
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA₂ hA₃) (by simp : (6 : ℝ≥0∞) ≠ ∞))
  set ε := (A₂ * A₃ * 6 + 1)⁻¹
  replace hεA : A₂ * (ε * A₃) * 6 ≤ 1 := by
    calc A₂ * (ε * A₃) * 6 = (A₂ * A₃ * 6) * ε := by ring
      _ ≤ 1 := hεA
  set E := (ε ^ (-(1 - ((p : ℝ) / 2)⁻¹))) ^ ((p : ℝ) / 2)
  have hE : E ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) fun h ↦ by
    rcases ENNReal.rpow_eq_top_iff.1 h with h | h
    · exact hε0 h.1
    · exact hεt h.1
  set K₃ := (ENNReal.ofReal (1 + (2 * (δ : ℝ)) ^ 2) * (4 * (C₀ : ℝ≥0∞))) ^ (p : ℝ) *
    I ^ ((p : ℝ) / 2 - 1)
  have hK₃ : K₃ ≠ ∞ := by finiteness
  set A' := A₂ * 4 + A₂ * E * K₃ * I
  have hA' : A' ≠ ∞ := by finiteness
  refine ⟨(A' ^ (p : ℝ)⁻¹).toNNReal, fun ξ hξ ↦ ?_⟩
  obtain ⟨hξ2, hper, -⟩ := mem_testSection_iff.1 hξ
  have hξ1 : ContDiff ℝ 1 ξ := hξ2.of_le (by norm_num)
  have hf : Continuous fun z ↦ M z (jet ξ z) := hMc.clm_apply (continuous_jet hξ1)
  have hJ : ∫⁻ z, ‖jet ξ z‖ₑ ^ (p : ℝ) ∂stripMeasure ≠ ∞ := by
    rw [← eLpNorm_nnreal_pow_eq_lintegral hp0 (continuous_jet hξ1).aestronglyMeasurable]
    exact ENNReal.rpow_ne_top_of_nonneg hq0.le (memLp_jet hξ p).eLpNorm_ne_top
  have hmain := lintegral_jet_rpow_le_of_window hξ1 hf hA₂ hE hK₃ hεA rfl hJ
    (setLIntegral_window_jet_le hp1 hMc hM hBK hCZ hξ1 hper) fun c ↦
      (setLIntegral_window_rpow_le hp hξ1.continuous (hMor ξ hξ1 hper) hε0 hεt c).trans (by
        gcongr
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_assoc]
        gcongr
        exact rpow_setLIntegral_window_sq_le hp hξ1 hf c
          (eLpNorm_weight_smul_jet_le hM0 h2 hξ c))
  exact eLpNorm_le_of_lintegral_rpow_le hp0 hA' (continuous_jet hξ1).aestronglyMeasurable
    hf.aestronglyMeasurable hmain

section W1p

variable {M : ℝ × ℝ → F × F × F →L[ℝ] F} {B : ℝ × ℝ → F →L[ℝ] F} {K C₀ : ℝ≥0}

/-- The coefficient field `(a, b, c) ↦ b + i c + B a` with `‖B‖ ≤ K` on the strip is essentially
bounded on the strip. -/
private theorem memLp_top_of_forall_eq_add (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) : MemLp M ∞ stripMeasure := by
  have hMm : AEStronglyMeasurable M stripMeasure := hMc.aestronglyMeasurable
  refine memLp_top_of_bound (E := F × F × F →L[ℝ] F) hMm (2 + K) (ae_restrict_of_forall_mem
    (MeasurableSet.univ.prod measurableSet_Icc) fun z hz ↦ ?_)
  refine (M z).opNorm_le_bound (by positivity) fun v ↦ ?_
  have h₁ : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h₂ : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have h₃ : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  have hB : ‖B z v.1‖ ≤ K * ‖v‖ :=
    ((B z).le_opNorm _).trans (mul_le_mul (hBK z hz) h₁ (norm_nonneg _) K.coe_nonneg)
  rw [hM]
  calc ‖v.2.1 + I • v.2.2 + B z v.1‖ ≤ ‖v.2.1‖ + ‖I • v.2.2‖ + ‖B z v.1‖ := norm_add₃_le
    _ ≤ ‖v‖ + ‖v‖ + K * ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]; gcongr
    _ = (2 + K) * ‖v‖ := by ring

variable [Fact (1 ≤ (p : ℝ≥0∞))]

/-- **The `W^{1,p}` estimate on `W^{1,p}(ℝ × S¹, F)`.** Under the hypotheses of
`TauCeti.CylinderSobolev.exists_eLpNorm_jet_le_mul_eLpNorm_of_two_lt`, the realization of
`D ξ = ∂s ξ + i ∂t ξ + B ξ` on `W^{1,p}(ℝ × S¹, F)`, `2 < p < ∞`, is bounded below:
`‖x‖ ≤ C ‖D x‖`. -/
theorem exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_two_lt {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hMc : Continuous M)
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K)
    (h2 : ∀ ξ ∈ testSection F, eLpNorm (jet ξ) 2 stripMeasure ≤
      C₀ * eLpNorm (fun z ↦ M z (jet ξ z)) 2 stripMeasure) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ x : W1p F p,
      ‖x‖ ≤ C * ‖(jetOperator p stripMeasure M).comp (W1p F p).subtypeL x‖ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_jet_le_mul_eLpNorm_of_two_lt hMc hM hBK h2 hp
  have hMm := memLp_top_of_forall_eq_add hMc hM hBK
  refine ⟨C, fun x ↦ StripSobolev.jetClosure_subset_of_isClosed
    (s := {f | ‖f‖ ≤ C * ‖jetOperator p stripMeasure M f‖})
    (isClosed_le continuous_norm (by fun_prop)) ?_ x.property⟩
  rintro _ ⟨ξ, rfl⟩
  have he : eLpNorm (fun z ↦ M z (jet (ξ : ℝ × ℝ → F) z)) p stripMeasure =
      eLpNorm (jetOperator p stripMeasure M (jetLp p (testSection F) ξ)) p stripMeasure := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [coeFn_jetOperator hMm (jetLp p (testSection F) ξ), coeFn_jetLp p ξ]
      with z h₁ h₂
    rw [h₁, h₂]
  simp only [mem_ofPred_eq]
  rw [norm_jetLp, Lp.norm_def, ← he, ← ENNReal.coe_toReal (r := C), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (he ▸ Lp.eLpNorm_ne_top _))
    (hC ξ ξ.property)

/-- Under the hypotheses of
`TauCeti.CylinderSobolev.exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_two_lt`, the
realization on `W^{1,p}(ℝ × S¹, F)` of `D ξ = ∂s ξ + i ∂t ξ + B ξ` is injective. -/
theorem injective_jetOperator_comp_subtypeL_of_two_lt {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hMc : Continuous M) (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K)
    (h2 : ∀ ξ ∈ testSection F, eLpNorm (jet ξ) 2 stripMeasure ≤
      C₀ * eLpNorm (fun z ↦ M z (jet ξ z)) 2 stripMeasure) (hp : 2 < p) :
    Function.Injective ((jetOperator p stripMeasure M).comp (W1p F p).subtypeL) :=
  have ⟨_, hC⟩ :=
    exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_two_lt hMc hM hBK h2 hp
  (ContinuousLinearMap.antilipschitz_of_bound _ hC).injective

/-- Under the hypotheses of
`TauCeti.CylinderSobolev.exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_two_lt`, the
realization on `W^{1,p}(ℝ × S¹, F)` of `D ξ = ∂s ξ + i ∂t ξ + B ξ` has closed range. -/
theorem isClosed_range_jetOperator_comp_subtypeL_of_two_lt {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hMc : Continuous M) (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1)
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K)
    (h2 : ∀ ξ ∈ testSection F, eLpNorm (jet ξ) 2 stripMeasure ≤
      C₀ * eLpNorm (fun z ↦ M z (jet ξ z)) 2 stripMeasure) (hp : 2 < p) :
    IsClosed (((jetOperator p stripMeasure M).comp (W1p F p).subtypeL).range :
      Set (Lp F p stripMeasure)) :=
  have ⟨_, hC⟩ :=
    exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_two_lt hMc hM hBK h2 hp
  (ContinuousLinearMap.antilipschitz_of_bound _ hC).isClosed_range
    (ContinuousLinearMap.uniformContinuous _)

end W1p

end TauCeti.CylinderSobolev
