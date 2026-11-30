/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.Periodization
public import TauCeti.Analysis.Sobolev.JetOperator
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Estimate
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.MeasureTheory.Measure.Haar.Prod
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.Instances.Real.Periodic

/-!
# `Lᵠ` annihilators of first-order operators on the cylinder are square integrable

Let `V` be a finite-dimensional real inner product space, `J₀` a linear map of `V` with
`J₀² = -1` and `B_t` a continuous loop of linear maps of `V` of period one, and consider the
first-order operator `D ξ = ∂s ξ + J₀ ∂t ξ + B_t ξ` on sections of the trivial bundle with fibre `V`
over the cylinder `ℝ × S¹` (`TauCeti.firstOrderJetCoeff`). In a unitary frame this is the form of
the stationary linearized Floer operator `∂s + i (∂t - S_t)`, with `B_t = -i S_t`.

On `W^{1,p}(ℝ × S¹, V)`, `p > 2`, the operator `D` maps into `Lᵖ`, whose dual is `Lᵠ` for the
conjugate exponent `q = p / (p - 1) < 2`. A functional annihilating the image of `D` is therefore
represented by a section `η ∈ Lᵠ` with `∫ ⟪η, D ξ⟫ = 0` over the strip for every test section `ξ`.
This file proves that such an `η` is square integrable on the strip, as soon as `1 < q ≤ 2`
(`TauCeti.CylinderSobolev.memLp_two_of_forall_integral_inner_firstOrderJetCoeff_eq_zero`). The
`L²` theory of `D`, where the annihilator of the image is a kernel element of the formal adjoint
and is handled by Hilbert space methods, then applies to `η`.

* **The weak adjoint equation.** Extend `η` with period one in `t`. Its integral against `D ξ` over
  the plane vanishes for every compactly supported `C²` map `ξ`
  (`TauCeti.CylinderSobolev.integral_inner_jet_eq_zero_of_forall_testSection`). Read in the complex
  coordinate `w = s + i t` and translated by `c` along the cylinder, it is a weak solution of the
  adjoint equation `∂s η + J₀ᵀ ∂t η - B_tᵀ η = 0` in the sense of `TauCeti.IsWeakCRSolution`, whose
  formal adjoint operator is `-D`.
* **The local estimate.** By the interior estimate for weak solutions of Cauchy–Riemann equations
  with Sobolev coefficients (`TauCeti.exists_eLpNormWkp_one_le_of_isWeakCRSolution_of_le`, which
  bootstraps the integrability of the solution), the `L²` norm of `η` on the window
  `[c - 1, c + 1] × [0, 1]` is at most a constant `C`, independent of `c`, times the `Lᵠ` norm of
  `η` on the rectangle `(c - 2, c + 2) × (-1, 2)`; by periodicity the latter is controlled by the
  window `(c - 2, c + 2) × [0, 1]` (`TauCeti.setLIntegral_reProdIm_Ioo_comp_add_le`).
* **Summation.** Write `W(c)` for `∫ ‖η‖ᵠ` over that window, and `N` for the integral over the
  whole strip. Since `q ≤ 2`, the `(2 / q)`-th power of `W(c)` is at most `W(c)` times
  `N^((2 - q) / q)`, and integrating the window estimates over the centre `c`
  (`TauCeti.lintegral_setLIntegral_Ioo_sub_add_prod`) bounds `∫ ‖η‖²` over the strip by a constant
  times `N`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Appendix B.4 (interior regularity of weak solutions of the linear
  Cauchy–Riemann equation) and Section 3.1 (the Fredholm theory of the operators
  `∂s + J ∂t + S` on `W^{1,p}`).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal InnerProductSpace Distributions

namespace TauCeti.CylinderSobolev

open StripSobolev (jet jet_apply stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The identification `w ↦ (w.re + c, w.im)` of `ℂ` with the plane `ℝ × ℝ`, translated by `c`
along the cylinder. -/
private noncomputable def translateChart (c : ℝ) : ℂ ≃ₜ ℝ × ℝ :=
  equivRealProdCLM.toHomeomorph.trans (Homeomorph.addRight ((c, 0) : ℝ × ℝ))

private theorem translateChart_apply (c : ℝ) (w : ℂ) : translateChart c w = (w.re + c, w.im) := by
  simp [translateChart]

private theorem translateChart_symm_apply (c : ℝ) (z : ℝ × ℝ) :
    (translateChart c).symm z = equivRealProdCLM.symm (z - ((c, 0) : ℝ × ℝ)) := by
  rw [Homeomorph.symm_apply_eq]
  simp [translateChart]

private theorem measurePreserving_translateChart (c : ℝ) :
    MeasurePreserving (translateChart c) volume volume := by
  have he : MeasurePreserving (equivRealProdCLM : ℂ → ℝ × ℝ) volume volume :=
    Complex.coe_measurableEquivRealProd_eq_equivRealProdCLM ▸
      Complex.volume_preserving_equiv_real_prod
  exact (measurePreserving_add_right volume ((c, 0) : ℝ × ℝ)).comp he

omit [FiniteDimensional ℝ V] in
/-- The jet of `φ` read on the plane through `translateChart c` records the derivatives of `φ`
along `1` and `I`. -/
private theorem jet_comp_translateChart_symm {φ : ℂ → V} (hφ : ContDiff ℝ 1 φ) (c : ℝ) (w : ℂ) :
    jet (φ ∘ (translateChart c).symm) (translateChart c w) =
      (φ w, fderiv ℝ φ w 1, fderiv ℝ φ w I) := by
  have hs (z : ℝ × ℝ) :
      HasFDerivAt (translateChart c).symm (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) z := by
    rw [funext (translateChart_symm_apply c)]
    exact ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const ((c, 0) : ℝ × ℝ))).congr_fderiv
        (ContinuousLinearMap.comp_id _)
  have h := ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp (translateChart c w)
    (hs (translateChart c w))
  rw [Homeomorph.symm_apply_apply] at h
  rw [jet_apply, h.fderiv]
  simp [equivRealProdCLM_symm_apply]

/-- The formal adjoint of `∂s + J₀ᵀ ∂t - B_tᵀ` is `-(∂s + J₀ ∂t + B_t)`, the operator `D` of
`TauCeti.firstOrderJetCoeff` with the sign reversed. -/
private theorem crFormalAdjoint_eq_neg_firstOrderJetCoeff {J₀ : V →L[ℝ] V} {B : ℝ → V →L[ℝ] V}
    (φ : ℂ → V) (w : ℂ) :
    crFormalAdjoint (fun _ ↦ ContinuousLinearMap.adjoint J₀)
        (fderiv ℝ fun _ : ℂ ↦ ContinuousLinearMap.adjoint J₀)
        (fun w ↦ -ContinuousLinearMap.adjoint (B w.im)) φ w =
      -firstOrderJetCoeff J₀ (B w.im) (φ w, fderiv ℝ φ w 1, fderiv ℝ φ w I) := by
  simp only [crFormalAdjoint_def, ContinuousLinearMap.adjoint_adjoint, fderiv_const_apply,
    map_neg, firstOrderJetCoeff_apply]
  simp
  abel

/-- **The translates of a weak annihilator solve the adjoint equation.** If `g` is locally `Lᵠ`
and `∫ ⟪g, D ξ⟫ = 0` over the plane for every compactly supported `C²` map `ξ`, where
`D ξ = ∂s ξ + J₀ ∂t ξ + B_t ξ`, then each translate `g ∘ translateChart c`, read on `ℂ`, is a weak
solution of `∂s η + J₀ᵀ ∂t η - B_tᵀ η = 0`, whose formal adjoint operator is `-D`. -/
private theorem isWeakCRSolution_comp_translateChart {J₀ : V →L[ℝ] V} {B : ℝ → V →L[ℝ] V}
    (hB : Continuous B) {q : ℝ≥0} (hq1 : (1 : ℝ≥0∞) ≤ q) {g : ℝ × ℝ → V}
    (hgloc : MemLpLoc q univ g)
    (hplane : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      ∫ z, ⟪g z, firstOrderJetCoeff J₀ (B z.2) (jet ξ z)⟫_ℝ = 0) (c : ℝ) :
    IsWeakCRSolution q ⊤ (fun _ ↦ ContinuousLinearMap.adjoint J₀)
      (fderiv ℝ fun _ : ℂ ↦ ContinuousLinearMap.adjoint J₀)
      (fun w ↦ -ContinuousLinearMap.adjoint (B w.im)) (g ∘ translateChart c) 0 := by
  have hS'c : Continuous fun w : ℂ ↦ -ContinuousLinearMap.adjoint (B w.im) :=
    ((LinearIsometryEquiv.continuous _).comp (hB.comp continuous_im)).neg
  have hgcloc : MemLpLoc q univ (g ∘ translateChart c) := by
    have h := (translateChart c).memLpLoc_comp_iff (p := q) (U := univ) (f := g)
      (μ := (volume : Measure ℂ))
    rw [(measurePreserving_translateChart c).map_eq, preimage_univ] at h
    exact h.2 hgloc
  have hpq : (⊤ : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ ≤ 1 := by
    simpa using ENNReal.inv_le_one.2 hq1
  refine (isWeakCRSolution_iff).2 ⟨hgcloc.mono_set (subset_univ _),
    (locallyIntegrable_zero).locallyIntegrableOn _, fun φ ↦
    ⟨integrable_inner_crFormalAdjoint_of_memLpLoc continuous_const.memLpLoc
      ((contDiff_const (n := 1)).continuous_fderiv one_ne_zero).memLpLoc hS'c.memLpLoc hpq
      (hgcloc.mono_set (subset_univ _)) φ, ?_⟩⟩
  have hφ := φ.contDiff
  -- The test function `φ`, read on the plane, is a compactly supported smooth map `ψ`.
  set ψ : ℝ × ℝ → V := (φ : ℂ → V) ∘ (translateChart c).symm
  have hψ : ContDiff ℝ 2 ψ := by
    have hs : ContDiff ℝ 2 (translateChart c).symm := by
      rw [funext (translateChart_symm_apply c)]
      exact equivRealProdCLM.symm.contDiff.comp (contDiff_id.sub contDiff_const)
    exact (hφ.of_le (by simp)).comp hs
  have hpt (w : ℂ) : ⟪crFormalAdjoint (fun _ ↦ ContinuousLinearMap.adjoint J₀)
      (fderiv ℝ fun _ : ℂ ↦ ContinuousLinearMap.adjoint J₀)
      (fun w ↦ -ContinuousLinearMap.adjoint (B w.im)) φ w, (g ∘ translateChart c) w⟫_ℝ =
      -⟪g (translateChart c w), firstOrderJetCoeff J₀ (B (translateChart c w).2)
        (jet ψ (translateChart c w))⟫_ℝ := by
    rw [jet_comp_translateChart_symm (hφ.of_le (by simp)),
      crFormalAdjoint_eq_neg_firstOrderJetCoeff, inner_neg_left, real_inner_comm]
    simp [translateChart_apply]
  simp only [hpt, Pi.zero_apply, inner_zero_right, integral_zero, integral_neg, neg_eq_zero]
  rw [(measurePreserving_translateChart c).integral_comp (translateChart c).measurableEmbedding
    (fun z ↦ ⟪g z, firstOrderJetCoeff J₀ (B z.2) (jet ψ z)⟫_ℝ)]
  exact hplane ψ hψ (φ.hasCompactSupport.comp_homeomorph _)

/-- **The uniform local estimate for the adjoint equation.** There is a constant `C` such that every
weak solution `ξ ∈ L^q_loc` of `∂s ξ + J₀ᵀ ∂t ξ - B_tᵀ ξ = 0` on `ℂ` satisfies
`‖ξ‖_{L²(U)} ≤ C ‖ξ‖_{Lᵠ(Ω)}` for `U = [-1, 1] × [0, 1]` and `Ω = (-2, 2) × (-1, 2)`. -/
private theorem exists_eLpNorm_two_le_of_isWeakCRSolution {J₀ : V →L[ℝ] V} (hJ₀ : J₀ * J₀ = -1)
    {B : ℝ → V →L[ℝ] V} (hB : Continuous B) (hBper : ∀ t, B (t + 1) = B t) {q : ℝ≥0}
    (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ ξ : ℂ → V, IsWeakCRSolution q ⊤ (fun _ ↦ ContinuousLinearMap.adjoint J₀)
        (fderiv ℝ fun _ : ℂ ↦ ContinuousLinearMap.adjoint J₀)
        (fun w ↦ -ContinuousLinearMap.adjoint (B w.im)) ξ 0 →
      eLpNorm ξ 2 (volume.restrict (Icc (-1) 1 ×ℂ Icc 0 1)) ≤
        C * eLpNorm ξ q (volume.restrict (Ioo (-2) 2 ×ℂ Ioo (-1) 2)) := by
  set Ω : TopologicalSpace.Opens ℂ := ⟨Ioo (-2) 2 ×ℂ Ioo (-1) 2, isOpen_Ioo.reProdIm isOpen_Ioo⟩
  have hUcl : closure (Icc (-1 : ℝ) 1 ×ℂ Icc 0 1) = Icc (-1) 1 ×ℂ Icc 0 1 :=
    (isClosed_Icc.reProdIm isClosed_Icc).closure_eq
  have hUΩ : closure (Icc (-1 : ℝ) 1 ×ℂ Icc 0 1) ⊆ Ω := fun w hw ↦ by
    simp only [hUcl, Ω, TopologicalSpace.Opens.coe_mk, mem_reProdIm, mem_Icc, mem_Ioo] at hw ⊢
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨K, hK⟩ := Function.Periodic.exists_forall_norm_le (f := B) (c := 1) hBper one_ne_zero hB
  set Mb : ℝ≥0 := ‖ContinuousLinearMap.adjoint J₀‖₊ + K.toNNReal
  have hJb : eLpNormWkp ⊤ Ω 1 (fun _ ↦ ContinuousLinearMap.adjoint J₀) ≤ Mb := by
    have hD : HasWeakFDerivOn volume (TopologicalSpace.Opens.interior (Ω : Set ℂ))
        (fun _ ↦ ContinuousLinearMap.adjoint J₀) 0 := by
      rw [TopologicalSpace.Opens.interior_coe, ← fderiv_const]
      exact contDiffOn_const.hasWeakFDerivOn_fderiv
    refine (eLpNormWkp_succ_le hD).trans ?_
    rw [eLpNormWkp_zero, eLpNorm_zero, add_zero, eLpNorm_exponent_top]
    · refine (eLpNormEssSup_le_of_ae_bound (C := ‖ContinuousLinearMap.adjoint J₀‖)
        (Eventually.of_forall fun _ ↦ le_rfl)).trans ?_
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _), ENNReal.coe_le_coe]
      exact le_self_add
    · exact continuous_const.aestronglyMeasurable
  have hSb : eLpNorm (fun w : ℂ ↦ -ContinuousLinearMap.adjoint (B w.im)) ⊤
      (volume.restrict (Ω : Set ℂ)) ≤ Mb := by
    rw [eLpNorm_exponent_top]
    · refine (eLpNormEssSup_le_of_ae_bound (C := K) (Eventually.of_forall fun w ↦ ?_)).trans ?_
      · simpa using hK w.im
      · rw [ENNReal.ofReal, ENNReal.coe_le_coe]
        exact le_add_self
    · exact ((LinearIsometryEquiv.continuous _).comp
        (hB.comp continuous_im)).neg.aestronglyMeasurable
  have hpq : (⊤ : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1 := by
    rw [ENNReal.inv_top, zero_add]
    exact ENNReal.inv_lt_one.2 (by exact_mod_cast hq)
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_one_le_of_isWeakCRSolution_of_le (V := V) (Ω := Ω)
    (p := ⊤) (q := q) (r := 2) (U := Icc (-1) 1 ×ℂ Icc 0 1) ENNReal.ofNat_lt_top hpq
    ENNReal.one_lt_two ENNReal.ofNat_ne_top le_top
    (by rw [hUcl]; exact isCompact_Icc.reProdIm isCompact_Icc) hUΩ Mb
  have hJJ : ∀ᵐ w ∂volume.restrict (Ω : Set ℂ), (fun _ : ℂ ↦ ContinuousLinearMap.adjoint J₀) w *
      (fun _ : ℂ ↦ ContinuousLinearMap.adjoint J₀) w = -1 :=
    Eventually.of_forall fun _ ↦ by
      rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.mul_def, hJ₀, map_neg, ContinuousLinearMap.adjoint_one]
  refine ⟨C, fun ξ hξ ↦ ?_⟩
  have := hC _ _ _ ξ 0 (hξ.mono le_top) (IsSobolevCRCoefficients.of_contDiffOn contDiffOn_const
    ((LinearIsometryEquiv.continuous _).comp (hB.comp continuous_im)).neg.continuousOn ⊤) hJJ
    hJb hSb memLpLoc_zero
  simpa [Ω] using eLpNorm_le_eLpNormWkp.trans this

/-- The exponent bookkeeping of a window estimate: if `X ≤ C Y` and `Yᵠ ≤ 3 W ≤ 3 N` with
`1 ≤ q ≤ 2`, then `X² ≤ C² (3 N)^((2 - q) / q) (3 W)`. -/
private theorem rpow_two_le_of_le_mul {X Y W N C : ℝ≥0∞} {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 2)
    (hXY : X ≤ C * Y) (hY : Y ^ q ≤ 3 * W) (hWN : W ≤ N) :
    X ^ (2 : ℝ) ≤ C ^ (2 : ℝ) * (3 * N) ^ ((2 - q) / q) * (3 * W) := by
  have he : 0 ≤ (2 - q) / q := div_nonneg (by linarith) hq.le
  have hsplit : Y ^ (2 : ℝ) = Y ^ q * (Y ^ q) ^ ((2 - q) / q) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ hq.le (mul_nonneg hq.le he)]
    congr 1
    field_simp
    ring
  calc X ^ (2 : ℝ) ≤ (C * Y) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hXY (by norm_num)
    _ = C ^ (2 : ℝ) * (Y ^ q * (Y ^ q) ^ ((2 - q) / q)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsplit]
    _ ≤ C ^ (2 : ℝ) * (3 * W * (3 * N) ^ ((2 - q) / q)) := by
      gcongr
      exact hY.trans (by gcongr)
    _ = C ^ (2 : ℝ) * (3 * N) ^ ((2 - q) / q) * (3 * W) := by ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **The window estimate.** If the translates of `g`, read on `ℂ`, satisfy the local estimate
`‖g ∘ translateChart c‖_{L²(U)} ≤ C ‖g ∘ translateChart c‖_{Lᵠ(Ω)}`, then `∫ ‖g‖²` over the window
`(c - 1, c + 1) × [0, 1]` is at most `C² (3 N)^((2 - q) / q)` times three times `∫ ‖g‖ᵠ` over the
window `(c - 2, c + 2) × [0, 1]`, where `N` is `∫ ‖g‖ᵠ` over the whole strip. -/
private theorem setLIntegral_Ioo_rpow_two_le {g : ℝ × ℝ → V} (hgm : StronglyMeasurable g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t)) {q : ℝ≥0} (hq : 1 < q) (hq2 : q ≤ 2) {C : ℝ≥0}
    (hC : ∀ c, eLpNorm (g ∘ translateChart c) 2 (volume.restrict (Icc (-1) 1 ×ℂ Icc 0 1)) ≤
      C * eLpNorm (g ∘ translateChart c) q (volume.restrict (Ioo (-2) 2 ×ℂ Ioo (-1) 2)))
    (c : ℝ) :
    ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖g z‖ₑ ^ (2 : ℝ) ≤
      (C : ℝ≥0∞) ^ (2 : ℝ) * (3 * ∫⁻ z, ‖g z‖ₑ ^ (q : ℝ) ∂stripMeasure) ^ ((2 - q) / q : ℝ) *
        (3 * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖g z‖ₑ ^ (q : ℝ)) := by
  borelize V
  have hgcm : AEStronglyMeasurable (g ∘ translateChart c) (volume : Measure ℂ) :=
    (hgm.comp_measurable (translateChart c).continuous.measurable).aestronglyMeasurable
  have hgcpt (w : ℂ) : (g ∘ translateChart c) w = g (w.re + c, w.im) := by
    simp [translateChart_apply]
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (f := g ∘ translateChart c)
    (μ := volume.restrict (Icc (-1) 1 ×ℂ Icc 0 1)) (p := 2) two_ne_zero hgcm.restrict
  have hq' := eLpNorm_nnreal_pow_eq_lintegral (f := g ∘ translateChart c)
    (μ := volume.restrict (Ioo (-2) 2 ×ℂ Ioo (-1) 2)) (zero_lt_one.trans hq).ne' hgcm.restrict
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, hgcpt] at h2 hq'
  refine (lintegral_mono_set (Set.prod_mono Ioo_subset_Icc_self le_rfl)).trans ?_
  rw [← setLIntegral_reProdIm_Icc_comp_add (fun z ↦ ‖g z‖ₑ ^ (2 : ℝ)) c, ← h2]
  refine rpow_two_le_of_le_mul (by positivity) (by exact_mod_cast hq2) (hC c) ?_
    (lintegral_mono_set (Set.prod_mono (subset_univ _) le_rfl))
  rw [hq']
  exact setLIntegral_reProdIm_Ioo_comp_add_le (g := fun z ↦ ‖g z‖ₑ ^ (q : ℝ))
    (fun s t ↦ by simp only [hgper]) c

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **Summing the window estimates.** If `∫ ‖g‖²` over every window `(c - 1, c + 1) × [0, 1]` is
at most `A` times three times `∫ ‖g‖ᵠ` over `(c - 2, c + 2) × [0, 1]`, with `A` finite and `∫ ‖g‖ᵠ`
finite over the strip, then `∫ ‖g‖²` is finite over the strip: integrating over the centre `c`
turns each window of radius `r` into `2 r` times the strip. -/
private theorem lintegral_rpow_two_ne_top_of_forall_window {g : ℝ × ℝ → V}
    (hgm : StronglyMeasurable g) {q : ℝ} {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hN : ∫⁻ z, ‖g z‖ₑ ^ q ∂stripMeasure ≠ ∞)
    (hwin : ∀ c, ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖g z‖ₑ ^ (2 : ℝ) ≤
      A * (3 * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖g z‖ₑ ^ q)) :
    ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂stripMeasure ≠ ∞ := by
  borelize V
  have h1 := lintegral_setLIntegral_Ioo_sub_add_prod (μ := volume)
    (hgm.measurable.eNorm.pow_const (2 : ℝ)) 1 (Icc 0 1)
  have h2 := lintegral_setLIntegral_Ioo_sub_add_prod (μ := volume)
    (hgm.measurable.eNorm.pow_const q) 2 (Icc 0 1)
  rw [mul_one, ENNReal.ofReal_ofNat] at h1
  rw [show (2 : ℝ) * 2 = 4 by norm_num, ENNReal.ofReal_ofNat] at h2
  have hint : 2 * ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂stripMeasure ≤
      A * (3 * (4 * ∫⁻ z, ‖g z‖ₑ ^ q ∂stripMeasure)) :=
    calc 2 * ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂stripMeasure
        = ∫⁻ c, ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖g z‖ₑ ^ (2 : ℝ) := h1.symm
      _ ≤ ∫⁻ c, A * (3 * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖g z‖ₑ ^ q) :=
        lintegral_mono hwin
      _ = A * (3 * (4 * ∫⁻ z, ‖g z‖ₑ ^ q ∂stripMeasure)) := by
        rw [lintegral_const_mul' _ _ hA, lintegral_const_mul' _ _ (by norm_num), h2]
  intro htop
  rw [htop, ENNReal.mul_top two_ne_zero] at hint
  exact ENNReal.mul_ne_top hA (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (by norm_num) hN)) (top_le_iff.1 hint)

/-- **`Lᵠ` annihilators of a first-order operator on the cylinder are square integrable.** Let
`J₀` be a linear map of a finite-dimensional real inner product space `V` with `J₀² = -1`, and
`B_t` a continuous loop of linear maps of `V` of period one. If `η ∈ Lᵠ` on the strip, for some
`1 < q ≤ 2`, satisfies `∫ ⟪η, D ξ⟫ = 0` over the strip for every test section `ξ` of the cylinder,
where `D ξ = ∂s ξ + J₀ ∂t ξ + B_t ξ`, then `η` is square integrable on the strip. -/
theorem memLp_two_of_forall_integral_inner_firstOrderJetCoeff_eq_zero {J₀ : V →L[ℝ] V}
    (hJ₀ : J₀ * J₀ = -1) {B : ℝ → V →L[ℝ] V} (hB : Continuous B)
    (hBper : ∀ t, B (t + 1) = B t) {q : ℝ≥0} (hq : 1 < q) (hq2 : q ≤ 2) {η : ℝ × ℝ → V}
    (hη : MemLp η q stripMeasure)
    (h : ∀ ξ ∈ testSection V,
      ∫ z, ⟪η z, firstOrderJetCoeff J₀ (B z.2) (jet ξ z)⟫_ℝ ∂stripMeasure = 0) :
    MemLp η 2 stripMeasure := by
  borelize V
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  -- A strongly measurable representative `g` of `η` of period one in `t`.
  obtain ⟨g, hgm, hgper, hgη⟩ := exists_stronglyMeasurable_periodic_ae_eq (hη.toLp η)
  have hgη' : g =ᵐ[stripMeasure] η := hgη.trans hη.coeFn_toLp
  have hgq : MemLp g q stripMeasure := hη.ae_eq hgη'.symm
  have hgloc : MemLpLoc q univ g := memLpLoc_univ_of_periodic hgm hgper hq.le hgq
  have hMc : Continuous fun z : ℝ × ℝ ↦ firstOrderJetCoeff J₀ (B z.2) := by
    have hM : (fun z : ℝ × ℝ ↦ firstOrderJetCoeff J₀ (B z.2)) = fun z ↦
        firstOrderJetCoeff J₀ 0 + (B z.2).comp (ContinuousLinearMap.fst ℝ V (V × V)) :=
      funext fun z ↦ ContinuousLinearMap.ext fun v ↦ by simp [firstOrderJetCoeff_apply]
    rw [hM]
    exact continuous_const.add ((hB.comp continuous_snd).clm_comp continuous_const)
  -- Each translate of `g`, read on `ℂ`, solves the adjoint equation, so the local estimate holds.
  have hweak := isWeakCRSolution_comp_translateChart hB (by exact_mod_cast hq.le) hgloc
    fun ξ hξ hξc ↦ integral_inner_jet_eq_zero_of_forall_testSection hMc
      (fun s t ↦ by simp [hBper])
      (locallyIntegrableOn_univ.1 (hgloc.locallyIntegrableOn (by exact_mod_cast hq.le)
        isOpen_univ.isLocallyClosed)) hgper
      (fun P hP ↦ (integral_congr_ae (hgη'.mono fun z hz ↦ by rw [hz])).trans (h P hP)) hξ hξc
  obtain ⟨C, hC⟩ := exists_eLpNorm_two_le_of_isWeakCRSolution hJ₀ hB hBper hq
  have hN : ∫⁻ z, ‖g z‖ₑ ^ (q : ℝ) ∂stripMeasure ≠ ∞ := by
    rw [← eLpNorm_nnreal_pow_eq_lintegral hq0 hgm.aestronglyMeasurable]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hgq.eLpNorm_ne_top
  have hfin := lintegral_rpow_two_ne_top_of_forall_window hgm (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by
      have : (q : ℝ) ≤ 2 := by exact_mod_cast hq2
      linarith) (by positivity)) (ENNReal.mul_ne_top (by norm_num) hN))) hN
    (setLIntegral_Ioo_rpow_two_le hgm hgper hq hq2 fun c ↦ hC _ (hweak c))
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := stripMeasure) (p := 2) two_ne_zero
    hgm.aestronglyMeasurable
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h2
  refine (memLp_iff.2 (lt_top_iff_ne_top.2 fun htop ↦ hfin ?_)).ae_eq hgη'
  rw [← h2, htop, ENNReal.top_rpow_of_pos (by norm_num)]

end TauCeti.CylinderSobolev
