/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Analysis.PDE.FundamentalSolution.Divergence.Bogovskii.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Pseudodifferential.FourierSchur
import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# `L² → H¹` derivative estimate for Bogovskii's field

For a smooth compactly supported weight `w` on `ℝᵈ` and a bounded set `s`, this file proves that
there is a constant `C ≥ 0` such that

`‖D(B_w f)‖₂ ≤ C ‖f‖₂`

for every smooth function `f` with `tsupport f ⊆ s`, where `B_w f = TauCeti.bogovskiiField w f`
(`TauCeti.exists_eLpNorm_fderiv_bogovskiiField_le`).

The proof starts from the near-field decomposition `B_w f = A_{f, w} - A_{w, f}`
(`TauCeti.bogovskiiField_eq_sub_bogovskiiNearField`). The first term `A_{f, w}` has a bounded
derivative kernel on bounded sets and is controlled by Cauchy–Schwarz. After shifting `s = 1 + t`
(`t ∈ [0, 1]`) and applying Fourier inversion to `f`, each coordinate of the second term
`A_{w, f}` is a combination of Kohn–Nirenberg quantizations of coefficients of order `-1` formed
by integrating `t ↦ (1 + t)^(d - 1) e^{i t ⟪x, ξ⟫} Φ(t ξ)` over `[0, 1]` for Schwartz maps `Φ`.
The elementary identity `∫₀¹ (1 + t r)⁻² dt = (1 + r)⁻¹` bounds all spatial derivatives of these
coefficients by `D_α ⟨ξ⟩⁻¹`. Localizing with a smooth cutoff equal to `1` near `s` and applying
the weighted Fourier–Schur estimate
(`TauCeti.exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_le_of_norm_mixedDeriv_le`)
controls the first derivatives in `L²`.

## Main results

* `TauCeti.exists_eLpNorm_fderiv_bogovskiiField_le`: for smooth compactly supported `w` and bounded
  `s`, `‖D(B_w f)‖₂ ≤ C ‖f‖₂` for all smooth `f` with `tsupport f ⊆ s`.

## References

* M. E. Bogovskii, *Solution of the first boundary value problem for the equation of continuity
  of an incompressible medium*, Dokl. Akad. Nauk SSSR 248 (1979), 1037–1040.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer (2011), Lemma III.3.1.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer (2021), Lemma 53.9, p. 409.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module SchwartzMap Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv Real
  RealInnerProductSpace Topology

namespace TauCeti

/-! ### Elementary integral and bracket bounds -/

private theorem integral_one_div_one_add_mul_sq {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in (0 : ℝ)..1, 1 / (1 + t * r) ^ 2 = (1 + r)⁻¹ := by
  have hpos : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < 1 + t * r := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht; nlinarith [ht.1]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t / (1 + t * r)) (1 / (1 + t * r) ^ 2) t := fun t ht ↦ by
    have hp : 1 + t * r ≠ 0 := (hpos t ht).ne'
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + t * r) r t := by
      simpa using ((hasDerivAt_id t).mul_const r).const_add 1
    exact ((hasDerivAt_id t).div hden hp).congr_deriv (by simp only [id_eq]; ring)
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (1 + t * r) ^ 2) (uIcc (0 : ℝ) 1) :=
    continuousOn_const.div
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2).continuousOn
      fun t ht ↦ pow_ne_zero _ (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [zero_div, sub_zero, one_mul, one_div]

private theorem inv_one_add_norm_le_rpow_weight {d : ℕ} (ξ : CoordinateSpace d) :
    (1 + ‖ξ‖)⁻¹ ≤ (1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
  have hsq : 1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
  have h1 : (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ 1 + ‖ξ‖ := by
    calc (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2)
        ≤ ((1 + ‖ξ‖) ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hsq (by positivity)
      _ = 1 + ‖ξ‖ := by
          rw [← Real.rpow_natCast (1 + ‖ξ‖) 2, ← Real.rpow_mul (by positivity)]; norm_num
  calc (1 + ‖ξ‖)⁻¹
      ≤ ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) h1
    _ = (1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_neg (by positivity), neg_div]

private theorem isFiniteMeasure_comap_subtype {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} (hs : MeasurableSet s) (hfin : μ s < ⊤) :
    IsFiniteMeasure (Measure.comap (Subtype.val : s → E) μ) :=
  ⟨by rw [Measure.comap_apply _ Subtype.val_injective
        (fun t ht ↦ (MeasurableEmbedding.subtypeVal hs).measurableSet_image.mpr ht)
        _ MeasurableSet.univ, Subtype.coe_image_univ]
      exact hfin⟩

/-! ### Phase-modulated Schwartz coefficients of order `-1` -/

private def phaseKernel {d : ℕ} (Φ : 𝓢(CoordinateSpace d, ℂ)) (t : ℝ)
    (p : CoordinateSpace d × CoordinateSpace d) : ℂ :=
  Complex.exp (Complex.I * (t * ⟪p.1, p.2⟫_ℝ)) * Φ (t • p.2)

private theorem contDiff_phaseKernel {d : ℕ} (Φ : 𝓢(CoordinateSpace d, ℂ)) :
    ContDiff ℝ ∞ fun q : (CoordinateSpace d × CoordinateSpace d) × ℝ ↦ phaseKernel Φ q.2 q.1 := by
  unfold phaseKernel
  have hinner : ContDiff ℝ ∞ fun q : (CoordinateSpace d × CoordinateSpace d) × ℝ ↦
      ⟪q.1.1, q.1.2⟫_ℝ := (contDiff_fst.comp contDiff_fst).inner ℝ (contDiff_snd.comp contDiff_fst)
  have hexp : ContDiff ℝ ∞ fun q : (CoordinateSpace d × CoordinateSpace d) × ℝ ↦
      Complex.exp (Complex.I * (q.2 * ⟪q.1.1, q.1.2⟫_ℝ)) :=
    Complex.contDiff_exp.comp (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (Complex.ofRealCLM.contDiff.comp hinner)))
  exact hexp.mul ((Φ.smooth ⊤).comp (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))

private def mulCoordI {d : ℕ} (j : Fin d) (Φ : 𝓢(CoordinateSpace d, ℂ)) :
    𝓢(CoordinateSpace d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun η : CoordinateSpace d ↦ Complex.I * (η j : ℂ)) Φ

private theorem mulCoordI_apply {d : ℕ} (j : Fin d) (Φ : 𝓢(CoordinateSpace d, ℂ))
    (η : CoordinateSpace d) : mulCoordI j Φ η = Complex.I * (η j : ℂ) * Φ η := by
  let L : CoordinateSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j))
  have htemp : Function.HasTemperateGrowth
      (fun ζ : CoordinateSpace d ↦ Complex.I * (ζ j : ℂ)) := L.hasTemperateGrowth
  rw [mulCoordI, SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul]

private theorem hasFDerivAt_phaseKernel_fst {d : ℕ}
    (Φ : 𝓢(CoordinateSpace d, ℂ)) (t : ℝ) (x ξ : CoordinateSpace d) :
    HasFDerivAt (fun y : CoordinateSpace d ↦ phaseKernel Φ t (y, ξ))
      (Φ (t • ξ) • (Complex.exp (Complex.I * (t * ⟪x, ξ⟫_ℝ)) •
        (Complex.I • (t • (Complex.ofRealCLM.comp (innerSL ℝ ξ)))))) x := by
  have h1 : HasFDerivAt (fun y : CoordinateSpace d ↦ ⟪y, ξ⟫_ℝ) (innerSL ℝ ξ) x := by
    simpa [real_inner_comm] using (innerSL ℝ ξ).hasFDerivAt (x := x)
  have hlin : HasFDerivAt (fun y : CoordinateSpace d ↦ (Complex.I * (t * ⟪y, ξ⟫_ℝ) : ℂ))
      (Complex.I • (t • (Complex.ofRealCLM.comp (innerSL ℝ ξ)))) x :=
    (((Complex.ofRealCLM.hasFDerivAt.comp x h1).const_mul (t : ℂ)).const_mul
      Complex.I).congr_fderiv (by ext v; simp [Complex.real_smul])
  exact hlin.cexp.mul_const (Φ (t • ξ))

private theorem coordinateDeriv_singleton_phaseKernel_fst {d : ℕ}
    (Φ : 𝓢(CoordinateSpace d, ℂ)) (j : Fin d) (t : ℝ) (x ξ : CoordinateSpace d) :
    coordinateDeriv [j] (fun y ↦ phaseKernel Φ t (y, ξ)) x =
      phaseKernel (mulCoordI j Φ) t (x, ξ) := by
  rw [coordinateDeriv_singleton, (hasFDerivAt_phaseKernel_fst Φ t x ξ).fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
    phaseKernel, mulCoordI_apply, smul_eq_mul, PiLp.smul_apply,
    Complex.ofReal_mul, Complex.real_smul, Complex.ofReal_one]
  ring

private theorem exists_coordinateDeriv_phaseKernel_fst {d : ℕ}
    (Φ : 𝓢(CoordinateSpace d, ℂ)) (α : List (Fin d)) :
    ∃ Φ' : 𝓢(CoordinateSpace d, ℂ), ∀ (t : ℝ) (x ξ : CoordinateSpace d),
      coordinateDeriv α (fun y ↦ phaseKernel Φ t (y, ξ)) x = phaseKernel Φ' t (x, ξ) := by
  induction α using List.reverseRecOn generalizing Φ with
  | nil => exact ⟨Φ, fun _ _ _ ↦ by simp [coordinateDeriv_nil]⟩
  | append_singleton α j ih =>
    obtain ⟨Φ', hΦ'⟩ := ih (mulCoordI j Φ)
    exact ⟨Φ', fun t x ξ ↦ by
      rw [coordinateDeriv_append,
        funext fun y ↦ coordinateDeriv_singleton_phaseKernel_fst Φ j t y ξ,
        hΦ']⟩

private def bogovskiiCoeff {d : ℕ} (g : ℝ → ℝ) (Φ : 𝓢(CoordinateSpace d, ℂ))
    (p : CoordinateSpace d × CoordinateSpace d) : ℂ →L[ℂ] ℂ :=
  (∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t p) • ContinuousLinearMap.id ℂ ℂ

private theorem contDiff_integral_phaseKernel {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (Φ : 𝓢(CoordinateSpace d, ℂ)) :
    ContDiff ℝ ∞ fun p : CoordinateSpace d × CoordinateSpace d ↦
      ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t p := by
  let ν : Measure (Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_comap_subtype measurableSet_Icc isCompact_Icc.measure_lt_top
  have heq : (fun p ↦ ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t p) =
      fun p ↦ ∫ t : Icc (0 : ℝ) 1, g t.val • phaseKernel Φ t.val p ∂ν := funext fun p ↦ by
    rw [setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ (Complex.real_smul ..).symm]
    exact (integral_subtype_comap measurableSet_Icc (fun t ↦ g t • phaseKernel Φ t p)).symm
  rw [heq]
  exact contDiffOn_univ.1 <| contDiffOn_integral_smul_of_contDiffOn (μ := ν)
    ((hg.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    continuous_subtypeVal isOpen_univ (contDiff_phaseKernel Φ).contDiffOn fun _ _ _ ↦ trivial

private theorem coordinateDeriv_singleton_integral_phaseKernel {d : ℕ} {g : ℝ → ℝ}
    (hg : Continuous g) (Φ : 𝓢(CoordinateSpace d, ℂ)) (j : Fin d) (y ξ : CoordinateSpace d) :
    coordinateDeriv [j] (fun z ↦ ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t (z, ξ)) y =
      ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel (mulCoordI j Φ) t (y, ξ) := by
  let ν : Measure (Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_comap_subtype measurableSet_Icc isCompact_Icc.measure_lt_top
  have heq : (fun z ↦ ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t (z, ξ)) =
      fun z ↦ ∫ t : Icc (0 : ℝ) 1, g t.val • phaseKernel Φ t.val (z, ξ) ∂ν := funext fun z ↦ by
    rw [setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ (Complex.real_smul ..).symm]
    exact (integral_subtype_comap measurableSet_Icc (fun t ↦ g t • phaseKernel Φ t (z, ξ))).symm
  have hF : ContDiff ℝ 1 fun q : CoordinateSpace d × ℝ ↦ phaseKernel Φ q.2 (q.1, ξ) :=
    ((contDiff_phaseKernel Φ).comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).of_le (by simp)
  have hgi : Integrable (fun t : Icc (0 : ℝ) 1 ↦ g t.val) ν :=
    (hg.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd := hasFDerivAt_integral_smul_of_contDiffOn (μ := ν) hgi
    continuous_subtypeVal isOpen_univ hF.contDiffOn (x₀ := y) fun _ ↦ trivial
  have hcf : Continuous fun t : Icc (0 : ℝ) 1 ↦
      fderiv ℝ (fun z ↦ phaseKernel Φ t.val (z, ξ)) y := by
    simp_rw [(fun t : ℝ ↦ (hasFDerivAt_phaseKernel_fst Φ t y ξ).fderiv)]
    have hΦc : Continuous fun t : Icc (0 : ℝ) 1 ↦ Φ (t.val • ξ) :=
      Φ.continuous.comp (continuous_subtypeVal.smul continuous_const)
    have hexpc : Continuous fun t : Icc (0 : ℝ) 1 ↦
        Complex.exp (Complex.I * (t.val * ⟪y, ξ⟫_ℝ)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const))
    have hc_lin : Continuous fun t : Icc (0 : ℝ) 1 ↦
        Complex.I • (t.val • (Complex.ofRealCLM.comp (innerSL ℝ ξ) : CoordinateSpace d →L[ℝ] ℂ)) :=
      (continuous_subtypeVal.smul continuous_const).const_smul Complex.I
    exact hΦc.smul (hexpc.smul hc_lin)
  have hint : Integrable (fun t : Icc (0 : ℝ) 1 ↦
      g t.val • fderiv ℝ (fun z ↦ phaseKernel Φ t.val (z, ξ)) y) ν :=
    ((hg.comp continuous_subtypeVal).smul hcf)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [coordinateDeriv_singleton, heq, hd.fderiv, ContinuousLinearMap.integral_apply hint]
  trans ∫ t : Icc (0 : ℝ) 1,
      (fun r : ℝ ↦ g r • fderiv ℝ (fun z ↦ phaseKernel Φ r (z, ξ)) y
        (EuclideanSpace.single j 1)) t.val ∂ν
  · exact integral_congr_ae (.of_forall fun _ ↦ rfl)
  rw [integral_subtype_comap (μ := volume) measurableSet_Icc
    (fun r : ℝ ↦ g r • fderiv ℝ (fun z ↦ phaseKernel Φ r (z, ξ)) y
      (EuclideanSpace.single j 1))]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
    rw [Complex.real_smul, ← coordinateDeriv_singleton,
      coordinateDeriv_singleton_phaseKernel_fst]

private theorem coordinateDeriv_integral_phaseKernel {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (Φ : 𝓢(CoordinateSpace d, ℂ)) (α : List (Fin d)) (x ξ : CoordinateSpace d) :
    coordinateDeriv α (fun y ↦ ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t (y, ξ)) x =
      ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * coordinateDeriv α (fun y ↦ phaseKernel Φ t (y, ξ)) x := by
  induction α using List.reverseRecOn generalizing Φ x with
  | nil => simp [coordinateDeriv_nil]
  | append_singleton α j ih =>
    rw [coordinateDeriv_append,
      show coordinateDeriv [j]
          (fun z ↦ ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t (z, ξ)) = _
        from funext fun y ↦ coordinateDeriv_singleton_integral_phaseKernel hg Φ j y ξ, ih]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
      rw [coordinateDeriv_append,
        funext fun z ↦ coordinateDeriv_singleton_phaseKernel_fst Φ j t z ξ]

private theorem norm_integral_phaseKernel_le {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (Φ' : 𝓢(CoordinateSpace d, ℂ)) {G C : ℝ} (hG : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ G)
    (hC : ∀ z, (1 + ‖z‖ ^ 2) ^ ((2 : ℝ) / 2) * ‖Φ' z‖ ≤ C)
    (hG0 : 0 ≤ G) (hC0 : 0 ≤ C) (x ξ : CoordinateSpace d) :
    ‖∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ' t (x, ξ)‖ ≤
      G * (2 * C) * (1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(g t : ℂ) * phaseKernel Φ' t (x, ξ)‖ ≤ G * (2 * C) * (1 / (1 + t * ‖ξ‖) ^ 2) := fun t ht ↦ by
    rw [phaseKernel, norm_mul, norm_mul, Complex.norm_real, ← Complex.ofReal_mul,
      Complex.norm_exp_I_mul_ofReal, one_mul]
    have hsq : (1 + t * ‖ξ‖) ^ 2 ≤ 2 * (1 + ‖t • ξ‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [sq_nonneg (1 - t * ‖ξ‖)]
    have hpos : 0 < (1 + t * ‖ξ‖) ^ 2 := by
      have : 0 ≤ t * ‖ξ‖ := mul_nonneg ht.1 (norm_nonneg ξ); positivity
    have hΦb : ‖Φ' (t • ξ)‖ ≤ 2 * C * (1 / (1 + t * ‖ξ‖) ^ 2) := by
      rw [one_div, mul_comm (2 * C), ← div_eq_inv_mul, le_div_iff₀' hpos]
      exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa using hC (t • ξ)) (by positivity))
    exact (mul_le_mul (hG t ht) hΦb (norm_nonneg _) hG0).trans_eq (by ring)
  have hcont_t : ContinuousOn (fun t : ℝ ↦ ‖(g t : ℂ) * phaseKernel Φ' t (x, ξ)‖) (Icc 0 1) :=
    ((Complex.continuous_ofReal.comp hg).mul
      ((contDiff_phaseKernel Φ').continuous.comp
        (continuous_const.prodMk continuous_id))).norm.continuousOn
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ G * (2 * C) * (1 / (1 + t * ‖ξ‖) ^ 2)) (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_const.div
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2).continuousOn
      fun t ht ↦ pow_ne_zero _ (by nlinarith [ht.1, norm_nonneg ξ]))
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on (hcont_t.integrableOn_compact isCompact_Icc)
      (hcont_rhs.integrableOn_compact isCompact_Icc) measurableSet_Icc hpt).trans ?_)
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_one_div_one_add_mul_sq (norm_nonneg ξ)]
  exact mul_le_mul_of_nonneg_left (inv_one_add_norm_le_rpow_weight ξ) (by positivity)

private theorem exists_norm_mixedDeriv_bogovskiiCoeff_le {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (Φ : 𝓢(CoordinateSpace d, ℂ)) (α : List (Fin d)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ξ : CoordinateSpace d,
      ‖mixedDeriv α [] (bogovskiiCoeff g Φ) x ξ‖ ≤ D * (1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨Φ', hΦ'⟩ := exists_coordinateDeriv_phaseKernel_fst Φ α
  obtain ⟨C, hC⟩ := Φ'.exists_one_add_norm_sq_rpow_mul_norm_le 2
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max G 0 * (2 * max C 0), by positivity, fun x ξ ↦ ?_⟩
  let L : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
    simp [L, norm_smul]
  have h1 := L.norm_mixedDeriv_comp_left_le (contDiff_integral_phaseKernel hg Φ) α [] x ξ
  have hcomp : L ∘ (fun p ↦ ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t p) =
      bogovskiiCoeff g Φ := funext fun p ↦ by ext; simp [L, bogovskiiCoeff]
  rw [hcomp] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans ?_)
  simp only [one_mul, mixedDeriv_def, coordinateDeriv_nil]
  rw [coordinateDeriv_integral_phaseKernel hg Φ α x ξ,
    show (fun t : ℝ ↦ (g t : ℂ) * coordinateDeriv α (fun y ↦ phaseKernel Φ t (y, ξ)) x) =
      fun t : ℝ ↦ (g t : ℂ) * phaseKernel Φ' t (x, ξ) from funext fun t ↦ by rw [hΦ' t x ξ]]
  exact norm_integral_phaseKernel_le hg Φ' (fun t ht ↦ (hG t ht).trans (le_max_left _ _))
    (fun z ↦ (hC z).trans (le_max_left _ _)) (le_max_right _ _) (le_max_right _ _) x ξ

/-! ### Quantization identity -/

private theorem fourierChar_phase_eq {d : ℕ} (x ζ y : CoordinateSpace d) (t : ℝ) :
    (𝐞 ⟪ζ, x + t • (x - y)⟫_ℝ : ℂ) =
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (𝐞 (t * ⟪ζ, x⟫_ℝ) : ℂ) * (𝐞 (-⟪y, t • ζ⟫_ℝ) : ℂ) := by
  have harg : ⟪ζ, x + t • (x - y)⟫_ℝ = ⟪ζ, x⟫_ℝ + t * ⟪ζ, x⟫_ℝ + -⟪y, t • ζ⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_comm y ζ]; ring
  simp only [Real.fourierChar_apply, ← Complex.exp_add]
  congr 1; push_cast [harg]; ring

private theorem integral_fourier_phase_mul_eq {d : ℕ}
    (h u : 𝓢(CoordinateSpace d, ℂ)) (x : CoordinateSpace d) (t : ℝ) :
    ∫ ζ, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((𝐞 (t * ⟪ζ, x⟫_ℝ) : ℂ) *
        (∫ y, (𝐞 (-⟪y, t • ζ⟫_ℝ) : ℂ) * h y) * 𝓕 u ζ) =
      ∫ y, h y * u (x + t • (x - y)) := by
  have hinner : ∀ ζ : CoordinateSpace d,
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((𝐞 (t * ⟪ζ, x⟫_ℝ) : ℂ) *
          (∫ y, (𝐞 (-⟪y, t • ζ⟫_ℝ) : ℂ) * h y) * 𝓕 u ζ) =
        ∫ y, h y * ((𝐞 ⟪ζ, x + t • (x - y)⟫_ℝ : ℂ) * 𝓕 u ζ) := fun ζ ↦ by
    rw [mul_assoc ((𝐞 (t * ⟪ζ, x⟫_ℝ) : ℂ)), ← integral_mul_const, ← integral_const_mul,
      ← integral_const_mul]
    exact congrArg (fun f : CoordinateSpace d → ℂ ↦ ∫ y, f y)
      (funext fun y ↦ by rw [fourierChar_phase_eq x ζ y t]; ring)
  rw [show (fun ζ : CoordinateSpace d ↦ _) = _ from funext hinner]
  have hmeas : AEStronglyMeasurable (fun p : CoordinateSpace d × CoordinateSpace d ↦
      h p.2 * ((𝐞 ⟪p.1, x + t • (x - p.2)⟫_ℝ : ℂ) * 𝓕 u p.1)) (volume.prod volume) := by
    have harg_c : Continuous fun p : CoordinateSpace d × CoordinateSpace d ↦
        2 * π * ⟪p.1, x + t • (x - p.2)⟫_ℝ :=
      continuous_const.mul (continuous_fst.inner (continuous_const.add
        ((continuous_const.sub continuous_snd).const_smul t)))
    have hchar : Continuous fun p : CoordinateSpace d × CoordinateSpace d ↦
        (𝐞 ⟪p.1, x + t • (x - p.2)⟫_ℝ : ℂ) := by
      simp_rw [Real.fourierChar_apply]
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp harg_c).mul
          (continuous_const : Continuous fun _ ↦ Complex.I))
    exact ((h.continuous.comp continuous_snd).mul
      (hchar.mul ((𝓕 u).continuous.comp continuous_fst))).aestronglyMeasurable
  have hint : Integrable (fun p : CoordinateSpace d × CoordinateSpace d ↦
      h p.2 * ((𝐞 ⟪p.1, x + t • (x - p.2)⟫_ℝ : ℂ) * 𝓕 u p.1)) (volume.prod volume) :=
    ((((𝓕 u : 𝓢(CoordinateSpace d, ℂ)).integrable
        (μ := (volume : Measure (CoordinateSpace d)))).norm).mul_prod
      (h.integrable (μ := (volume : Measure (CoordinateSpace d)))).norm).mono hmeas
      (.of_forall fun p ↦ by
      rw [norm_mul, norm_mul, Circle.norm_coe, one_mul,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm])
  have hint' : Integrable (Function.uncurry fun ζ y : CoordinateSpace d ↦
      h y * ((𝐞 ⟪ζ, x + t • (x - y)⟫_ℝ : ℂ) * 𝓕 u ζ)) (volume.prod volume) := hint
  rw [integral_integral_swap (μ := (volume : Measure (CoordinateSpace d)))
    (ν := (volume : Measure (CoordinateSpace d))) hint']
  refine congrArg (fun f : CoordinateSpace d → ℂ ↦ ∫ y, f y) (funext fun y ↦ ?_)
  rw [integral_const_mul]
  have hinv := congrArg (fun f : 𝓢(CoordinateSpace d, ℂ) ↦ f (x + t • (x - y)))
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(CoordinateSpace d, ℂ)) u)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
  exact congrArg (h y * ·) (by simpa only [Circle.smul_def, smul_eq_mul] using hinv)

private theorem continuous_fourier_phase_inner {d : ℕ} (h : 𝓢(CoordinateSpace d, ℂ)) :
    Continuous fun p : CoordinateSpace d × ℝ ↦ ∫ y, (𝐞 (-⟪y, p.2 • p.1⟫_ℝ) : ℂ) * h y := by
  let Φ : 𝓢(CoordinateSpace d, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π)⁻¹ (by positivity))) (𝓕 h)
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have heq : (fun p : CoordinateSpace d × ℝ ↦ ∫ y, (𝐞 (-⟪y, p.2 • p.1⟫_ℝ) : ℂ) * h y) =
      fun p ↦ Φ (p.2 • ((2 * π) • p.1)) := funext fun p ↦ by
    have harg : (2 * π)⁻¹ • (p.2 • ((2 * π) • p.1)) = p.2 • p.1 := by
      rw [smul_smul, smul_smul]; congr 1; field_simp [hpi]
    change _ = 𝓕 h ((2 * π)⁻¹ • (p.2 • ((2 * π) • p.1)))
    rw [harg, SchwartzMap.fourier_coe, Real.fourier_eq]; rfl
  rw [heq]; exact Φ.continuous.comp (continuous_snd.smul (continuous_fst.const_smul (2 * π)))

private theorem integrable_fourier_phase_prod {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (h u : 𝓢(CoordinateSpace d, ℂ)) (x : CoordinateSpace d) :
    Integrable (fun p : CoordinateSpace d × ℝ ↦ (g p.2 : ℂ) *
        ((𝐞 ⟪p.1, x⟫_ℝ : ℂ) * ((𝐞 (p.2 * ⟪p.1, x⟫_ℝ) : ℂ) *
          (∫ y, (𝐞 (-⟪y, p.2 • p.1⟫_ℝ) : ℂ) * h y) * 𝓕 u p.1)))
      (volume.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hdom : Integrable (fun p : CoordinateSpace d × ℝ ↦ max G 0 * (∫ y, ‖h y‖) * ‖𝓕 u p.1‖)
      (volume.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    ((((𝓕 u : 𝓢(CoordinateSpace d, ℂ)).integrable
        (μ := (volume : Measure (CoordinateSpace d)))).norm.mul_prod
      (integrable_const (μ := volume.restrict (Icc (0 : ℝ) 1)) (1 : ℝ))).const_mul
        (max G 0 * ∫ y, ‖h y‖)).congr (.of_forall fun _ ↦ by simp only [mul_one])
  have hcont : Continuous fun p : CoordinateSpace d × ℝ ↦ (g p.2 : ℂ) *
      ((𝐞 ⟪p.1, x⟫_ℝ : ℂ) * ((𝐞 (p.2 * ⟪p.1, x⟫_ℝ) : ℂ) *
        (∫ y, (𝐞 (-⟪y, p.2 • p.1⟫_ℝ) : ℂ) * h y) * 𝓕 u p.1)) :=
    (Complex.continuous_ofReal.comp (hg.comp continuous_snd)).mul
      ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
          (continuous_fst.inner continuous_const))).mul
        (((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
          (continuous_snd.mul (continuous_fst.inner continuous_const)))).mul
            (continuous_fourier_phase_inner h)).mul ((𝓕 u).continuous.comp continuous_fst)))
  refine hdom.mono hcont.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)]
    with p ht
  have hh : ‖∫ y, (𝐞 (-⟪y, p.2 • p.1⟫_ℝ) : ℂ) * h y‖ ≤ ∫ y, ‖h y‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun _ ↦ by simp))
  simp only [norm_mul, Complex.norm_real, Circle.norm_coe, one_mul,
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (le_max_right G 0)]
  exact (mul_le_mul ((hG p.2 ht).trans (le_max_left _ _))
    (mul_le_mul_of_nonneg_right hh (norm_nonneg ((𝓕 u : 𝓢(CoordinateSpace d, ℂ)) p.1)))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)).trans_eq (by ring)

private theorem quantizeSchwartzValue_bogovskiiCoeff {d : ℕ}
    (g : ℝ → ℝ) (hg : Continuous g) (h u : 𝓢(CoordinateSpace d, ℂ)) (x : CoordinateSpace d) :
    let Φ : 𝓢(CoordinateSpace d, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π)⁻¹ (by positivity))) (𝓕 h)
    quantizeSchwartzValue (bogovskiiCoeff g Φ) u x =
      ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * ∫ y, h y * u (x + t • (x - y)) := by
  intro Φ
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hfeq : ∀ (t : ℝ) (ζ : CoordinateSpace d),
      phaseKernel Φ t (x, (2 * π) • ζ) =
        (𝐞 (t * ⟪ζ, x⟫_ℝ) : ℂ) * ∫ y, (𝐞 (-⟪y, t • ζ⟫_ℝ) : ℂ) * h y := fun t ζ ↦ by
    have hphase : Complex.exp (Complex.I * (t * ⟪x, (2 * π) • ζ⟫_ℝ)) = (𝐞 (t * ⟪ζ, x⟫_ℝ) : ℂ) := by
      rw [Real.fourierChar_apply, real_inner_smul_right, real_inner_comm x ζ]
      congr 1; push_cast; ring
    have harg : (2 * π)⁻¹ • (t • ((2 * π) • ζ)) = t • ζ := by
      rw [smul_smul, smul_smul]; congr 1; field_simp [hpi]
    rw [phaseKernel, hphase]; congr 1
    change 𝓕 h ((2 * π)⁻¹ • (t • ((2 * π) • ζ))) = _
    rw [harg, SchwartzMap.fourier_coe, Real.fourier_eq]; rfl
  rw [quantizeSchwartzValue_def]
  change ∫ ζ, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
      ((∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t (x, (2 * π) • ζ)) * 𝓕 u ζ) = _
  have hpull : ∀ ζ : CoordinateSpace d,
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
        ((∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t (x, (2 * π) • ζ)) * 𝓕 u ζ) =
      ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) *
        ((𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
          ((𝐞 (t * ⟪ζ, x⟫_ℝ) : ℂ) * (∫ y, (𝐞 (-⟪y, t • ζ⟫_ℝ) : ℂ) * h y) * 𝓕 u ζ)) :=
    fun ζ ↦ by
      rw [← integral_mul_const, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [hfeq t ζ]; ring
  simp_rw [hpull]
  rw [integral_integral_swap (integrable_fourier_phase_prod hg h u x)]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
    rw [integral_const_mul, integral_fourier_phase_mul_eq]

/-! ### `L²` bound on the second near-field term via `FourierSchur` -/

private theorem eLpNorm_fourier_schwartz_eq {d : ℕ} (v : 𝓢(CoordinateSpace d, ℂ)) :
    eLpNorm (𝓕 v : 𝓢(CoordinateSpace d, ℂ)) 2 volume = eLpNorm v 2 volume := by
  have hnorm : ‖(𝓕 v).toLp 2 (volume : Measure (CoordinateSpace d))‖ =
      ‖v.toLp 2 (volume : Measure (CoordinateSpace d))‖ := by
    rw [← SchwartzMap.toLp_fourier_eq, Lp.norm_fourier_eq]
  have := congrArg ENNReal.ofReal hnorm
  rw [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
    ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
    eLpNorm_congr_ae ((𝓕 v).coeFn_toLp two_ne_zero volume),
    eLpNorm_congr_ae (v.coeFn_toLp two_ne_zero volume)] at this
  exact this

private theorem eLpNorm_lineDeriv_le_of_fourier_weight {d : ℕ}
    (v : 𝓢(CoordinateSpace d, ℂ)) (k : Fin d) :
    eLpNorm (fun x ↦ fderiv ℝ (v : CoordinateSpace d → ℂ) x (EuclideanSpace.single k 1)) 2 volume ≤
      ENNReal.ofReal (2 * π) *
        eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • 𝓕 v ξ) 2 volume := by
  let ek : CoordinateSpace d := EuclideanSpace.single k 1
  rw [show (fun x ↦ fderiv ℝ (v : CoordinateSpace d → ℂ) x ek) =
        (∂_{ek} v : 𝓢(CoordinateSpace d, ℂ))
      from funext fun x ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv ek v x).symm,
    ← eLpNorm_fourier_schwartz_eq (∂_{ek} v)]
  refine (eLpNorm_mono_ae
    (g := fun ξ ↦ (2 * π : ℝ) • ((((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • 𝓕 v ξ))
    ((𝓕 (∂_{ek} v) : 𝓢(CoordinateSpace d, ℂ)).continuous.aestronglyMeasurable)
    (.of_forall fun ξ ↦ ?_)).trans_eq ?_
  · calc ‖(𝓕 (∂_{ek} v) : 𝓢(CoordinateSpace d, ℂ)) ξ‖
        = 2 * π * |ξ k| * ‖(𝓕 v : 𝓢(CoordinateSpace d, ℂ)) ξ‖ := by
          simp only [SchwartzMap.fourier_lineDerivOp_apply, norm_smul, norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg Real.pi_pos.le,
            EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
            Real.norm_eq_abs, one_mul, ek]
      _ ≤ 2 * π * ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖(𝓕 v : 𝓢(CoordinateSpace d, ℂ)) ξ‖) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            (mul_nonneg two_pos.le Real.pi_pos.le)
          rw [← Real.sqrt_eq_rpow]
          exact (PiLp.norm_apply_le ξ k).trans (Real.le_sqrt_of_sq_le (by linarith))
      _ = ‖(2 * π : ℝ) • ((((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • 𝓕 v ξ)‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg two_pos.le Real.pi_pos.le),
            Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  · change eLpNorm ((2 * π : ℝ) • fun ξ ↦
        (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • 𝓕 v ξ) 2 volume = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_nonneg two_pos.le Real.pi_pos.le)]

private theorem bogovskiiKernel_integral_eq_prod_subtype {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (h u : 𝓢(CoordinateSpace d, ℂ)) (hhc : HasCompactSupport h) (x : CoordinateSpace d) :
    ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * ∫ y, h y * u (x + t • (x - y)) =
      ∫ p : Icc (0 : ℝ) 1 × tsupport h,
        (g p.1.val * 1) • (h p.2.val * u (x + p.1.val • (x - p.2.val)))
        ∂((Measure.comap Subtype.val volume).prod (Measure.comap Subtype.val volume)) := by
  let ν₁ : Measure (Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  let ν₂ : Measure (tsupport h) := Measure.comap Subtype.val volume
  have : CompactSpace (tsupport h) := isCompact_iff_compactSpace.mp hhc.isCompact
  have : IsFiniteMeasure ν₁ :=
    isFiniteMeasure_comap_subtype measurableSet_Icc isCompact_Icc.measure_lt_top
  have : IsFiniteMeasure ν₂ :=
    isFiniteMeasure_comap_subtype (isClosed_tsupport h).measurableSet hhc.isCompact.measure_lt_top
  have hc : Continuous fun p : Icc (0 : ℝ) 1 × tsupport h ↦
      (g p.1.val * (1 : ℝ)) • (h p.2.val * u (x + p.1.val • (x - p.2.val))) :=
    ((hg.comp (continuous_subtypeVal.comp continuous_fst)).mul continuous_const).smul
      ((h.continuous.comp (continuous_subtypeVal.comp continuous_snd)).mul
        (u.continuous.comp (continuous_const.add
          ((continuous_subtypeVal.comp continuous_fst).smul
            (continuous_const.sub (continuous_subtypeVal.comp continuous_snd))))))
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  trans ∫ t : Icc (0 : ℝ) 1,
      (fun r : ℝ ↦ ∫ y : tsupport h, (g r * 1) • (h y.val * u (x + r • (x - y.val))) ∂ν₂) t.val ∂ν₁
  · symm
    rw [integral_subtype_comap (μ := volume) measurableSet_Icc
      (fun r : ℝ ↦ ∫ y : tsupport h, (g r * 1) • (h y.val * u (x + r • (x - y.val))) ∂ν₂)]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [integral_subtype_comap (μ := volume) (isClosed_tsupport h).measurableSet
      (fun y ↦ (g t * 1) • (h y * u (x + t • (x - y)))), ← integral_const_mul,
      ← integral_indicator (isClosed_tsupport h).measurableSet]
    exact integral_congr_ae (.of_forall fun y ↦ by
      by_cases hy : y ∈ tsupport h <;>
        simp [hy, image_eq_zero_of_notMem_tsupport, Complex.real_smul])
  · exact integral_congr_ae (.of_forall fun _ ↦ rfl)

private theorem contDiff_bogovskiiKernel_integral {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (h u : 𝓢(CoordinateSpace d, ℂ)) (hhc : HasCompactSupport h) :
    ContDiff ℝ ∞ fun x : CoordinateSpace d ↦
      ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * ∫ y, h y * u (x + t • (x - y)) := by
  let ν₁ : Measure (Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  let ν₂ : Measure (tsupport h) := Measure.comap Subtype.val volume
  have : CompactSpace (tsupport h) := isCompact_iff_compactSpace.mp hhc.isCompact
  have : IsFiniteMeasure ν₁ :=
    isFiniteMeasure_comap_subtype measurableSet_Icc isCompact_Icc.measure_lt_top
  have : IsFiniteMeasure ν₂ :=
    isFiniteMeasure_comap_subtype (isClosed_tsupport h).measurableSet hhc.isCompact.measure_lt_top
  rw [funext (bogovskiiKernel_integral_eq_prod_subtype hg h u hhc)]
  have hF : ContDiff ℝ ∞ fun q : CoordinateSpace d × (ℝ × CoordinateSpace d) ↦
      h q.2.2 * u (q.1 + q.2.1 • (q.1 - q.2.2)) :=
    ((h.smooth ⊤).comp (contDiff_snd.comp contDiff_snd)).mul
      ((u.smooth ⊤).comp (contDiff_fst.add
        ((contDiff_fst.comp contDiff_snd).smul
          (contDiff_fst.sub (contDiff_snd.comp contDiff_snd)))))
  exact contDiffOn_univ.1 <| contDiffOn_integral_smul_of_contDiffOn (μ := ν₁.prod ν₂)
    (g := fun p : Icc (0 : ℝ) 1 × tsupport h ↦ g p.1.val * 1)
    (ι := fun p : Icc (0 : ℝ) 1 × tsupport h ↦ (p.1.val, p.2.val))
    (Continuous.integrable_of_hasCompactSupport
      ((hg.comp (continuous_subtypeVal.comp continuous_fst)).mul continuous_const)
      (HasCompactSupport.of_compactSpace _))
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
    isOpen_univ hF.contDiffOn fun _ _ _ ↦ trivial

private theorem eLpNorm_fderiv_smul_quantize_bogovskiiCoeff_le {d : ℕ}
    {ψ : CoordinateSpace d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {g : ℝ → ℝ} (hg : Continuous g) (h : 𝓢(CoordinateSpace d, ℂ)) (hhc : HasCompactSupport h) :
    let Φ : 𝓢(CoordinateSpace d, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π)⁻¹ (by positivity))) (𝓕 h)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : 𝓢(CoordinateSpace d, ℂ)) (k : Fin d),
      eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ ψ y • quantizeSchwartzValue (bogovskiiCoeff g Φ) u y) x
          (EuclideanSpace.single k 1)) 2 volume ≤
        ENNReal.ofReal C * eLpNorm u 2 volume := by
  intro Φ
  choose D _ hD using fun α : List (Fin d) ↦ exists_norm_mixedDeriv_bogovskiiCoeff_le hg Φ α
  obtain ⟨C₀, hC₀, hFS⟩ :=
    exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_le_of_norm_mixedDeriv_le
      (V := ℂ) (W := ℂ) hψ hψc (-1) 0 D
  refine ⟨2 * π * C₀, by positivity, fun u k ↦ ?_⟩
  have hsmooth_q : ContDiff ℝ ∞ (quantizeSchwartzValue (bogovskiiCoeff g Φ) u) := by
    rw [funext (quantizeSchwartzValue_bogovskiiCoeff g hg h u)]
    exact contDiff_bogovskiiKernel_integral hg h u hhc
  let v : 𝓢(CoordinateSpace d, ℂ) := (hψc.smul_right).toSchwartzMap (hψ.smul hsmooth_q)
  have hveq : (v : CoordinateSpace d → ℂ) =
      fun y ↦ ψ y • quantizeSchwartzValue (bogovskiiCoeff g Φ) u y :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hbd := hFS (bogovskiiCoeff g Φ) 1
    ((contDiff_integral_phaseKernel hg Φ).smul contDiff_const) zero_le_one
    (fun α x _ ξ ↦ by simpa only [mul_one] using hD α x ξ) u
  have h' : (0 - (-1) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [← hveq]
  calc eLpNorm (fun x ↦ fderiv ℝ (v : CoordinateSpace d → ℂ) x (EuclideanSpace.single k 1)) 2 volume
      ≤ ENNReal.ofReal (2 * π) *
          eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • 𝓕 v ξ) 2 volume :=
        eLpNorm_lineDeriv_le_of_fourier_weight v k
    _ ≤ ENNReal.ofReal (2 * π) * (ENNReal.ofReal (C₀ * 1) * eLpNorm u 2 volume) :=
        mul_le_mul_right (by
          rw [← eLpNorm_fourier_schwartz_eq u]
          have hfv (ξ : CoordinateSpace d) : (𝓕 v : 𝓢(CoordinateSpace d, ℂ)) ξ =
              𝓕 (fun x ↦ ψ x • quantizeSchwartzValue (bogovskiiCoeff g Φ) u x) ξ := by
            rw [← hveq, ← SchwartzMap.fourier_coe]
          simp_rw [hfv]
          simpa only [h', zero_div, Real.rpow_zero, Complex.ofReal_one, one_smul] using hbd) _
    _ = ENNReal.ofReal (2 * π * C₀) * eLpNorm u 2 volume := by
        rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

private theorem continuous_integral_mul_comp {d : ℕ}
    (v u : 𝓢(CoordinateSpace d, ℂ)) (hv : HasCompactSupport v) (x : CoordinateSpace d) :
    Continuous fun t : ℝ ↦ ∫ y, v y * u (x + t • (x - y)) := by
  let ν : Measure (tsupport v) := Measure.comap Subtype.val volume
  have : CompactSpace (tsupport v) := isCompact_iff_compactSpace.mp hv.isCompact
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_comap_subtype (isClosed_tsupport v).measurableSet hv.isCompact.measure_lt_top
  have heq : (fun t : ℝ ↦ ∫ y, v y * u (x + t • (x - y))) =
      fun t ↦ ∫ y : tsupport v, (1 : ℝ) • (v y.val * u (x + t • (x - y.val))) ∂ν :=
    funext fun t ↦ by
      simp only [one_smul]
      rw [integral_subtype_comap (μ := volume) (isClosed_tsupport v).measurableSet
          (fun y ↦ v y * u (x + t • (x - y))),
        ← integral_indicator (isClosed_tsupport v).measurableSet]
      exact integral_congr_ae (.of_forall fun y ↦ by
        by_cases hy : y ∈ tsupport v <;> simp [hy, image_eq_zero_of_notMem_tsupport])
  rw [heq]
  have hF : ContDiff ℝ 0 fun q : ℝ × CoordinateSpace d ↦ v q.2 * u (x + q.1 • (x - q.2)) :=
    ((v.smooth 0).comp contDiff_snd).mul
      ((u.smooth 0).comp (contDiff_const.add (contDiff_fst.smul (contDiff_const.sub contDiff_snd))))
  exact (contDiffOn_univ.1 <| contDiffOn_integral_smul_of_contDiffOn (μ := ν)
    (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ hF.contDiffOn
    fun _ _ _ ↦ trivial).continuous

private theorem integral_bogovskiiNearField_coord_shift {d : ℕ}
    {w f : CoordinateSpace d → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hf : ContDiff ℝ ∞ f) (j : Fin d) (x : CoordinateSpace d) :
    ((bogovskiiNearField volume w f x) j : ℂ) =
      ∫ t in Icc (0 : ℝ) 1, ∫ y,
        (((w y * f (y + (t + 1) • (x - y)) * (t + 1) ^ (d - 1)) * (x - y) j : ℝ) : ℂ) := by
  rw [bogovskiiNearField_def]
  have hint_prod : Integrable (fun p : CoordinateSpace d × ℝ ↦
      (w p.1 * f (p.1 + p.2 • (x - p.1)) * p.2 ^ (d - 1)) • (x - p.1))
      (volume.prod (volume.restrict (Icc (1 : ℝ) 2))) :=
    integrable_prod_restrict_of_continuous (by
      have := hw.continuous; have := hf.continuous; fun_prop) hwc isCompact_Icc
      fun y s _ hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
  have hproj_int : ((∫ p, (w p.1 * f (p.1 + p.2 • (x - p.1)) * p.2 ^ (d - 1)) • (x - p.1)
        ∂volume.prod (volume.restrict (Icc (1 : ℝ) 2))) j : ℂ) =
      ∫ s in Icc (1 : ℝ) 2, ∫ y,
        (((w y * f (y + s • (x - y)) * s ^ (d - 1)) * (x - y) j : ℝ) : ℂ) := by
    let P : CoordinateSpace d →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
    change P (∫ p, _ ∂volume.prod (volume.restrict (Icc (1 : ℝ) 2))) = _
    rw [← P.integral_comp_comm hint_prod, integral_prod_symm _ (P.integrable_comp hint_prod)]
    rfl
  simp only [finrank_euclideanSpace_fin]
  have hshift := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1)
    (fun s : ℝ ↦ ∫ y, (((w y * f (y + s • (x - y)) * s ^ (d - 1)) * (x - y) j : ℝ) : ℂ)) 1
  rw [zero_add, show (1 : ℝ) + 1 = 2 by norm_num] at hshift
  rw [hproj_int, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), ← hshift,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

private theorem bogovskiiNearField_coord_eq_sub_quantize {d : ℕ}
    {w f : CoordinateSpace d → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (j : Fin d) (x : CoordinateSpace d) :
    let g : ℝ → ℝ := fun t ↦ (1 + t) ^ (d - 1)
    let w₀ : 𝓢(CoordinateSpace d, ℂ) :=
      (hwc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hw)
    let w₁ : 𝓢(CoordinateSpace d, ℂ) :=
      (hwc.mul_right.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (hw.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff))
    let u : 𝓢(CoordinateSpace d, ℂ) :=
      (hfc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
    let scale : CoordinateSpace d ≃L[ℝ] CoordinateSpace d :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π : ℝ)⁻¹ (by positivity))
    ((bogovskiiNearField volume w f x) j : ℂ) =
      (x j : ℝ) • quantizeSchwartzValue
        (bogovskiiCoeff g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₀))) u x -
      quantizeSchwartzValue
        (bogovskiiCoeff g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₁))) u x := by
  intro g w₀ w₁ u scale
  have hg : Continuous g := by fun_prop
  rw [quantizeSchwartzValue_bogovskiiCoeff g hg w₀ u x,
    quantizeSchwartzValue_bogovskiiCoeff g hg w₁ u x,
    integral_bogovskiiNearField_coord_shift hw hwc hf j x]
  have hcw₀ := (Complex.continuous_ofReal.comp hg).mul
    (continuous_integral_mul_comp w₀ u (hwc.comp_left Complex.ofReal_zero) x)
  have hcw₁ := (Complex.continuous_ofReal.comp hg).mul
    (continuous_integral_mul_comp w₁ u (hwc.mul_right.comp_left Complex.ofReal_zero) x)
  rw [← integral_smul, ← integral_sub
      (f := fun t : ℝ ↦ (x j : ℝ) • ((g t : ℂ) * ∫ y, w₀ y * u (x + t • (x - y))))
      (g := fun t : ℝ ↦ (g t : ℂ) * ∫ y, w₁ y * u (x + t • (x - y)))
      ((hcw₀.const_smul (x j : ℝ)).continuousOn.integrableOn_compact isCompact_Icc)
      (hcw₁.continuousOn.integrableOn_compact isCompact_Icc)]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  have hi0 : Integrable (fun y ↦ (x j : ℂ) * (w₀ y * u (x + t • (x - y)))) volume :=
    (continuous_const.mul
      (w₀.continuous.mul (u.continuous.comp (by fun_prop)))).integrable_of_hasCompactSupport
      (((hwc.comp_left Complex.ofReal_zero).mul_right).comp_left (mul_zero _))
  have hi1 : Integrable (fun y ↦ w₁ y * u (x + t • (x - y))) volume :=
    (w₁.continuous.mul (u.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      ((hwc.mul_right.comp_left Complex.ofReal_zero).mul_right)
  rw [Complex.real_smul, ← mul_assoc, mul_comm (x j : ℂ), mul_assoc, ← mul_sub,
    ← integral_const_mul, ← integral_sub hi0 hi1, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have harg : y + (t + 1) • (x - y) = x + t • (x - y) := by module
  simp only [harg, PiLp.sub_apply, show w₀ y = (w y : ℂ) from rfl,
    show w₁ y = ((w y * y j : ℝ) : ℂ) from rfl,
    show u (x + t • (x - y)) = (f (x + t • (x - y)) : ℂ) from rfl, g,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_one]; ring

private theorem fderiv_bogovskiiNearField_coord_eq_sub {d : ℕ}
    {w f : CoordinateSpace d → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {R : ℝ} (b : ContDiffBump (0 : CoordinateSpace d)) (hb : b.rIn = R + 1)
    (j k : Fin d) {x : CoordinateSpace d} (hx : x ∈ closedBall 0 R) :
    let g : ℝ → ℝ := fun t ↦ (1 + t) ^ (d - 1)
    let w₀ : 𝓢(CoordinateSpace d, ℂ) :=
      (hwc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hw)
    let w₁ : 𝓢(CoordinateSpace d, ℂ) :=
      (hwc.mul_right.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (hw.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff))
    let u : 𝓢(CoordinateSpace d, ℂ) :=
      (hfc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
    let scale : CoordinateSpace d ≃L[ℝ] CoordinateSpace d :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π : ℝ)⁻¹ (by positivity))
    fderiv ℝ (fun y ↦ (b y * y j) • quantizeSchwartzValue
        (bogovskiiCoeff g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₀))) u y) x
        (EuclideanSpace.single k 1) -
      fderiv ℝ (fun y ↦ b y • quantizeSchwartzValue
        (bogovskiiCoeff g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₁))) u y) x
        (EuclideanSpace.single k 1) =
      ((fderiv ℝ (bogovskiiNearField volume w f) x (EuclideanSpace.single k 1)) j : ℂ) := by
  intro g w₀ w₁ u scale
  have hg : Continuous g := by fun_prop
  have hsq₀ : ContDiff ℝ ∞ (quantizeSchwartzValue
      (bogovskiiCoeff g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₀))) u) := by
    rw [funext (quantizeSchwartzValue_bogovskiiCoeff g hg w₀ u)]
    exact contDiff_bogovskiiKernel_integral hg w₀ u (hwc.comp_left Complex.ofReal_zero)
  have hsq₁ : ContDiff ℝ ∞ (quantizeSchwartzValue
      (bogovskiiCoeff g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₁))) u) := by
    rw [funext (quantizeSchwartzValue_bogovskiiCoeff g hg w₁ u)]
    exact contDiff_bogovskiiKernel_integral hg w₁ u (hwc.mul_right.comp_left Complex.ofReal_zero)
  have hsub := fderiv_sub
    (((b.contDiff.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).smul hsq₀).differentiable
      (by simp) x)
    ((b.contDiff.smul hsq₁).differentiable (by simp) x)
  have hsub_app : fderiv ℝ (fun y ↦ (b y * y j) • quantizeSchwartzValue
        (bogovskiiCoeff g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₀))) u y) x
        (EuclideanSpace.single k 1) -
      fderiv ℝ (fun y ↦ b y • quantizeSchwartzValue
        (bogovskiiCoeff g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₁))) u y) x
        (EuclideanSpace.single k 1) =
      fderiv ℝ (fun y ↦ (b y * y j) • quantizeSchwartzValue
        (bogovskiiCoeff g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₀))) u y -
        b y • quantizeSchwartzValue
        (bogovskiiCoeff g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₁))) u y) x
        (EuclideanSpace.single k 1) :=
    (congrArg (fun L ↦ L (EuclideanSpace.single k 1)) hsub).symm
  rw [hsub_app]
  have hev : (fun y ↦ (b y * y j) • quantizeSchwartzValue
        (bogovskiiCoeff g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₀))) u y -
        b y • quantizeSchwartzValue
        (bogovskiiCoeff g (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₁))) u y) =ᶠ[𝓝 x]
      fun y ↦ ((bogovskiiNearField volume w f y) j : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (ε₂ := b.rIn) (by linarith) hx)]
      with y hy
    rw [show b y = 1 from b.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul, one_smul]
    exact (bogovskiiNearField_coord_eq_sub_quantize hw hwc hf hfc j y).symm
  rw [hev.fderiv_eq]
  have hd := (hasFDerivAt_bogovskiiNearField volume (hw.of_le (by simp)) hwc
    (hf.of_le (by simp)) x).differentiableAt.hasFDerivAt
  exact congrArg (fun L ↦ L (EuclideanSpace.single k 1))
    (Complex.ofRealCLM.hasFDerivAt.comp x
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hd)).fderiv

private theorem eLpNorm_sum_coord_le {d : ℕ}
    (F : CoordinateSpace d → CoordinateSpace d →L[ℝ] CoordinateSpace d)
    (hF : Measurable F) (μ : Measure (CoordinateSpace d)) {C : Fin d → Fin d → ℝ}
    (hC : ∀ j k : Fin d, 0 ≤ C j k) {B : ℝ≥0∞}
    (hjk : ∀ j k : Fin d,
      eLpNorm (fun x ↦ ‖(F x (EuclideanSpace.single k 1)) j‖) 2 μ ≤ ENNReal.ofReal (C j k) * B) :
    eLpNorm F 2 μ ≤ ENNReal.ofReal (∑ k : Fin d, ∑ j : Fin d, C j k) * B := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hpt : ∀ x, ‖F x‖ ≤ ∑ k : Fin d, ∑ j : Fin d, ‖(F x (EuclideanSpace.single k 1)) j‖ :=
    fun x ↦ ((F x).opNorm_le_sum_sum_norm_inner_orthonormalBasis e e).trans_eq (by
      simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left])
  refine (eLpNorm_mono_ae_real hF.stronglyMeasurable.aestronglyMeasurable
    (g := fun x ↦ ∑ k : Fin d, ∑ j : Fin d, ‖(F x (EuclideanSpace.single k 1)) j‖)
    (.of_forall hpt)).trans ?_
  calc eLpNorm (fun x ↦ ∑ k : Fin d, ∑ j : Fin d, ‖(F x (EuclideanSpace.single k 1)) j‖) 2 μ
      ≤ ∑ k : Fin d, ∑ j : Fin d,
          eLpNorm (fun x ↦ ‖(F x (EuclideanSpace.single k 1)) j‖) 2 μ := by
        rw [show (fun x ↦ ∑ k : Fin d, ∑ j : Fin d, ‖(F x (EuclideanSpace.single k 1)) j‖) =
            ∑ k : Fin d, fun x ↦ ∑ j : Fin d, ‖(F x (EuclideanSpace.single k 1)) j‖ from
            funext fun x ↦ (Finset.sum_apply x Finset.univ
              (fun k y ↦ ∑ j : Fin d, ‖(F y (EuclideanSpace.single k 1)) j‖)).symm]
        refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [show (fun x ↦ ∑ j : Fin d, ‖(F x (EuclideanSpace.single k 1)) j‖) =
            ∑ j : Fin d, fun x ↦ ‖(F x (EuclideanSpace.single k 1)) j‖ from
            funext fun x ↦ (Finset.sum_apply x Finset.univ
              (fun j y ↦ ‖(F y (EuclideanSpace.single k 1)) j‖)).symm]
        exact eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ k : Fin d, ∑ j : Fin d, ENNReal.ofReal (C j k) * B :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hjk j k
    _ = ENNReal.ofReal (∑ k : Fin d, ∑ j : Fin d, C j k) * B := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hC j k]
        simp_rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hC j _, Finset.sum_mul]

private theorem eLpNorm_fderiv_bogovskiiNearField_right_coord_le {d : ℕ}
    {w f : CoordinateSpace d → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {R C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (b : ContDiffBump (0 : CoordinateSpace d)) (hb : b.rIn = R + 1) (j k : Fin d)
    (hb₁ : eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ (b y * y j) • quantizeSchwartzValue
        (bogovskiiCoeff (fun t ↦ (1 + t) ^ (d - 1))
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
            (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π : ℝ)⁻¹ (by positivity)))
            (𝓕 ((hwc.comp_left Complex.ofReal_zero).toSchwartzMap
              (Complex.ofRealCLM.contDiff.comp hw)))))
        ((hfc.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp hf)) y) x (EuclideanSpace.single k 1)) 2 volume ≤
      ENNReal.ofReal C₁ * eLpNorm f 2 volume)
    (hb₂ : eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ b y • quantizeSchwartzValue
        (bogovskiiCoeff (fun t ↦ (1 + t) ^ (d - 1))
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
            (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π : ℝ)⁻¹ (by positivity)))
            (𝓕 ((hwc.mul_right.comp_left Complex.ofReal_zero).toSchwartzMap
              (Complex.ofRealCLM.contDiff.comp
                (hw.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff))))))
        ((hfc.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp hf)) y) x (EuclideanSpace.single k 1)) 2 volume ≤
      ENNReal.ofReal C₂ * eLpNorm f 2 volume) :
    eLpNorm (fun x ↦ ‖(fderiv ℝ (bogovskiiNearField volume w f) x
        (EuclideanSpace.single k 1)) j‖) 2 (volume.restrict (closedBall 0 R)) ≤
      ENNReal.ofReal (C₁ + C₂) * eLpNorm f 2 volume := by
  have hm_jk : AEStronglyMeasurable (fun x ↦
      ‖(fderiv ℝ (bogovskiiNearField volume w f) x (EuclideanSpace.single k 1)) j‖)
      (volume.restrict (closedBall 0 R)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      ((ContinuousLinearMap.measurable_apply _).comp
        (measurable_fderiv ℝ (bogovskiiNearField volume w f)))).norm.stronglyMeasurable)
      |>.aestronglyMeasurable
  let w₀ : 𝓢(CoordinateSpace d, ℂ) :=
    (hwc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hw)
  let w₁ : 𝓢(CoordinateSpace d, ℂ) :=
    (hwc.mul_right.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hw.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff))
  let u : 𝓢(CoordinateSpace d, ℂ) :=
    (hfc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  let scale : CoordinateSpace d ≃L[ℝ] CoordinateSpace d :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π : ℝ)⁻¹ (by positivity))
  refine ((eLpNorm_mono_ae
    (g := fun x ↦ fderiv ℝ (fun y ↦ (b y * y j) • quantizeSchwartzValue
        (bogovskiiCoeff (fun t ↦ (1 + t) ^ (d - 1))
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₀))) u y) x
        (EuclideanSpace.single k 1) -
      fderiv ℝ (fun y ↦ b y • quantizeSchwartzValue
        (bogovskiiCoeff (fun t ↦ (1 + t) ^ (d - 1))
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (𝓕 w₁))) u y) x
        (EuclideanSpace.single k 1)) hm_jk ?_).trans
    (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [norm_norm, ← Complex.norm_real,
      ← fderiv_bogovskiiNearField_coord_eq_sub hw hwc hf hfc b hb j k hx]
  · rw [ENNReal.ofReal_add hC₁ hC₂, add_mul]
    exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add hb₁ hb₂)

private theorem eLpNorm_fderiv_bogovskiiNearField_right_le {d : ℕ}
    {w : CoordinateSpace d → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : CoordinateSpace d → ℝ,
      ContDiff ℝ ∞ f → tsupport f ⊆ closedBall 0 R →
      eLpNorm (fderiv ℝ (bogovskiiNearField volume w f)) 2
          (volume.restrict (closedBall 0 R)) ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  let b : ContDiffBump (0 : CoordinateSpace d) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ (d - 1)
  have hg : Continuous g := by fun_prop
  let w₀ : 𝓢(CoordinateSpace d, ℂ) :=
    (hwc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hw)
  let w₁ : Fin d → 𝓢(CoordinateSpace d, ℂ) := fun j ↦
    (hwc.mul_right.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hw.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff))
  choose C₁ hC₁ hb₁ using fun j : Fin d ↦
    eLpNorm_fderiv_smul_quantize_bogovskiiCoeff_le
      (b.contDiff.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
      b.hasCompactSupport.mul_right hg w₀ (hwc.comp_left Complex.ofReal_zero)
  choose C₂ hC₂ hb₂ using fun j : Fin d ↦
    eLpNorm_fderiv_smul_quantize_bogovskiiCoeff_le b.contDiff b.hasCompactSupport hg (w₁ j)
      (hwc.mul_right.comp_left Complex.ofReal_zero)
  refine ⟨∑ _k : Fin d, ∑ j : Fin d, (C₁ j + C₂ j),
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ add_nonneg (hC₁ j) (hC₂ j),
    fun f hf hfs ↦ ?_⟩
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport f) hfs
  let u : 𝓢(CoordinateSpace d, ℂ) :=
    (hfc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  have huf : eLpNorm u 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae u.continuous.aestronglyMeasurable hf.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ by change ‖(f x : ℂ)‖ = ‖f x‖; simp)
  refine eLpNorm_sum_coord_le (fderiv ℝ (bogovskiiNearField volume w f))
    (measurable_fderiv ℝ _) _ (fun j _ ↦ add_nonneg (hC₁ j) (hC₂ j)) fun j k ↦
    eLpNorm_fderiv_bogovskiiNearField_right_coord_le hw hwc hf hfc (hC₁ j) (hC₂ j) b rfl j k
      (huf ▸ hb₁ j u k) (huf ▸ hb₂ j u k)

/-! ### `L²` bound on the first near-field term -/

private theorem norm_left_kernel_le {d : ℕ} {w : CoordinateSpace d → ℝ}
    {f : CoordinateSpace d → ℝ} {R Mw Mdw : ℝ}
    (hMw : ∀ z, ‖w z‖ ≤ Mw) (hMdw : ∀ z, ‖fderiv ℝ w z‖ ≤ Mdw) (hMdw0 : 0 ≤ Mdw)
    {x y : CoordinateSpace d} (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R)
    {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    ‖(f y * s ^ (d - 1)) •
      (w (y + s • (x - y)) • ContinuousLinearMap.id ℝ _ +
        (s • fderiv ℝ w (y + s • (x - y))).smulRight (x - y))‖ ≤
      ((2 : ℝ) ^ (d - 1) * (Mw + 2 * Mdw * (2 * R))) * ‖f y‖ := by
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hxy : ‖x - y‖ ≤ 2 * R := (norm_sub_le x y).trans (by
    have h1 : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
    have h2 : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hy
    linarith)
  rw [norm_smul, norm_mul, norm_pow, Real.norm_of_nonneg hs0]
  have hinner : ‖w (y + s • (x - y)) • ContinuousLinearMap.id ℝ _ +
      (s • fderiv ℝ w (y + s • (x - y))).smulRight (x - y)‖ ≤ Mw + 2 * Mdw * (2 * R) :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_smul _ _).le.trans ((mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
        (norm_nonneg _)).trans (by simpa using hMw _)))
      (by rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg hs0]
          exact mul_le_mul (mul_le_mul hs.2 (hMdw _) (norm_nonneg _) (by positivity))
            hxy (norm_nonneg _) (by positivity)))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs.2 _) (norm_nonneg _))
    hinner (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem norm_fderiv_bogovskiiNearField_left_le {d : ℕ}
    {w f : CoordinateSpace d → ℝ} (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hfs : tsupport f ⊆ closedBall 0 R)
    {Mw Mdw : ℝ} (hMw : ∀ z, ‖w z‖ ≤ Mw) (hMdw : ∀ z, ‖fderiv ℝ w z‖ ≤ Mdw)
    (hMdw0 : 0 ≤ Mdw) {x : CoordinateSpace d} (hx : x ∈ closedBall 0 R) :
    ‖fderiv ℝ (bogovskiiNearField volume f w) x‖ ≤
      ((2 : ℝ) ^ (d - 1) * (Mw + 2 * Mdw * (2 * R))) * ∫ y in closedBall 0 R, ‖f y‖ := by
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport f) hfs
  rw [(hasFDerivAt_bogovskiiNearField volume (hf.of_le (by simp)) hfc
    (hw.of_le (by simp)) x).fderiv]
  let K : CoordinateSpace d × ℝ → (CoordinateSpace d →L[ℝ] CoordinateSpace d) :=
    fun p ↦ (f p.1 * p.2 ^ (d - 1)) •
      (w (p.1 + p.2 • (x - p.1)) • ContinuousLinearMap.id ℝ _ +
        (p.2 • fderiv ℝ w (p.1 + p.2 • (x - p.1))).smulRight (x - p.1))
  let B : ℝ := (2 : ℝ) ^ (d - 1) * (Mw + 2 * Mdw * (2 * R))
  have hK_cont : Continuous K := by
    have := hw.continuous; have := hw.continuous_fderiv (by simp); have := hf.continuous
    unfold K; fun_prop
  have hK_int : Integrable K (volume.prod (volume.restrict (Icc (1 : ℝ) 2))) :=
    integrable_prod_restrict_of_continuous hK_cont hfc isCompact_Icc
      fun y s _ hy ↦ by ext v; simp [K, image_eq_zero_of_notMem_tsupport hy]
  simp only [finrank_euclideanSpace_fin]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [show (fun a : CoordinateSpace d × ℝ ↦
        ‖(f a.1 * a.2 ^ (d - 1)) • (w (a.1 + a.2 • (x - a.1)) • ContinuousLinearMap.id ℝ _ +
          (a.2 • fderiv ℝ w (a.1 + a.2 • (x - a.1))).smulRight (x - a.1))‖) =
      fun a ↦ ‖K a‖ from rfl, integral_prod _ hK_int.norm]
  have hstep : ∀ y, ∫ s in Icc (1 : ℝ) 2, ‖K (y, s)‖ ≤
      B * (closedBall (0 : CoordinateSpace d) R).indicator (‖f ·‖) y := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : CoordinateSpace d) R
    · rw [indicator_of_mem hy]
      exact (setIntegral_mono_on
        ((hK_cont.comp
          (continuous_const.prodMk continuous_id)).norm.continuousOn.integrableOn_compact
          isCompact_Icc) (integrableOn_const (C := B * ‖f y‖) (by simp)) measurableSet_Icc
        fun s hs ↦ norm_left_kernel_le hMw hMdw hMdw0 hx hy hs).trans_eq
        (by simp [Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]; ring)
    · have hz : ∀ s : ℝ, ‖K (y, s)‖ = 0 := fun s ↦ by
        have h0 : K (y, s) = 0 := by
          ext v; simp [K, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hfs h)]
        rw [h0, norm_zero]
      simp only [hz, integral_zero, indicator_of_notMem hy, mul_zero, le_refl]
  calc ∫ y, ∫ s in Icc (1 : ℝ) 2, ‖K (y, s)‖
      ≤ ∫ y, B * (closedBall (0 : CoordinateSpace d) R).indicator (‖f ·‖) y :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (((hf.continuous.norm.integrable_of_hasCompactSupport hfc.norm).indicator
            measurableSet_closedBall).const_mul B) (.of_forall hstep)
    _ = B * ∫ y in closedBall 0 R, ‖f y‖ := by
        rw [integral_const_mul, integral_indicator measurableSet_closedBall]

private theorem exists_bound_self_and_fderiv {d : ℕ}
    {w : CoordinateSpace d → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ∃ Mw Mdw : ℝ, 0 ≤ Mw ∧ 0 ≤ Mdw ∧ (∀ z, ‖w z‖ ≤ Mw) ∧ (∀ z, ‖fderiv ℝ w z‖ ≤ Mdw) := by
  obtain ⟨Mw, hMw⟩ := hwc.isCompact.exists_bound_of_continuousOn hw.continuous.continuousOn
  obtain ⟨Mdw, hMdw⟩ := hwc.isCompact.exists_bound_of_continuousOn
    (hw.continuous_fderiv (by simp)).continuousOn
  refine ⟨max Mw 0, max Mdw 0, le_max_right _ _, le_max_right _ _, fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : z ∈ tsupport w
    · exact (hMw z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _
  · by_cases hz : z ∈ tsupport w
    · exact (hMdw z hz).trans (le_max_left _ _)
    · have h0 : w =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem
        ((isClosed_tsupport w).isOpen_compl.mem_nhds hz) fun y hy ↦
        image_eq_zero_of_notMem_tsupport hy
      rw [h0.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]; exact le_max_right _ _

private theorem integral_norm_closedBall_le_sqrt_mul_eLpNorm {d : ℕ}
    {f : CoordinateSpace d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (R : ℝ) :
    ∫ y in closedBall 0 R, ‖f y‖ ≤
      √(volume.real (closedBall (0 : CoordinateSpace d) R)) * (eLpNorm f 2 volume).toReal := by
  let sR : Set (CoordinateSpace d) := closedBall 0 R
  have hL2 : MemLp f 2 volume := hf.memLp_of_hasCompactSupport hfc
  have hvol_ne : (volume sR) ^ ((1 : ℝ) / 2) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (isCompact_closedBall (0 : CoordinateSpace d) R).measure_lt_top.ne).ne
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict sR) (f := f) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf.aestronglyMeasurable
  have heq1 : (eLpNorm f 1 (volume.restrict sR)).toReal = ∫ y in sR, ‖f y‖ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
        hf.norm.aestronglyMeasurable]
    simp [Real.eNorm_eq_ofReal_abs]
  rw [Measure.restrict_apply_univ, show (1 : ℝ) / ENNReal.toReal 1 - 1 / ENNReal.toReal 2 =
    1 / 2 by norm_num] at h1
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hL2.eLpNorm_ne_top hvol_ne)
    (h1.trans (mul_le_mul_of_nonneg_right
      (eLpNorm_mono_measure f Measure.restrict_le_self) zero_le))
  rw [heq1, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, mul_comm] at hle
  exact hle

private theorem eLpNorm_fderiv_bogovskiiNearField_left_le {d : ℕ}
    {w : CoordinateSpace d → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : CoordinateSpace d → ℝ,
      ContDiff ℝ ∞ f → tsupport f ⊆ closedBall 0 R →
      eLpNorm (fderiv ℝ (bogovskiiNearField volume f w)) 2
          (volume.restrict (closedBall 0 R)) ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  obtain ⟨Mw, Mdw, hMw0, hMdw0, hw_le, hdw_le⟩ := exists_bound_self_and_fderiv hw hwc
  let B : ℝ := (2 : ℝ) ^ (d - 1) * (Mw + 2 * Mdw * (2 * R))
  let sR : Set (CoordinateSpace d) := closedBall 0 R
  let V : ℝ := volume.real sR
  refine ⟨B * V, by positivity, fun f hf hfs ↦ ?_⟩
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport f) hfs
  have hL2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hvol_ne : (volume sR) ^ ((1 : ℝ) / 2) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (isCompact_closedBall (0 : CoordinateSpace d) R).measure_lt_top.ne).ne
  let hc : ℝ := B * (√V * (eLpNorm f 2 volume).toReal)
  have hae : ∀ᵐ x ∂volume.restrict sR, ‖fderiv ℝ (bogovskiiNearField volume f w) x‖ ≤ ‖hc‖ :=
    (ae_restrict_mem measurableSet_closedBall).mono fun x hx ↦
      (norm_fderiv_bogovskiiNearField_left_le hw hf hfs hw_le hdw_le hMdw0 hx).trans
        ((mul_le_mul_of_nonneg_left
          (integral_norm_closedBall_le_sqrt_mul_eLpNorm hf.continuous hfc R)
          (by positivity)).trans (le_abs_self hc))
  calc eLpNorm (fderiv ℝ (bogovskiiNearField volume f w)) 2 (volume.restrict sR)
      ≤ eLpNorm (fun _ : CoordinateSpace d ↦ hc) 2 (volume.restrict sR) :=
        eLpNorm_mono_ae (measurable_fderiv ℝ _).stronglyMeasurable.aestronglyMeasurable hae
    _ = ENNReal.ofReal (B * V) * eLpNorm f 2 volume := by
        rw [eLpNorm_const' hc two_ne_zero ENNReal.ofNat_ne_top, Measure.restrict_apply_univ,
          ENNReal.toReal_ofNat, ← ENNReal.ofReal_toReal hvol_ne, ← ENNReal.toReal_rpow,
          ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_toReal hL2.eLpNorm_ne_top,
          Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [hc, V, Measure.real]
        calc B * (√(volume sR).toReal * (eLpNorm f 2 volume).toReal) * √(volume sR).toReal
            = B * (√(volume sR).toReal * √(volume sR).toReal) * (eLpNorm f 2 volume).toReal := by
              ring
          _ = B * (volume sR).toReal * (eLpNorm f 2 volume).toReal := by
              rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]

/-! ### The `L² → H¹` derivative estimate for Bogovskii's field -/

private theorem eLpNorm_fderiv_bogovskiiField_eq_restrict {d : ℕ}
    {w f : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hsupp : tsupport (fun x ↦ bogovskiiField w f x volume) ⊆ closedBall 0 R) :
    eLpNorm (fderiv ℝ (fun x ↦ bogovskiiField w f x volume)) 2 volume =
      eLpNorm (fderiv ℝ (fun x ↦ bogovskiiField w f x volume)) 2
        (volume.restrict (closedBall 0 R)) := by
  refine (eLpNorm_congr_ae ?_).trans (eLpNorm_indicator_eq_eLpNorm_restrict
    (s := closedBall (0 : EuclideanSpace ℝ (Fin d)) R) measurableSet_closedBall.nullMeasurableSet)
  filter_upwards with x
  by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · simp [hx]
  · simp only [indicator_of_notMem hx]
    have hev : (fun y ↦ bogovskiiField w f y volume) =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
      (isClosed_closedBall.isOpen_compl.mem_nhds hx) fun y hy ↦
      image_eq_zero_of_notMem_tsupport (f := fun z ↦ bogovskiiField w f z volume)
        fun h ↦ hy (hsupp h)
    rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply]

/-- **`L² → H¹` derivative estimate for Bogovskii's field.** For any smooth compactly supported
weight `w` and bounded set `s`, there is a constant `C ≥ 0` such that
`‖D(B_w f)‖₂ ≤ C ‖f‖₂` for every smooth `f` with `tsupport f ⊆ s`. -/
theorem exists_eLpNorm_fderiv_bogovskiiField_le {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Bornology.IsBounded s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ f → tsupport f ⊆ s →
      eLpNorm (fderiv ℝ (fun x ↦ bogovskiiField w f x)) 2 volume ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  obtain ⟨R₁, hR₁⟩ := hs.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨R₂, hR₂⟩ := hwc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max (max R₁ R₂) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hsR : s ⊆ closedBall 0 R := hR₁.trans (closedBall_subset_closedBall (by grind))
  have hwR : tsupport w ⊆ closedBall 0 R := hR₂.trans (closedBall_subset_closedBall (by grind))
  obtain ⟨C₁, hC₁, hleft⟩ := eLpNorm_fderiv_bogovskiiNearField_left_le hw hwc hR
  obtain ⟨C₂, hC₂, hright⟩ := eLpNorm_fderiv_bogovskiiNearField_right_le hw hwc hR
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun f hf hfs ↦ ?_⟩
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport f) (hfs.trans hsR)
  have hsupp : tsupport (fun x ↦ bogovskiiField w f x volume) ⊆ closedBall 0 R :=
    tsupport_bogovskiiField_subset hwc hfc
      (fun z hz ↦ (convex_closedBall 0 R).starConvex (hwR hz)) (hfs.trans hsR) volume
  have hfderiv : fderiv ℝ (fun x ↦ bogovskiiField w f x volume) =
      fderiv ℝ (bogovskiiNearField volume f w) - fderiv ℝ (bogovskiiNearField volume w f) := by
    funext x
    rw [funext (bogovskiiField_eq_sub_bogovskiiNearField volume hw.continuous hwc hf.continuous
      hfc)]
    exact fderiv_sub
      (hasFDerivAt_bogovskiiNearField volume (hf.of_le (by simp)) hfc (hw.of_le (by simp))
        x).differentiableAt
      (hasFDerivAt_bogovskiiNearField volume (hw.of_le (by simp)) hwc (hf.of_le (by simp))
        x).differentiableAt
  rw [eLpNorm_fderiv_bogovskiiField_eq_restrict hsupp, hfderiv]
  calc eLpNorm (fderiv ℝ (bogovskiiNearField volume f w) -
          fderiv ℝ (bogovskiiNearField volume w f)) 2 (volume.restrict (closedBall 0 R))
      ≤ eLpNorm (fderiv ℝ (bogovskiiNearField volume f w)) 2 (volume.restrict (closedBall 0 R)) +
          eLpNorm (fderiv ℝ (bogovskiiNearField volume w f)) 2 (volume.restrict (closedBall 0 R)) :=
        eLpNorm_sub_le (by norm_num)
    _ ≤ ENNReal.ofReal C₁ * eLpNorm f 2 volume + ENNReal.ofReal C₂ * eLpNorm f 2 volume :=
        add_le_add (hleft f hf (hfs.trans hsR)) (hright f hf (hfs.trans hsR))
    _ = ENNReal.ofReal (C₁ + C₂) * eLpNorm f 2 volume := by
        rw [← add_mul, ENNReal.ofReal_add hC₁ hC₂]

end TauCeti
