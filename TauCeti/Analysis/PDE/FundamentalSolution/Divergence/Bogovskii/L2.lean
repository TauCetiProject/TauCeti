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
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.WeightedPlancherel
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Pseudodifferential.FourierSchur
import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Comap

/-!
# `L² → H¹` derivative estimate for Bogovskii's field

For a smooth compactly supported weight `w` on `ℝᵈ` and a bounded set `s`, this file proves that
there is a constant `C ≥ 0` such that

`‖D(B_w f)‖₂ ≤ C ‖f‖₂`

for every smooth function `f` with `tsupport f ⊆ s`, where `B_w f = TauCeti.bogovskiiField w f`
(`ContDiff.exists_eLpNorm_fderiv_bogovskiiField_le`).

The proof starts from the near-field decomposition `B_w f = A_{f, w} - A_{w, f}`
(`MeasureTheory.Measure.bogovskiiField_eq_sub_bogovskiiNearField`). The first term `A_{f, w}` has a
bounded derivative kernel on bounded sets and is controlled by Cauchy–Schwarz. After shifting
`s = 1 + t` (`t ∈ [0, 1]`) and applying Fourier inversion to `f`, each coordinate of the second term
`A_{w, f}` is a combination of Kohn–Nirenberg quantizations of coefficients of order `-1` formed
by integrating `t ↦ (1 + t)^(d - 1) e^{i t ⟪x, ξ⟫} Φ(t ξ)` over `[0, 1]` for Schwartz maps `Φ`.
The elementary identity `∫₀¹ (1 + t r)⁻² dt = (1 + r)⁻¹` (`TauCeti.integral_one_div_add_mul_sq`)
bounds all spatial derivatives of these coefficients by `D_α ⟨ξ⟩⁻¹`. Localizing with a smooth cutoff
equal to `1` near `s` and applying the weighted Fourier–Schur estimate
(`TauCeti.exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_le_of_norm_mixedDeriv_le`)
controls the first derivatives in `L²`.

## Main results

* `ContDiff.exists_eLpNorm_fderiv_bogovskiiField_le`: for smooth compactly supported `w` and bounded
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
  have hL : (L : CoordinateSpace d → ℂ) = fun ζ : CoordinateSpace d ↦ Complex.I * (ζ j : ℂ) := by
    funext ζ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lsmul_apply, Complex.ofRealCLM_apply, PiLp.proj_apply, smul_eq_mul]
  have htemp : Function.HasTemperateGrowth
      (fun ζ : CoordinateSpace d ↦ Complex.I * (ζ j : ℂ)) := hL ▸ L.hasTemperateGrowth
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

private def bogovskiiCoeff {d : ℕ} (g : ℝ → ℝ) (Φ : 𝓢(CoordinateSpace d, ℂ))
    (p : CoordinateSpace d × CoordinateSpace d) : ℂ →L[ℂ] ℂ :=
  (∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t p) • ContinuousLinearMap.id ℂ ℂ

private theorem contDiff_integral_phaseKernel {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (Φ : 𝓢(CoordinateSpace d, ℂ)) :
    ContDiff ℝ ∞ fun p : CoordinateSpace d × CoordinateSpace d ↦
      ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t p := by
  let ν : Measure (Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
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
      fderiv ℝ (fun z ↦ phaseKernel Φ t.val (z, ξ)) y :=
    (contDiffOn_univ.1
      (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF.contDiffOn)
        isOpen_univ)).continuous.comp (continuous_const.prodMk continuous_subtypeVal)
  have hint : Integrable (fun t : Icc (0 : ℝ) 1 ↦
      g t.val • fderiv ℝ (fun z ↦ phaseKernel Φ t.val (z, ξ)) y) ν :=
    ((hg.comp continuous_subtypeVal).smul hcf)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [coordinateDeriv_singleton, heq, hd.fderiv, ContinuousLinearMap.integral_apply hint]
  have hsmul_app (t : Icc (0 : ℝ) 1) :
      (g t.val • fderiv ℝ (fun z ↦ phaseKernel Φ t.val (z, ξ)) y) (EuclideanSpace.single j 1) =
        g t.val • fderiv ℝ (fun z ↦ phaseKernel Φ t.val (z, ξ)) y (EuclideanSpace.single j 1) :=
    smul_apply _ _ _
  rw [integral_congr_ae (.of_forall hsmul_app),
    integral_subtype_comap (μ := volume) measurableSet_Icc
      (fun r : ℝ ↦ g r • fderiv ℝ (fun z ↦ phaseKernel Φ r (z, ξ)) y
        (EuclideanSpace.single j 1))]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
    rw [Complex.real_smul, ← coordinateDeriv_singleton,
      coordinateDeriv_singleton_phaseKernel_fst]

private theorem exists_coordinateDeriv_integral_phaseKernel {d : ℕ} {g : ℝ → ℝ}
    (hg : Continuous g) (Φ : 𝓢(CoordinateSpace d, ℂ)) (α : List (Fin d)) :
    ∃ Φ' : 𝓢(CoordinateSpace d, ℂ), ∀ x ξ : CoordinateSpace d,
      coordinateDeriv α (fun y ↦ ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t (y, ξ)) x =
        ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ' t (x, ξ) := by
  induction α using List.reverseRecOn generalizing Φ with
  | nil => exact ⟨Φ, fun _ _ ↦ by simp [coordinateDeriv_nil]⟩
  | append_singleton α j ih =>
    obtain ⟨Φ', hΦ'⟩ := ih (mulCoordI j Φ)
    exact ⟨Φ', fun x ξ ↦ by
      rw [coordinateDeriv_append,
        funext fun y ↦ coordinateDeriv_singleton_integral_phaseKernel hg Φ j y ξ, hΦ']⟩

private theorem norm_integral_phaseKernel_le {d : ℕ} {g : ℝ → ℝ}
    (Φ' : 𝓢(CoordinateSpace d, ℂ)) {G C : ℝ} (hG : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ G)
    (hC : ∀ z, ‖Φ' z‖ ≤ C * ((1 + ‖z‖) ^ 2)⁻¹) (x ξ : CoordinateSpace d) :
    ‖∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ' t (x, ξ)‖ ≤
      G * C * (1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨le_rfl, zero_le_one⟩)
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(g t : ℂ) * phaseKernel Φ' t (x, ξ)‖ ≤ G * C * (1 / (1 + t * ‖ξ‖) ^ 2) := fun t ht ↦ by
    rw [phaseKernel, norm_mul, norm_mul, Complex.norm_real, ← Complex.ofReal_mul,
      Complex.norm_exp_I_mul_ofReal, one_mul]
    have hΦb : ‖Φ' (t • ξ)‖ ≤ C * (1 / (1 + t * ‖ξ‖) ^ 2) := by
      simpa only [norm_smul, Real.norm_of_nonneg ht.1, one_div] using hC (t • ξ)
    exact (mul_le_mul (hG t ht) hΦb (norm_nonneg _) hG0).trans_eq (by ring)
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ G * C * (1 / (1 + t * ‖ξ‖) ^ 2)) (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_const.div
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2).continuousOn
      fun t ht ↦ pow_ne_zero _ (by nlinarith [ht.1, norm_nonneg ξ]))
  have h0 : (0 : ℝ) ∉ uIcc (1 + 0 * ‖ξ‖) (1 + 1 * ‖ξ‖) := by
    simp only [zero_mul, add_zero, one_mul,
      uIcc_of_le (by linarith [norm_nonneg ξ] : 1 ≤ 1 + ‖ξ‖), mem_Icc, not_and_or, not_le]
    exact Or.inl zero_lt_one
  refine (norm_integral_le_of_norm_le (hcont_rhs.integrableOn_compact isCompact_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono hpt)).trans ?_
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_one_div_add_mul_sq h0]
  simp only [zero_mul, add_zero, one_mul, sub_zero, one_div]
  rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (sqrt_one_add_norm_sq_le ξ)) (by positivity)

private theorem exists_norm_mixedDeriv_bogovskiiCoeff_le {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (Φ : 𝓢(CoordinateSpace d, ℂ)) (α : List (Fin d)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ξ : CoordinateSpace d,
      ‖mixedDeriv α [] (bogovskiiCoeff g Φ) x ξ‖ ≤ D * (1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨Φ', hΦ'⟩ := exists_coordinateDeriv_integral_phaseKernel hg Φ α
  obtain ⟨C, hC0, hC⟩ := Φ'.exists_norm_le_mul_one_add_norm_pow_inv (E' := CoordinateSpace d) 2
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max G 0 * C, by positivity, fun x ξ ↦ ?_⟩
  let L : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).restrictScalars ℝ
  have hL : ‖L‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact ContinuousLinearMap.opNorm_lsmul_le
  have h1 := L.norm_mixedDeriv_comp_left_le (contDiff_integral_phaseKernel hg Φ) α [] x ξ
  have hcomp : L ∘ (fun p ↦ ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * phaseKernel Φ t p) =
      bogovskiiCoeff g Φ := funext fun p ↦ by ext; simp [L, bogovskiiCoeff]
  rw [hcomp] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans ?_)
  simp only [one_mul, mixedDeriv_def, coordinateDeriv_nil, hΦ' x ξ]
  exact norm_integral_phaseKernel_le Φ' (fun t ht ↦ (hG t ht).trans (le_max_left _ _))
    (fun z ↦ by simpa using hC 1 z z (by simp)) x ξ

/-! ### Quantization identity -/

private theorem integral_fourier_phase_mul_eq {d : ℕ}
    (h u : 𝓢(CoordinateSpace d, ℂ)) (x : CoordinateSpace d) (t : ℝ) :
    ∫ ζ, (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((𝐞 (t * ⟪ζ, x⟫_ℝ) : ℂ) *
        (∫ y, (𝐞 (-⟪y, t • ζ⟫_ℝ) : ℂ) * h y) * 𝓕 u ζ) =
      ∫ y, h y * u (x + t • (x - y)) := by
  let L : CoordinateSpace d →ₗ[ℝ] CoordinateSpace d →ₗ[ℝ] ℝ := t • innerₗ (CoordinateSpace d)
  let g : CoordinateSpace d → ℂ :=
    fun ζ ↦ 𝐞 ⟪ζ, x + t • x⟫_ℝ • (𝓕 u : 𝓢(CoordinateSpace d, ℂ)) ζ
  have hL_cont : Continuous fun p : CoordinateSpace d × CoordinateSpace d ↦ L p.1 p.2 := by
    simp only [L, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul]
    exact continuous_const.mul (continuous_fst.inner continuous_snd)
  have hg_int : Integrable g volume :=
    (𝓕 u : 𝓢(CoordinateSpace d, ℂ)).integrable.fourierChar_smul (by fun_prop)
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (μ := (volume : Measure (CoordinateSpace d)))
    (ν := (volume : Measure (CoordinateSpace d))) (L := L)
    Real.continuous_fourierChar hL_cont h.integrable hg_int
  have hlhs : ∀ ζ : CoordinateSpace d,
      (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * ((𝐞 (t * ⟪ζ, x⟫_ℝ) : ℂ) *
          (∫ y, (𝐞 (-⟪y, t • ζ⟫_ℝ) : ℂ) * h y) * 𝓕 u ζ) =
        VectorFourier.fourierIntegral Real.fourierChar volume L (h : CoordinateSpace d → ℂ) ζ •
          g ζ := fun ζ ↦ by
    have hphase : (𝐞 ⟪ζ, x⟫_ℝ : ℂ) * (𝐞 (t * ⟪ζ, x⟫_ℝ) : ℂ) = (𝐞 ⟪ζ, x + t • x⟫_ℝ : ℂ) := by
      rw [inner_add_right, real_inner_smul_right, AddChar.map_add_eq_mul, Circle.coe_mul]
    have hfi : VectorFourier.fourierIntegral Real.fourierChar volume L
        (h : CoordinateSpace d → ℂ) ζ = ∫ y, (𝐞 (-⟪y, t • ζ⟫_ℝ) : ℂ) * h y := by
      simp only [VectorFourier.fourierIntegral, L, LinearMap.smul_apply, innerₗ_apply_apply,
        smul_eq_mul, real_inner_smul_right, Circle.smul_def]
    rw [hfi]
    simp only [g, Circle.smul_def, smul_eq_mul]
    rw [← hphase]
    ring
  have hrhs : ∀ y : CoordinateSpace d,
      h y • VectorFourier.fourierIntegral Real.fourierChar volume L.flip g y =
        h y * u (x + t • (x - y)) := fun y ↦ by
    simp only [VectorFourier.fourierIntegral, smul_eq_mul]
    refine congrArg (h y * ·) ?_
    have hinv := congrArg (fun f : 𝓢(CoordinateSpace d, ℂ) ↦ f (x + t • (x - y)))
      (FourierTransform.fourierInv_fourier_eq (F := 𝓢(CoordinateSpace d, ℂ)) u)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
    refine (integral_congr_ae (.of_forall fun ζ ↦ ?_)).trans hinv
    have harg : -L.flip ζ y + ⟪ζ, x + t • x⟫_ℝ = ⟪ζ, x + t • (x - y)⟫_ℝ := by
      simp only [L, LinearMap.flip_apply, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
        inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_comm y ζ]
      ring
    simp only [g, ← mul_smul, ← AddChar.map_add_eq_mul, harg]
  rw [integral_congr_ae (.of_forall hlhs), hflip]
  exact integral_congr_ae (.of_forall hrhs)

private theorem integrable_fourier_phase_prod {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (h u : 𝓢(CoordinateSpace d, ℂ)) (x : CoordinateSpace d) :
    Integrable (fun p : CoordinateSpace d × ℝ ↦ (g p.2 : ℂ) *
        ((𝐞 ⟪p.1, x⟫_ℝ : ℂ) * ((𝐞 (p.2 * ⟪p.1, x⟫_ℝ) : ℂ) *
          (∫ y, (𝐞 (-⟪y, p.2 • p.1⟫_ℝ) : ℂ) * h y) * 𝓕 u p.1)))
      (volume.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have hg_int : Integrable (fun t : ℝ ↦ (g t : ℂ)) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (Complex.continuous_ofReal.comp hg).continuousOn.integrableOn_compact isCompact_Icc
  have hbase : Integrable (fun p : CoordinateSpace d × ℝ ↦
      (𝓕 u : 𝓢(CoordinateSpace d, ℂ)) p.1 * (g p.2 : ℂ))
      (volume.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    (𝓕 u : 𝓢(CoordinateSpace d, ℂ)).integrable.mul_prod hg_int
  have hfh := hbase.bdd_mul
    (f := fun p : CoordinateSpace d × ℝ ↦ (𝓕 h : 𝓢(CoordinateSpace d, ℂ)) (p.2 • p.1))
    (c := ∫ y, ‖h y‖)
    ((𝓕 h : 𝓢(CoordinateSpace d, ℂ)).continuous.comp
      (continuous_snd.smul continuous_fst)).aestronglyMeasurable
    (.of_forall fun p ↦ by
      rw [SchwartzMap.fourier_coe]
      exact Real.norm_fourier_le_integral_norm h (p.2 • p.1))
  have hph := (hfh.fourierChar_smul (φ := fun p : CoordinateSpace d × ℝ ↦ p.2 * ⟪p.1, x⟫_ℝ)
      (by fun_prop)).fourierChar_smul
    (φ := fun p : CoordinateSpace d × ℝ ↦ ⟪p.1, x⟫_ℝ) (by fun_prop)
  refine hph.congr (.of_forall fun p ↦ ?_)
  have hfeq : ∫ y, (𝐞 (-⟪y, p.2 • p.1⟫_ℝ) : ℂ) * h y =
      (𝓕 h : 𝓢(CoordinateSpace d, ℂ)) (p.2 • p.1) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    exact integral_congr_ae (.of_forall fun y ↦ by simp only [Circle.smul_def, smul_eq_mul])
  dsimp only
  simp only [Circle.smul_def, smul_eq_mul, hfeq]
  ring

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
    rw [phaseKernel, hphase]
    congr 1
    simp only [Φ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0, harg,
      SchwartzMap.fourier_coe, Real.fourier_eq]
    exact integral_congr_ae (.of_forall fun y ↦ by simp only [Circle.smul_def, smul_eq_mul])
  rw [quantizeSchwartzValue_def]
  have hpull : ∀ ζ : CoordinateSpace d,
      𝐞 ⟪ζ, x⟫_ℝ • bogovskiiCoeff g Φ (x, (2 * π) • ζ) (𝓕 u ζ) =
      ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) *
        ((𝐞 ⟪ζ, x⟫_ℝ : ℂ) *
          ((𝐞 (t * ⟪ζ, x⟫_ℝ) : ℂ) * (∫ y, (𝐞 (-⟪y, t • ζ⟫_ℝ) : ℂ) * h y) * 𝓕 u ζ)) :=
    fun ζ ↦ by
      simp only [Circle.smul_def, smul_eq_mul, bogovskiiCoeff, smul_apply,
        ContinuousLinearMap.id_apply]
      rw [← integral_mul_const, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [hfeq t ζ]; ring
  simp_rw [hpull]
  rw [integral_integral_swap (integrable_fourier_phase_prod hg h u x)]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
    rw [integral_const_mul, integral_fourier_phase_mul_eq]

/-! ### `L²` bound on the second near-field term via `FourierSchur` -/

private theorem bogovskiiKernel_integral_eq_prod_subtype {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (h u : 𝓢(CoordinateSpace d, ℂ)) (hhc : HasCompactSupport h) (x : CoordinateSpace d) :
    ∫ t in Icc (0 : ℝ) 1, (g t : ℂ) * ∫ y, h y * u (x + t • (x - y)) =
      ∫ p : Icc (0 : ℝ) 1 × tsupport h,
        (g p.1.val * 1) • (h p.2.val * u (x + p.1.val • (x - p.2.val)))
        ∂((Measure.comap Subtype.val volume).prod (Measure.comap Subtype.val volume)) := by
  let ν₁ : Measure (Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  let ν₂ : Measure (tsupport h) := Measure.comap Subtype.val volume
  have : CompactSpace (tsupport h) := isCompact_iff_compactSpace.mp hhc.isCompact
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
      = eLpNorm ((∂_{(EuclideanSpace.single k 1 : CoordinateSpace d)} v :
            𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) 2 volume :=
          congrArg (fun f ↦ eLpNorm f 2 volume) <|
            funext fun x ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv _ v x).symm
    _ ≤ ENNReal.ofReal (2 * π * ‖(EuclideanSpace.single k (1 : ℝ) : CoordinateSpace d)‖) *
          eLpNorm (fun ξ ↦ ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2)) • (𝓕 v : 𝓢(CoordinateSpace d, ℂ)) ξ)
            2 volume :=
        v.eLpNorm_lineDerivOp_le_eLpNorm_one_add_norm_sq_rpow_smul_fourier _
    _ = ENNReal.ofReal (2 * π) *
          eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • 𝓕 v ξ) 2 volume := by
        simp [EuclideanSpace.single, PiLp.norm_single]
    _ ≤ ENNReal.ofReal (2 * π) * (ENNReal.ofReal (C₀ * 1) * eLpNorm u 2 volume) :=
        mul_le_mul_right (by
          rw [← u.integrable.eLpNorm_fourier_two_eq (u.memLp 2 two_ne_zero),
            ← SchwartzMap.fourier_coe]
          have hfv (ξ : CoordinateSpace d) : (𝓕 v : 𝓢(CoordinateSpace d, ℂ)) ξ =
              𝓕 (fun x ↦ ψ x • quantizeSchwartzValue (bogovskiiCoeff g Φ) u x) ξ := by
            rw [← hveq, ← SchwartzMap.fourier_coe]
          simp_rw [hfv]
          simpa only [h', zero_div, Real.rpow_zero, Complex.ofReal_one, one_smul] using hbd) _
    _ = ENNReal.ofReal (2 * π * C₀) * eLpNorm u 2 volume := by
        rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

private theorem continuous_integral_mul_comp {d : ℕ}
    (v u : 𝓢(CoordinateSpace d, ℂ)) (hv : HasCompactSupport v) (x : CoordinateSpace d) :
    Continuous fun t : ℝ ↦ ∫ y, v y * u (x + t • (x - y)) :=
  continuous_integral_of_compact_support volume hv.isCompact
    (F := fun t y ↦ v y * u (x + t • (x - y)))
    (by have := v.continuous; have := u.continuous; unfold Function.uncurry; fun_prop)
    fun _ _ h ↦ by_contra fun hy ↦ h (by simp [image_eq_zero_of_notMem_tsupport hy])

private theorem integral_bogovskiiNearField_coord_shift {d : ℕ}
    {w f : CoordinateSpace d → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hf : ContDiff ℝ ∞ f) (j : Fin d) (x : CoordinateSpace d) :
    ((Measure.bogovskiiNearField volume w f x) j : ℂ) =
      ∫ t in Icc (0 : ℝ) 1, ∫ y,
        (((w y * f (y + (t + 1) • (x - y)) * (t + 1) ^ (d - 1)) * (x - y) j : ℝ) : ℂ) := by
  have hint_prod :=
    (volume : Measure (CoordinateSpace d)).integrable_bogovskiiNearField_integrand
      hw.continuous hwc hf.continuous x
  let P : CoordinateSpace d →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hP (v : CoordinateSpace d) : P v = (v j : ℂ) := by
    simp [P, EuclideanSpace.proj, PiLp.proj_apply]
  have hproj_int : ((Measure.bogovskiiNearField volume w f x) j : ℂ) =
      ∫ s in Icc (1 : ℝ) 2, ∫ y,
        (((w y * f (y + s • (x - y)) * s ^ (d - 1)) * (x - y) j : ℝ) : ℂ) := by
    rw [← hP, Measure.bogovskiiNearField_def, ← P.integral_comp_comm hint_prod,
      integral_prod_symm _ (P.integrable_comp hint_prod)]
    simp only [hP, PiLp.smul_apply, smul_eq_mul, finrank_euclideanSpace_fin]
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
    ((Measure.bogovskiiNearField volume w f x) j : ℂ) =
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
  have hw₀ (z : CoordinateSpace d) : w₀ z = (w z : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun (hwc.comp_left Complex.ofReal_zero)
      (Complex.ofRealCLM.contDiff.comp hw) z
  have hw₁ (z : CoordinateSpace d) : w₁ z = ((w z * z j : ℝ) : ℂ) := by
    have := HasCompactSupport.toSchwartzMap_toFun (hwc.mul_right.comp_left Complex.ofReal_zero)
      (Complex.ofRealCLM.contDiff.comp (hw.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)) z
    simp [w₁, EuclideanSpace.proj]
  have hu (z : CoordinateSpace d) : u z = (f z : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun (hfc.comp_left Complex.ofReal_zero)
      (Complex.ofRealCLM.contDiff.comp hf) z
  simp only [harg, PiLp.sub_apply, hw₀, hw₁, hu, g,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_one]
  ring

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
      ((fderiv ℝ (Measure.bogovskiiNearField volume w f) x (EuclideanSpace.single k 1)) j : ℂ) := by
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
      fun y ↦ ((Measure.bogovskiiNearField volume w f y) j : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (ε₂ := b.rIn) (by linarith) hx)]
      with y hy
    rw [show b y = 1 from b.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul, one_smul]
    exact (bogovskiiNearField_coord_eq_sub_quantize hw hwc hf hfc j y).symm
  rw [hev.fderiv_eq]
  have hfn : (fun y ↦ ((Measure.bogovskiiNearField volume w f y) j : ℂ)) =
      ⇑Complex.ofRealCLM ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘
        Measure.bogovskiiNearField volume w f := by
    funext y
    rw [Function.comp_apply, Function.comp_apply, Complex.ofRealCLM_apply, PiLp.proj_apply]
  have hd := ((volume : Measure (CoordinateSpace d)).hasFDerivAt_bogovskiiNearField
    hw.continuous hwc (hf.of_le (by simp)) x).differentiableAt.hasFDerivAt
  rw [hfn, (Complex.ofRealCLM.hasFDerivAt.comp x
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hd)).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    PiLp.proj_apply]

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
    eLpNorm (fun x ↦ (fderiv ℝ (Measure.bogovskiiNearField volume w f) x
        (EuclideanSpace.single k 1)) j) 2 (volume.restrict (closedBall 0 R)) ≤
      ENNReal.ofReal (C₁ + C₂) * eLpNorm f 2 volume := by
  have hm_jk : AEStronglyMeasurable (fun x ↦
      (fderiv ℝ (Measure.bogovskiiNearField volume w f) x (EuclideanSpace.single k 1)) j)
      (volume.restrict (closedBall 0 R)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      ((ContinuousLinearMap.measurable_apply _).comp
        (measurable_fderiv ℝ (Measure.bogovskiiNearField volume w f)))).stronglyMeasurable)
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
    rw [← Complex.norm_real,
      ← fderiv_bogovskiiNearField_coord_eq_sub hw hwc hf hfc b hb j k hx]
  · rw [ENNReal.ofReal_add hC₁ hC₂, add_mul]
    exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add hb₁ hb₂)

private theorem eLpNorm_fderiv_bogovskiiNearField_right_le {d : ℕ}
    {w : CoordinateSpace d → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : CoordinateSpace d → ℝ,
      ContDiff ℝ ∞ f → tsupport f ⊆ closedBall 0 R →
      eLpNorm (fderiv ℝ (Measure.bogovskiiNearField volume w f)) 2
          (volume.restrict (closedBall 0 R)) ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  let b : ContDiffBump (0 : CoordinateSpace d) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ (d - 1)
  have hg : Continuous g := by fun_prop
  have hproj (j : Fin d) := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff (n := ∞)
  let w₀ : 𝓢(CoordinateSpace d, ℂ) := (hwc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hw)
  let w₁ : Fin d → 𝓢(CoordinateSpace d, ℂ) := fun j ↦
    (hwc.mul_right.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hw.mul (hproj j)))
  choose C₁ hC₁ hb₁ using fun j : Fin d ↦ eLpNorm_fderiv_smul_quantize_bogovskiiCoeff_le
    (b.contDiff.mul (hproj j)) b.hasCompactSupport.mul_right hg w₀
    (hwc.comp_left Complex.ofReal_zero)
  choose C₂ hC₂ hb₂ using fun j : Fin d ↦ eLpNorm_fderiv_smul_quantize_bogovskiiCoeff_le
    b.contDiff b.hasCompactSupport hg (w₁ j) (hwc.mul_right.comp_left Complex.ofReal_zero)
  refine ⟨∑ _k : Fin d, ∑ j : Fin d, (C₁ j + C₂ j),
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ add_nonneg (hC₁ j) (hC₂ j),
    fun f hf hfs ↦ ?_⟩
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport f) hfs
  let u : 𝓢(CoordinateSpace d, ℂ) := (hfc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf)
  have huf : eLpNorm u 2 volume = eLpNorm f 2 volume := eLpNorm_congr_norm_ae
    u.continuous.aestronglyMeasurable hf.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [show u x = (f x : ℂ) from HasCompactSupport.toSchwartzMap_toFun _ _ x, Complex.norm_real])
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hcoef (k j : Fin d) : ‖(e.toBasis.coord k).toContinuousLinearMap‖ₑ * ‖e.toBasis j‖ₑ ≤ 1 := by
    simp only [e, ← ofReal_norm, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single, PiLp.norm_single, norm_one, ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_le_one.2 (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [EuclideanSpace.basisFun_repr, one_mul] using PiLp.norm_apply_le v k)
  refine (e.toBasis.eLpNorm_le_sum_sum_enorm_mul_eLpNorm_coord_apply e.toBasis
    (measurable_fderiv ℝ _).stronglyMeasurable.aestronglyMeasurable).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
      add_nonneg (hC₁ j) (hC₂ j), Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ add_nonneg (hC₁ j) (hC₂ j), Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦
    ((mul_le_mul_left (hcoef k j) _).trans_eq (one_mul _)).trans ?_
  rw [show (fun x ↦ e.toBasis.coord j
      (fderiv ℝ (Measure.bogovskiiNearField volume w f) x (e.toBasis k))) =
    fun x ↦ (fderiv ℝ (Measure.bogovskiiNearField volume w f) x
      (EuclideanSpace.single k 1)) j from funext fun x ↦ by
    simp [e, Module.Basis.coord_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]]
  exact eLpNorm_fderiv_bogovskiiNearField_right_coord_le hw hwc hf hfc (hC₁ j) (hC₂ j)
    b rfl j k (huf ▸ hb₁ j u k) (huf ▸ hb₂ j u k)

/-! ### `L²` bound on the first near-field term -/

private theorem norm_left_kernel_le {d : ℕ} {w : CoordinateSpace d → ℝ}
    {f : CoordinateSpace d → ℝ} {R Mw Mdw : ℝ}
    (hMw : ∀ z, ‖w z‖ ≤ Mw) (hMdw : ∀ z, ‖fderiv ℝ w z‖ ≤ Mdw)
    {x y : CoordinateSpace d} (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R)
    {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    ‖(f y * s ^ (d - 1)) •
      (w (y + s • (x - y)) • ContinuousLinearMap.id ℝ _ +
        (s • fderiv ℝ w (y + s • (x - y))).smulRight (x - y))‖ ≤
      ((2 : ℝ) ^ (d - 1) * (Mw + 2 * Mdw * (2 * R))) * ‖f y‖ := by
  have hMdw0 : 0 ≤ Mdw := (norm_nonneg _).trans (hMdw 0)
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
    {x : CoordinateSpace d} (hx : x ∈ closedBall 0 R) :
    ‖fderiv ℝ (Measure.bogovskiiNearField volume f w) x‖ ≤
      ((2 : ℝ) ^ (d - 1) * (Mw + 2 * Mdw * (2 * R))) * ∫ y in closedBall 0 R, ‖f y‖ := by
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport f) hfs
  let B : ℝ := (2 : ℝ) ^ (d - 1) * (Mw + 2 * Mdw * (2 * R))
  rw [((volume : Measure (CoordinateSpace d)).hasFDerivAt_bogovskiiNearField
    hf.continuous hfc (hw.of_le (by simp)) x).fderiv]
  simp only [finrank_euclideanSpace_fin]
  have hdom : Integrable (fun p : CoordinateSpace d × ℝ ↦ B * ‖f p.1‖)
      (volume.prod (volume.restrict (Icc (1 : ℝ) 2))) :=
    ((hf.continuous.norm.integrable_of_hasCompactSupport hfc.norm).const_mul B).comp_fst
      (volume.restrict (Icc (1 : ℝ) 2))
  have hpt : ∀ᵐ p : CoordinateSpace d × ℝ ∂(volume.prod (volume.restrict (Icc (1 : ℝ) 2))),
      ‖(f p.1 * p.2 ^ (d - 1)) •
        (w (p.1 + p.2 • (x - p.1)) • ContinuousLinearMap.id ℝ _ +
          (p.2 • fderiv ℝ w (p.1 + p.2 • (x - p.1))).smulRight (x - p.1))‖ ≤ B * ‖f p.1‖ := by
    filter_upwards [ae_of_ae_snd (ae_restrict_mem measurableSet_Icc)] with p hp
    by_cases hy : p.1 ∈ closedBall (0 : CoordinateSpace d) R
    · exact norm_left_kernel_le hMw hMdw hx hy hp
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hfs h), zero_mul, norm_smul,
        norm_zero, zero_mul, mul_zero]
  have hmass : (volume.restrict (Icc (1 : ℝ) 2)).real univ = 1 := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    norm_num
  have hsupp : ∫ y in closedBall 0 R, ‖f y‖ = ∫ y, ‖f y‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hfs h), norm_zero]
  refine (norm_integral_le_of_norm_le hdom hpt).trans_eq ?_
  rw [integral_fun_fst (f := fun y ↦ B * ‖f y‖), hmass, one_smul, integral_const_mul, hsupp]

private theorem eLpNorm_fderiv_bogovskiiNearField_left_le {d : ℕ}
    {w : CoordinateSpace d → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : CoordinateSpace d → ℝ,
      ContDiff ℝ ∞ f → tsupport f ⊆ closedBall 0 R →
      eLpNorm (fderiv ℝ (Measure.bogovskiiNearField volume f w)) 2
          (volume.restrict (closedBall 0 R)) ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  obtain ⟨Mw, hw_le⟩ := hw.continuous.bounded_above_of_compact_support hwc
  obtain ⟨Mdw, hdw_le⟩ := (hw.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hwc.fderiv ℝ)
  have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans (hw_le 0)
  have hMdw0 : 0 ≤ Mdw := (norm_nonneg _).trans (hdw_le 0)
  let B : ℝ := (2 : ℝ) ^ (d - 1) * (Mw + 2 * Mdw * (2 * R))
  let sR : Set (CoordinateSpace d) := closedBall 0 R
  let V : ℝ := volume.real sR
  refine ⟨B * V, by positivity, fun f hf hfs ↦ ?_⟩
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport f) hfs
  have hL2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hvol_lt : volume sR < ⊤ := (isCompact_closedBall (0 : CoordinateSpace d) R).measure_lt_top
  have hint_f : ∫ y in sR, ‖f y‖ ≤ √V * (eLpNorm f 2 volume).toReal := by
    simpa only [Measure.restrict_univ,
      integral_norm_sq_eq_toReal_eLpNorm_sq hf.continuous.aestronglyMeasurable,
      Real.sqrt_sq ENNReal.toReal_nonneg] using
      setIntegral_norm_le_sqrt_mul_sqrt hvol_lt.ne (subset_univ _)
        hL2.norm.integrable_sq.integrableOn
  let hc : ℝ := B * (√V * (eLpNorm f 2 volume).toReal)
  have hhc0 : 0 ≤ hc := by positivity
  have hae : ∀ᵐ x ∂volume.restrict sR,
      ‖fderiv ℝ (Measure.bogovskiiNearField volume f w) x‖ ≤ ‖hc‖ :=
    (ae_restrict_mem measurableSet_closedBall).mono fun x hx ↦
      (norm_fderiv_bogovskiiNearField_left_le hw hf hfs hw_le hdw_le hx).trans
        ((mul_le_mul_of_nonneg_left hint_f (by positivity)).trans (le_abs_self hc))
  have hpow : (volume sR) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (√V) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
      ofReal_measureReal hvol_lt.ne]
  have hf_eq : eLpNorm f 2 volume = ENNReal.ofReal (eLpNorm f 2 volume).toReal :=
    (ENNReal.ofReal_toReal hL2.eLpNorm_ne_top).symm
  have hreal : hc * √V = B * V * (eLpNorm f 2 volume).toReal :=
    calc hc * √V
        = B * (√V * √V) * (eLpNorm f 2 volume).toReal := by dsimp [hc]; ring
      _ = B * V * (eLpNorm f 2 volume).toReal := by rw [Real.mul_self_sqrt measureReal_nonneg]
  calc eLpNorm (fderiv ℝ (Measure.bogovskiiNearField volume f w)) 2 (volume.restrict sR)
      ≤ eLpNorm (fun _ : CoordinateSpace d ↦ hc) 2 (volume.restrict sR) :=
        eLpNorm_mono_ae (measurable_fderiv ℝ _).stronglyMeasurable.aestronglyMeasurable hae
    _ = ENNReal.ofReal (hc * √V) := by
        rw [eLpNorm_const' hc two_ne_zero ENNReal.ofNat_ne_top, Measure.restrict_apply_univ,
          ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal hhc0, hpow, ENNReal.ofReal_mul hhc0]
    _ = ENNReal.ofReal (B * V) * eLpNorm f 2 volume := by
        rw [hreal, ENNReal.ofReal_mul (by positivity), ← hf_eq]

/-! ### The `L² → H¹` derivative estimate for Bogovskii's field -/

end TauCeti

namespace ContDiff

open MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal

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
      fderiv ℝ (Measure.bogovskiiNearField volume f w) -
        fderiv ℝ (Measure.bogovskiiNearField volume w f) :=
    funext fun x ↦
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).hasFDerivAt_bogovskiiField
        (hw.of_le (by simp)) hwc (hf.of_le (by simp)) hfc x).fderiv
  rw [← eLpNorm_restrict_eq_of_support_subset
      (measurable_fderiv ℝ _).stronglyMeasurable.aestronglyMeasurable
      ((support_fderiv_subset ℝ).trans hsupp), hfderiv]
  calc eLpNorm (fderiv ℝ (Measure.bogovskiiNearField volume f w) -
          fderiv ℝ (Measure.bogovskiiNearField volume w f)) 2 (volume.restrict (closedBall 0 R))
      ≤ eLpNorm (fderiv ℝ (Measure.bogovskiiNearField volume f w)) 2
            (volume.restrict (closedBall 0 R)) +
          eLpNorm (fderiv ℝ (Measure.bogovskiiNearField volume w f)) 2
            (volume.restrict (closedBall 0 R)) :=
        eLpNorm_sub_le (by norm_num)
    _ ≤ ENNReal.ofReal C₁ * eLpNorm f 2 volume + ENNReal.ofReal C₂ * eLpNorm f 2 volume :=
        add_le_add (hleft f hf (hfs.trans hsR)) (hright f hf (hfs.trans hsR))
    _ = ENNReal.ofReal (C₁ + C₂) * eLpNorm f 2 volume := by
        rw [← add_mul, ENNReal.ofReal_add hC₁ hC₂]

end ContDiff
