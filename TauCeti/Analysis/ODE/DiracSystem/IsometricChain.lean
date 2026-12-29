/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.DeBranges
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Weight
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Reflection
import TauCeti.Analysis.ODE.DiracSystem.RealAxis
import TauCeti.Analysis.ODE.DiracSystem.ChainRule
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Product
import TauCeti.Analysis.Complex.DeBranges.Boundary
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The isometric chain of Dirac de Branges spaces

For a function in the Paley–Wiener space of bandwidth `s`, the Neumann and Dirichlet
de Branges norms are each independent of the endpoint `t ≥ s`. This lets one compute
the norm against the spectral density of any sufficiently long truncation.

The variation of the reciprocal square weight integrates to zero against `|F|²`:
at each intermediate time the two quotients of `F` and its reflection by the
Hermite–Biehler function are in the upper half-plane Hardy space H².

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*,
  Ann. of Math. 199 (2024), §2 (the isometric chain).
* R. Romanov, *Canonical systems and de Branges spaces*, arXiv:1408.6022, Theorem 16.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace TauCeti

variable {q : ℝ → ℂ} {s t : ℝ} {F : ℂ → ℂ}

/-- The real part of the weighted Hardy product vanishes after integration. -/
private theorem integral_weight_variation_eq_zero {E : ℂ → ℂ}
    (hF : MemDeBranges E F) (hE : Differentiable ℂ E) (c : ℂ) :
    ∫ x : ℝ, ‖F x‖ ^ 2 * (c / E x ^ 2).re = 0 := by
  let G := fun x : ℝ ↦ F x / E x * (conj (F (conj (x : ℂ))) / E x)
  have hG : Integrable G :=
    (hF.memLp_div_ofReal hE).integrable_mul (hF.conj.memLp_div_ofReal hE)
  have hzero : ∫ x, G x = 0 :=
    hF.memUpperHalfPlaneHardy_div.integral_mul_eq_zero hF.conj.memUpperHalfPlaneHardy_div
      (hF.ae_tendsto_div hE) (hF.conj.ae_tendsto_div hE)
  calc
    _ = ∫ x, reCLM (c * G x) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have h : c * G x = (↑(‖F x‖ ^ 2) : ℂ) * (c / E x ^ 2) := by
        simp only [G, conj_ofReal, div_mul_div_comm, mul_conj', ofReal_pow, sq (E x)]
        ring
      dsimp only
      rw [h, reCLM_apply, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    _ = 0 := by rw [reCLM.integral_comp_comm (hG.const_mul c), integral_const_mul, hzero,
      mul_zero, map_zero]

/-- Joint integrability on the time strip, using the uniform lower bound for `|E|`. -/
private theorem integrable_weight_variation (hq : IntegrableOn q (Icc 0 t))
    (hs : 0 ≤ s) (hst : s ≤ t) (hF : F ∈ paleyWienerSpace s hs) :
    Integrable (fun p : ℝ × ℝ ↦ ‖F p.2‖ ^ 2 * (q p.1 / diracHermiteBiehler q p.1 p.2 ^ 2).re)
      ((volume.restrict (uIoc s t)).prod volume) := by
  rw [uIoc_of_le hst]
  have hsub : Ioc s t ⊆ Icc 0 t := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs)
  have hq' := hq.mono_set hsub
  have hF' : MemLp (fun x : ℝ ↦ F x) 2 := by
    obtain ⟨φ, hφ, rfl⟩ := (mem_paleyWienerSpace_iff hs).mp hF
    exact memLp_paleyWienerFunction hs hφ
  let M := Real.exp (-(∫ r in (0 : ℝ)..t, ‖q r‖))
  have hE : ContinuousOn (fun p : ℝ × ℝ ↦ diracHermiteBiehler q p.1 p.2)
      (Ioc s t ×ˢ univ) :=
    (continuousOn_diracHermiteBiehler_prod hq).comp
      (continuous_fst.prodMk (continuous_ofReal.comp continuous_snd)).continuousOn
      (fun _ hp ↦ ⟨hsub hp.1, mem_univ _⟩)
  apply ((hq'.norm.mul_prod hF'.norm.integrable_sq).div_const (M ^ 2)).mono'
  · have hm := hE.aestronglyMeasurable (μ := volume.prod volume)
        (measurableSet_Ioc.prod MeasurableSet.univ)
    rw [← Measure.restrict_prod_eq_prod_univ] at hm
    exact ((hF'.norm.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).pow 2).mul
        (((hq'.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).div₀ (hm.pow 2)).re)
  · rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
    obtain ⟨hr, hrt⟩ := hsub hp.1
    have hle := intervalIntegral.integral_mono_interval le_rfl hr hrt
      (.of_forall fun _ ↦ norm_nonneg _) ((intervalIntegrable_iff_integrableOn_Icc_of_le
        (hs.trans hst)).mpr hq.norm)
    have hlow := exp_neg_le_norm_diracHermiteBiehler_ofReal
      (uIcc_of_le hr ▸ hq.mono_set (Icc_subset_Icc_right hrt)) p.2
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hr fun _ _ ↦ norm_nonneg _)] at hlow
    have hM : M ≤ ‖diracHermiteBiehler q p.1 p.2‖ :=
      (Real.exp_le_exp.mpr (neg_le_neg hle)).trans hlow
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
    refine (mul_le_mul_of_nonneg_left (abs_re_le_norm _) (sq_nonneg _)).trans ?_
    rw [norm_div, norm_pow, ← mul_div_assoc, mul_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by unfold M; positivity)
      (pow_le_pow_left₀ (Real.exp_pos _).le hM 2)

/-- Integrating the weight variation against a fixed band-limited function gives zero. -/
private theorem integral_norm_div_sq_eq (hq : LocallyIntegrableOn q (Ici 0))
    (hs : 0 ≤ s) (hst : s ≤ t) (hF : F ∈ paleyWienerSpace s hs) :
    ∫ x : ℝ, ‖F x / diracHermiteBiehler q t x‖ ^ 2 =
      ∫ x : ℝ, ‖F x / diracHermiteBiehler q s x‖ ^ 2 := by
  have ht := hs.trans hst
  have hmem {r : ℝ} (hr : s ≤ r) :=
    (memDeBranges_diracHermiteBiehler_iff (hq.integrableOn_Icc_of_Ici r) (hs.trans hr)).2
      (paleyWienerSpace_mono hs (hs.trans hr) hr hF)
  have hd {r : ℝ} (hr : 0 ≤ r) :=
    differentiable_diracHermiteBiehler (uIcc_of_le hr ▸ hq.integrableOn_Icc_of_Ici r)
  let V := fun r (x : ℝ) ↦ ‖F x‖ ^ 2 * (q r / diracHermiteBiehler q r x ^ 2).re
  have hswap := intervalIntegral_integral_swap (f := V)
    (integrable_weight_variation (hq.integrableOn_Icc_of_Ici t) hs hst hF)
  have hz : (∫ r in s..t, ∫ x, V r x) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_).trans (by simp)
    intro r hr
    rw [uIcc_of_le hst] at hr
    exact integral_weight_variation_eq_zero (hmem hr.1) (hd (hs.trans hr.1)) (q r)
  apply sub_eq_zero.mp
  rw [← integral_sub ((hmem hst).memLp_div_ofReal (hd ht)).norm.integrable_sq
    ((hmem le_rfl).memLp_div_ofReal (hd hs)).norm.integrable_sq]
  calc
    _ = -2 * ∫ x, ∫ r in s..t, V r x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [V]
      simp only [norm_div, div_pow]
      rw [div_eq_mul_inv, div_eq_mul_inv (‖F x‖ ^ 2), ← mul_sub]
      rw [inv_norm_sq_diracHermiteBiehler_sub_eq_integral hq hs ht,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    _ = 0 := by rw [← hswap, hz, mul_zero]

/-- At time `r ≤ t`, cutting off the potential at `t` preserves both boundary weights. -/
private theorem norm_indicator_eq {r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (x : ℝ) :
    ‖diracHermiteBiehler ((Icc 0 t).indicator q) r x‖ = ‖diracHermiteBiehler q r x‖ ∧
    ‖diracHermiteBiehlerDirichlet ((Icc 0 t).indicator q) r x‖ =
      ‖diracHermiteBiehlerDirichlet q r x‖ := by
  have h : uIoc 0 r ⊆ Icc 0 t := by
    rw [uIoc_of_le hr]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hrt)
  simp only [diracHermiteBiehler_def, diracHermiteBiehlerDirichlet_def,
    diracFundamentalMatrix_indicator_of_uIoc_subset h, and_self]

/-- Transfer the integral identity to either column using the boundary modulus of the
truncated system. The Dirichlet column corresponds to negating its potential. -/
private theorem deBrangesNorm_eq_of_boundary_modulus {H : ℝ → ℂ → ℂ}
    (hq : LocallyIntegrableOn q (Ici 0)) (hs : 0 ≤ s) (hst : s ≤ t)
    (hF : F ∈ paleyWienerSpace s hs)
    (hH : ∀ r ∈ Icc s t, MemDeBranges (H r) F ∧ Differentiable ℂ (H r) ∧
      ∀ x : ℝ, ‖diracHermiteBiehler q r x‖ = ‖H r x‖) :
    deBrangesNorm (H t) F = deBrangesNorm (H s) F := by
  have heq {r : ℝ} (hr : r ∈ Icc s t) :
      deBrangesNorm (H r) F ^ 2 = ∫ x : ℝ, ‖F x / diracHermiteBiehler q r x‖ ^ 2 := by
    obtain ⟨hmem, hd, hn⟩ := hH r hr
    rw [hmem.deBrangesNorm_eq_eLpNorm hd, ← integral_norm_sq_eq_toReal_eLpNorm_sq
      (hmem.memLp_div_ofReal hd).aestronglyMeasurable]
    simp only [norm_div, hn]
  apply (sq_eq_sq₀ (deBrangesNorm_nonneg _ _) (deBrangesNorm_nonneg _ _)).mp
  rw [heq (right_mem_Icc.mpr hst), heq (left_mem_Icc.mpr hst)]
  exact integral_norm_div_sq_eq hq hs hst hF

/-- The Neumann de Branges norm of a function of bandwidth `s` is unchanged at time `t ≥ s`. -/
theorem deBrangesNorm_diracHermiteBiehler_eq (hq : IntegrableOn q (Icc 0 t))
    (hs : 0 ≤ s) (hst : s ≤ t) (hF : F ∈ paleyWienerSpace s hs) :
    deBrangesNorm (diracHermiteBiehler q t) F = deBrangesNorm (diracHermiteBiehler q s) F := by
  have hQ : LocallyIntegrableOn ((Icc 0 t).indicator q) (Ici 0) :=
    hq.locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet
  apply deBrangesNorm_eq_of_boundary_modulus hQ hs hst hF
  intro r hr
  have hr₀ := hs.trans hr.1
  have hqr := hq.mono_set (Icc_subset_Icc_right hr.2)
  exact ⟨(memDeBranges_diracHermiteBiehler_iff hqr hr₀).2
    (paleyWienerSpace_mono hs hr₀ hr.1 hF),
    differentiable_diracHermiteBiehler (uIcc_of_le hr₀ ▸ hqr),
    fun x ↦ (norm_indicator_eq hr₀ hr.2 x).1⟩

/-- The Dirichlet de Branges norm of a function of bandwidth `s` is unchanged at time `t ≥ s`. -/
theorem deBrangesNorm_diracHermiteBiehlerDirichlet_eq (hq : IntegrableOn q (Icc 0 t))
    (hs : 0 ≤ s) (hst : s ≤ t) (hF : F ∈ paleyWienerSpace s hs) :
    deBrangesNorm (diracHermiteBiehlerDirichlet q t) F =
      deBrangesNorm (diracHermiteBiehlerDirichlet q s) F := by
  let Q := (Icc 0 t).indicator q
  have hQ : LocallyIntegrableOn Q (Ici 0) :=
    hq.locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet
  apply deBrangesNorm_eq_of_boundary_modulus hQ.neg hs hst hF
  intro r hr
  have hr₀ := hs.trans hr.1
  have hqr := hq.mono_set (Icc_subset_Icc_right hr.2)
  refine ⟨(memDeBranges_diracHermiteBiehlerDirichlet_iff hqr hr₀).2
    (paleyWienerSpace_mono hs hr₀ hr.1 hF),
    differentiable_diracHermiteBiehlerDirichlet (uIcc_of_le hr₀ ▸ hqr), ?_⟩
  intro x
  rw [diracHermiteBiehler_neg_potential hQ hr₀, norm_mul, norm_I, one_mul]
  exact (norm_indicator_eq hr₀ hr.2 x).2

end TauCeti
