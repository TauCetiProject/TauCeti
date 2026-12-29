/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.DeBranges.Inclusion
public import TauCeti.Analysis.ODE.DiracSystem.DeBranges
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.DeBranges.Boundary
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Multiplier
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Product
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Bounds
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Reflection
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Weight
import TauCeti.Analysis.ODE.DiracSystem.ZeroFree
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The isometric chain of de Branges spaces of a Dirac system

Let `q` be integrable on `[0, t]`, and let `E(r, ·)` and `E~(r, ·)` be the Hermite–Biehler
functions of the Dirac system with potential `q` at time `r`
(`TauCeti.diracHermiteBiehler`, `TauCeti.diracHermiteBiehlerDirichlet`). As sets,
`B(E(r, ·)) = B(E~(r, ·)) = PW_r`, so these spaces increase with `r`. The inclusions are isometric:
for `0 ≤ s ≤ t` and `F ∈ PW_s`,

`‖F‖_{B(E(t,·))} = ‖F‖_{B(E(s,·))}` and `‖F‖_{B(E~(t,·))} = ‖F‖_{B(E~(s,·))}`

(`TauCeti.deBrangesNorm_diracHermiteBiehler_eq_of_mem_paleyWienerSpace`,
`TauCeti.deBrangesNorm_diracHermiteBiehlerDirichlet_eq_of_mem_paleyWienerSpace`), although the
weights `|E(t, x)|⁻²` and `|E(s, x)|⁻²` differ. As maps of Hilbert spaces the inclusions are the
linear isometries `TauCeti.diracDeBrangesInclusion` and
`TauCeti.diracDeBrangesInclusionDirichlet`.

For the proof, the weight at a real point `x` changes by
`|E(t, x)|⁻² - |E(s, x)|⁻² = -2 ∫_s^t Re (q(r) / E(r, x)²) dr`
(`TauCeti.inv_norm_sq_diracHermiteBiehler_sub_eq_integral`). Multiplying by
`|F(x)|² = F(x) F#(x)`, integrating over `x` and exchanging the integrals gives

`‖F‖²_{B(E(t,·))} - ‖F‖²_{B(E(s,·))} = -2 ∫_s^t Re (q(r) ∫ (F / E(r, ·)) (F# / E(r, ·)) dx) dr`.

For `r ≥ s` both `F / E(r, ·)` and `F# / E(r, ·)` are in `H²` of the upper half-plane, so the inner
integral is `0` (`TauCeti.MemUpperHalfPlaneHardy.integral_mul_eq_zero`). The statement for `E~`
follows, because `|E~_q| = |E_{-q}|`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* R. Romanov, *Canonical systems and de Branges spaces*, arXiv:1408.6022, Theorem 16.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate Interval

namespace TauCeti

variable {q : ℝ → ℂ} {s t : ℝ} {F : ℂ → ℂ}

section Neumann

/-- On the real line `|E(r, x)| ≥ e^{-∫₀ᵗ|q|}` for all times `r ∈ [0, t]`. -/
private theorem exp_neg_le_norm_diracHermiteBiehler_ofReal (hq : IntegrableOn q (Icc 0 t)) {r : ℝ}
    (hr : r ∈ Icc 0 t) (x : ℝ) :
    Real.exp (-∫ u in (0 : ℝ)..t, ‖q u‖) ≤ ‖diracHermiteBiehler q r x‖ := by
  have h := (norm_diracHermiteBiehler_div_exp_bounds
    (hq.mono_set (Icc_subset_Icc_right hr.2)) hr.1 (z := x) (by simp)).1
  have he : ‖cexp (-I * (r * x))‖ = 1 := by simp [norm_exp]
  rw [norm_div, he, div_one] at h
  refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) h
  exact intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2 (.of_forall fun _ ↦ norm_nonneg _)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (hr.1.trans hr.2)).2 hq.norm)

/-- The function `(r, x) ↦ -2 |F(x)|² Re (q(r) / E(r, x)²)` is integrable on `[s, t] × ℝ`. -/
private theorem integrable_norm_sq_mul_re_div (hq : IntegrableOn q (Icc 0 t)) (hs : 0 ≤ s)
    (hst : s ≤ t) (hFc : Continuous F) (hF : Integrable fun x : ℝ ↦ ‖F x‖ ^ 2) :
    Integrable (Function.uncurry fun r x : ℝ ↦
        ‖F x‖ ^ 2 * (-2 * (q r / diracHermiteBiehler q r x ^ 2).re))
      ((volume.restrict (Ι s t)).prod volume) := by
  set m := ∫ u in (0 : ℝ)..t, ‖q u‖
  have hsub : Ι s t ⊆ Icc 0 t :=
    uIoc_of_le hst ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs)
  have hqst : Integrable q (volume.restrict (Ι s t)) := hq.mono_set hsub
  have hE : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ diracHermiteBiehler q p.1 p.2)
      ((volume.restrict (Ι s t)).prod volume) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ diracHermiteBiehler q p.1 p.2) (Ι s t ×ˢ univ) :=
      (continuousOn_diracHermiteBiehler_prod hq).comp
        (f := fun p : ℝ × ℝ ↦ (p.1, (p.2 : ℂ))) (by fun_prop)
        fun p hp ↦ ⟨hsub hp.1, mem_univ _⟩
    simpa [← Measure.prod_restrict, Measure.restrict_univ] using
      hc.aestronglyMeasurable (μ := volume.prod volume) (measurableSet_uIoc.prod .univ)
  have hFm : Continuous fun p : ℝ × ℝ ↦ ‖F p.2‖ ^ 2 := by fun_prop
  refine ((hqst.norm.mul_const (2 * Real.exp m ^ 2)).mul_prod hF).mono' ?_ ?_
  · refine hFm.aestronglyMeasurable.mul (AEStronglyMeasurable.const_mul ?_ _)
    exact continuous_re.comp_aestronglyMeasurable
      ((hqst.aestronglyMeasurable.comp_fst).div₀ (hE.pow 2))
  · have hr : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ι s t)).prod volume, p.1 ∈ Ι s t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)
    filter_upwards [hr] with p hp
    have hE1 := exp_neg_le_norm_diracHermiteBiehler_ofReal hq (hsub hp) p.2
    have hE2 : ‖q p.1 / diracHermiteBiehler q p.1 p.2 ^ 2‖ ≤ ‖q p.1‖ * Real.exp m ^ 2 := by
      rw [norm_div, norm_pow, div_eq_mul_inv, ← inv_pow]
      gcongr
      rw [← inv_inv (Real.exp m), ← Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hE1
    have hre := (abs_re_le_norm _).trans hE2
    simp only [Function.uncurry_def]
    rw [norm_mul, norm_mul, norm_pow, norm_norm, Real.norm_eq_abs (re _)]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hre (sq_nonneg ‖F p.2‖)]

/-- For `F ∈ PW_r` the integral `∫ |F(x)|² Re (c / E(r, x)²) dx` vanishes: it is the real part of
`c ∫ (F / E(r, ·)) (F# / E(r, ·))`, and both factors are boundary functions of `H²(ℂ₊)`. -/
private theorem integral_norm_sq_mul_re_div_eq_zero (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    (hF : F ∈ paleyWienerSpace t ht) (c : ℂ) :
    ∫ x : ℝ, ‖F x‖ ^ 2 * (-2 * (c / diracHermiteBiehler q t x ^ 2).re) = 0 := by
  have hE := differentiable_diracHermiteBiehler (uIcc_of_le ht ▸ hq)
  have hF1 := (memDeBranges_diracHermiteBiehler_iff hq ht).2 hF
  have hF2 := hF1.conj
  have h0 := hF1.memUpperHalfPlaneHardy_div.integral_mul_eq_zero hF2.memUpperHalfPlaneHardy_div
    (hF1.ae_tendsto_div hE) (hF2.ae_tendsto_div hE)
  have hint := ((hF1.memLp_div_ofReal hE).integrable_mul (hF2.memLp_div_ofReal hE)).const_mul
    (-2 * c)
  have h1 := reCLM.integral_comp_comm hint
  simp only [Pi.mul_apply] at h1
  rw [integral_const_mul, h0, mul_zero, map_zero] at h1
  rw [← h1]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h2 : -2 * c * (F x / diracHermiteBiehler q t x *
      (conj (F (conj (x : ℂ))) / diracHermiteBiehler q t x)) =
      (‖F x‖ ^ 2 * -2 : ℝ) * (c / diracHermiteBiehler q t x ^ 2) := by
    push_cast
    rw [conj_ofReal, ← mul_conj']
    ring
  dsimp only
  rw [h2, reCLM_apply, re_ofReal_mul, mul_assoc]

/-- The isometry for `E` when `q` is locally integrable on `[0, ∞)`. -/
private theorem deBrangesNorm_eq_of_locallyIntegrableOn (hq : LocallyIntegrableOn q (Ici 0))
    (hs : 0 ≤ s) (hst : s ≤ t) (hF : F ∈ paleyWienerSpace s hs) :
    deBrangesNorm (diracHermiteBiehler q t) F = deBrangesNorm (diracHermiteBiehler q s) F := by
  have ht := hs.trans hst
  have hqt : IntegrableOn q (Icc 0 t) := hq.integrableOn_Icc_of_Ici t
  have hqr {r : ℝ} (hr : r ≤ t) : IntegrableOn q (Icc 0 r) :=
    hqt.mono_set (Icc_subset_Icc_right hr)
  have hD {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ t) : Differentiable ℂ (diracHermiteBiehler q r) :=
    differentiable_diracHermiteBiehler (uIcc_of_le h0 ▸ hqr hr)
  have hM {r : ℝ} (hsr : s ≤ r) (hr : r ≤ t) : MemDeBranges (diracHermiteBiehler q r) F :=
    (memDeBranges_diracHermiteBiehler_iff (hqr hr) (hs.trans hsr)).2
      (paleyWienerSpace_mono hs _ hsr hF)
  have hL := (hM le_rfl hst).memLp_div_ofReal (hD hs hst)
  have hL' := (hM hst le_rfl).memLp_div_ofReal (hD ht le_rfl)
  have hF2 : Integrable fun x : ℝ ↦ ‖F x‖ ^ 2 :=
    (MemDeBranges.memLp_ofReal_of_cexp
      ((memDeBranges_cexp_iff_mem_paleyWienerSpace hs).2 hF)).integrable_norm_pow two_ne_zero
  have key : ∫ x : ℝ, (‖F x / diracHermiteBiehler q t x‖ ^ 2 -
      ‖F x / diracHermiteBiehler q s x‖ ^ 2) = 0 := by
    calc ∫ x : ℝ, (‖F x / diracHermiteBiehler q t x‖ ^ 2 -
          ‖F x / diracHermiteBiehler q s x‖ ^ 2)
        = ∫ x : ℝ, ∫ r in s..t, ‖F x‖ ^ 2 * (-2 * (q r / diracHermiteBiehler q r x ^ 2).re) := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [intervalIntegral.integral_const_mul,
            ← inv_norm_sq_diracHermiteBiehler_sub_eq_integral hq hs ht, norm_div, norm_div]
          ring
      _ = ∫ r in s..t, ∫ x : ℝ, ‖F x‖ ^ 2 * (-2 * (q r / diracHermiteBiehler q r x ^ 2).re) :=
          (intervalIntegral_integral_swap (integrable_norm_sq_mul_re_div hqt hs hst
            (hM le_rfl hst).differentiable.continuous hF2)).symm
      _ = ∫ _ in s..t, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le hst] at hr
          exact integral_norm_sq_mul_re_div_eq_zero (hqr hr.2) (hs.trans hr.1)
            (paleyWienerSpace_mono hs _ hr.1 hF) (q r)
      _ = 0 := intervalIntegral.integral_zero
  rw [integral_sub (hL'.integrable_norm_pow two_ne_zero) (hL.integrable_norm_pow two_ne_zero),
    sub_eq_zero] at key
  rw [(hM hst le_rfl).deBrangesNorm_eq_eLpNorm (hD ht le_rfl),
    (hM le_rfl hst).deBrangesNorm_eq_eLpNorm (hD hs hst),
    ← sq_eq_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  rwa [← integral_norm_sq_eq_toReal_eLpNorm_sq hL'.aestronglyMeasurable,
    ← integral_norm_sq_eq_toReal_eLpNorm_sq hL.aestronglyMeasurable]

/-- **The isometric chain for `E`.** For `q` integrable on `[0, t]`, `0 ≤ s ≤ t` and `F ∈ PW_s`,
`‖F‖_{B(E(t,·))} = ‖F‖_{B(E(s,·))}`. -/
theorem deBrangesNorm_diracHermiteBiehler_eq_of_mem_paleyWienerSpace
    (hq : IntegrableOn q (Icc 0 t)) (hs : 0 ≤ s) (hst : s ≤ t) (hF : F ∈ paleyWienerSpace s hs) :
    deBrangesNorm (diracHermiteBiehler q t) F = deBrangesNorm (diracHermiteBiehler q s) F := by
  -- Cutting `q` off outside `[0, t]` changes neither side.
  have hE {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ t) :
      diracHermiteBiehler ((Icc 0 t).indicator q) r = diracHermiteBiehler q r :=
    diracHermiteBiehler_indicator_of_uIoc_subset
      (uIoc_of_le h0 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr))
  have h := deBrangesNorm_eq_of_locallyIntegrableOn
    (((integrable_indicator_iff measurableSet_Icc).2 hq).locallyIntegrable.locallyIntegrableOn _)
    hs hst hF
  rwa [hE (hs.trans hst) le_rfl, hE hs hst] at h

/-- For `0 ≤ s ≤ t`, each `F ∈ B(E(s, ·))` is in `B(E(t, ·))`, with the same norm. -/
theorem memDeBranges_and_deBrangesNorm_diracHermiteBiehler_eq (hq : IntegrableOn q (Icc 0 t))
    (hs : 0 ≤ s) (hst : s ≤ t) (hF : MemDeBranges (diracHermiteBiehler q s) F) :
    MemDeBranges (diracHermiteBiehler q t) F ∧
      deBrangesNorm (diracHermiteBiehler q t) F = deBrangesNorm (diracHermiteBiehler q s) F := by
  have hF' := (memDeBranges_diracHermiteBiehler_iff
    (hq.mono_set (Icc_subset_Icc_right hst)) hs).1 hF
  exact ⟨(memDeBranges_diracHermiteBiehler_iff hq (hs.trans hst)).2
      (paleyWienerSpace_mono hs _ hst hF'),
    deBrangesNorm_diracHermiteBiehler_eq_of_mem_paleyWienerSpace hq hs hst hF'⟩

/-- **The inclusion `B(E(s, ·)) → B(E(t, ·))`** for `0 ≤ s ≤ t` and `q` integrable on `[0, t]`, as a
linear isometry. It does not change the underlying entire function
(`TauCeti.toFun_diracDeBrangesInclusion`). -/
noncomputable def diracDeBrangesInclusion [Fact (IsHermiteBiehler (diracHermiteBiehler q s))]
    [Fact (IsHermiteBiehler (diracHermiteBiehler q t))] (hq : IntegrableOn q (Icc 0 t))
    (hs : 0 ≤ s) (hst : s ≤ t) :
    DeBrangesSpace (diracHermiteBiehler q s) →ₗᵢ[ℂ] DeBrangesSpace (diracHermiteBiehler q t) :=
  DeBrangesSpace.inclusion fun _ hF ↦
    memDeBranges_and_deBrangesNorm_diracHermiteBiehler_eq hq hs hst hF

/-- The inclusion `B(E(s, ·)) → B(E(t, ·))` does not change the underlying entire function. -/
@[simp]
theorem toFun_diracDeBrangesInclusion [Fact (IsHermiteBiehler (diracHermiteBiehler q s))]
    [Fact (IsHermiteBiehler (diracHermiteBiehler q t))] (hq : IntegrableOn q (Icc 0 t))
    (hs : 0 ≤ s) (hst : s ≤ t) (F : DeBrangesSpace (diracHermiteBiehler q s)) :
    DeBrangesSpace.toFun (diracDeBrangesInclusion hq hs hst F) = DeBrangesSpace.toFun F :=
  DeBrangesSpace.toFun_inclusion _ F

end Neumann

section Dirichlet

/-- `‖F‖_{B(E~_q(t,·))} = ‖F‖_{B(E_{-q}(t,·))}`, because `|E~_q| = |E_{-q}|`. -/
private theorem deBrangesNorm_neg_potential (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t)
    (F : ℂ → ℂ) : deBrangesNorm (diracHermiteBiehler (-q) t) F =
      deBrangesNorm (diracHermiteBiehlerDirichlet q t) F := by
  have h : (fun z ↦ F z / diracHermiteBiehler (-q) t z) =
      (-I) • fun z ↦ F z / diracHermiteBiehlerDirichlet q t z := by
    ext z
    rw [diracHermiteBiehler_neg_potential hq ht, Pi.smul_apply, smul_eq_mul, mul_comm I,
      ← div_div, div_I]
    ring
  rw [deBrangesNorm_def, deBrangesNorm_def, h, upperHalfPlaneHardyNorm_const_smul]
  simp

/-- **The isometric chain for `E~`.** For `q` integrable on `[0, t]`, `0 ≤ s ≤ t` and `F ∈ PW_s`,
`‖F‖_{B(E~(t,·))} = ‖F‖_{B(E~(s,·))}`. -/
theorem deBrangesNorm_diracHermiteBiehlerDirichlet_eq_of_mem_paleyWienerSpace
    (hq : IntegrableOn q (Icc 0 t)) (hs : 0 ≤ s) (hst : s ≤ t) (hF : F ∈ paleyWienerSpace s hs) :
    deBrangesNorm (diracHermiteBiehlerDirichlet q t) F =
      deBrangesNorm (diracHermiteBiehlerDirichlet q s) F := by
  have hq' : LocallyIntegrableOn ((Icc 0 t).indicator q) (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Icc).2 hq).locallyIntegrable.locallyIntegrableOn _
  have hE {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ t) :
      diracHermiteBiehlerDirichlet ((Icc 0 t).indicator q) r = diracHermiteBiehlerDirichlet q r :=
    diracHermiteBiehlerDirichlet_indicator_of_uIoc_subset
      (uIoc_of_le h0 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr))
  have h := deBrangesNorm_eq_of_locallyIntegrableOn hq'.neg hs hst hF
  rwa [deBrangesNorm_neg_potential hq' (hs.trans hst), deBrangesNorm_neg_potential hq' hs,
    hE (hs.trans hst) le_rfl, hE hs hst] at h

/-- For `0 ≤ s ≤ t`, each `F ∈ B(E~(s, ·))` is in `B(E~(t, ·))`, with the same norm. -/
theorem memDeBranges_and_deBrangesNorm_diracHermiteBiehlerDirichlet_eq
    (hq : IntegrableOn q (Icc 0 t)) (hs : 0 ≤ s) (hst : s ≤ t)
    (hF : MemDeBranges (diracHermiteBiehlerDirichlet q s) F) :
    MemDeBranges (diracHermiteBiehlerDirichlet q t) F ∧
      deBrangesNorm (diracHermiteBiehlerDirichlet q t) F =
        deBrangesNorm (diracHermiteBiehlerDirichlet q s) F := by
  have hF' := (memDeBranges_diracHermiteBiehlerDirichlet_iff
    (hq.mono_set (Icc_subset_Icc_right hst)) hs).1 hF
  exact ⟨(memDeBranges_diracHermiteBiehlerDirichlet_iff hq (hs.trans hst)).2
      (paleyWienerSpace_mono hs _ hst hF'),
    deBrangesNorm_diracHermiteBiehlerDirichlet_eq_of_mem_paleyWienerSpace hq hs hst hF'⟩

/-- **The inclusion `B(E~(s, ·)) → B(E~(t, ·))`** for `0 ≤ s ≤ t` and `q` integrable on `[0, t]`, as
a linear isometry. It does not change the underlying entire function
(`TauCeti.toFun_diracDeBrangesInclusionDirichlet`). -/
noncomputable def diracDeBrangesInclusionDirichlet
    [Fact (IsHermiteBiehler (diracHermiteBiehlerDirichlet q s))]
    [Fact (IsHermiteBiehler (diracHermiteBiehlerDirichlet q t))] (hq : IntegrableOn q (Icc 0 t))
    (hs : 0 ≤ s) (hst : s ≤ t) :
    DeBrangesSpace (diracHermiteBiehlerDirichlet q s) →ₗᵢ[ℂ]
      DeBrangesSpace (diracHermiteBiehlerDirichlet q t) :=
  DeBrangesSpace.inclusion fun _ hF ↦
    memDeBranges_and_deBrangesNorm_diracHermiteBiehlerDirichlet_eq hq hs hst hF

/-- The inclusion `B(E~(s, ·)) → B(E~(t, ·))` does not change the underlying entire function. -/
@[simp]
theorem toFun_diracDeBrangesInclusionDirichlet
    [Fact (IsHermiteBiehler (diracHermiteBiehlerDirichlet q s))]
    [Fact (IsHermiteBiehler (diracHermiteBiehlerDirichlet q t))] (hq : IntegrableOn q (Icc 0 t))
    (hs : 0 ≤ s) (hst : s ≤ t) (F : DeBrangesSpace (diracHermiteBiehlerDirichlet q s)) :
    DeBrangesSpace.toFun (diracDeBrangesInclusionDirichlet hq hs hst F) =
      DeBrangesSpace.toFun F :=
  DeBrangesSpace.toFun_inclusion _ F

end Dirichlet

end TauCeti
