/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.FDeriv
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Lipschitz
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact Lipschitz tests for a weak divergence inequality

A weak divergence inequality tested against smooth nonnegative functions also holds for
nonnegative compactly supported Lipschitz tests. For two fluxes and functions within
`ε` of each other, testing with opposite shifted cutoff differences controls the
cutoff-weighted pairing of the derivative difference with the flux difference by the
source terms and a cutoff-derivative term. This gives an energy comparison for weak
supersolutions.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 9.22.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace TauCeti.PDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {U : Set E}

variable [μ.IsAddHaarMeasure]

/-- In a weak divergence inequality with locally integrable flux and source, a compactly
supported nonnegative Lipschitz test is admissible whenever every smooth nonnegative
test is admissible. The derivative in the integral is the actual Fréchet derivative. -/
theorem integral_fderiv_apply_le_integral_mul_of_lipschitzWith
    (hU : IsOpen U) {F : E → E} {f : E → ℝ}
    (hF : LocallyIntegrableOn F U μ) (hf : LocallyIntegrableOn f U μ)
    (htest : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∀ x, 0 ≤ ψ x) →
      (∫ x in U, fderiv ℝ ψ x (F x) ∂μ) ≤ ∫ x in U, f x * ψ x ∂μ)
    {φ : E → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (hφ₀ : ∀ x, 0 ≤ φ x) :
    (∫ x in U, fderiv ℝ φ x (F x) ∂μ) ≤ ∫ x in U, f x * φ x ∂μ := by
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  obtain ⟨ψ, S, hS, hSU, hφS, hψ, hlim, hD⟩ :=
    hφ.exists_seq_contDiff_hasCompactSupport_tendstoUniformly_ae_fderiv hφc hU hφU
      (convex_Icc 0 M) isClosed_Icc (fun x ↦ ⟨hφ₀ x, (le_abs_self _).trans (hM x)⟩)
      (μ := μ)
  choose hψsmooth hψLip hψsupp hψrange using hψ
  have hEq {g : E → ℝ} (h : ∀ x ∉ S, g x = 0) :
      (∫ x in U, g x ∂μ) = ∫ x in S, g x ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hSU fun x hx ↦ h x hx.2
  have hFlux {g : E → ℝ} (hg : tsupport g ⊆ S) :
      (∫ x in U, fderiv ℝ g x (F x) ∂μ) = ∫ x in S, fderiv ℝ g x (F x) ∂μ :=
    hEq fun x hx ↦ by rw [fderiv_of_notMem_tsupport ℝ (fun hgx ↦ hx (hg hgx)),
      zero_apply]
  have hSource {g : E → ℝ} (hg : tsupport g ⊆ S) :
      (∫ x in U, f x * g x ∂μ) = ∫ x in S, f x * g x ∂μ :=
    hEq fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport (fun hgx ↦ hx (hg hgx)), mul_zero]
  have hleft := TauCeti.tendsto_setIntegral_fderiv_apply_of_lipschitzWith hψLip
    (hF.integrableOn_compact_subset hSU hS) (D := fderiv ℝ φ) (ae_restrict_of_ae hD)
  have hfi := hf.integrableOn_compact_subset hSU hS
  have hright : Tendsto (fun n ↦ ∫ x in S, f x * ψ n x ∂μ) atTop
      (𝓝 (∫ x in S, f x * φ x ∂μ)) := by
    simpa only [smul_eq_mul, mul_comm (f _)] using
      (tendsto_integral_smul_of_tendsto_ae (K := M) hfi
        (.of_forall fun n ↦ (hψsmooth n).continuous.aestronglyMeasurable)
        (.of_forall fun n ↦ .of_forall fun x ↦ by
          exact (Real.norm_of_nonneg (hψrange n x).1).le.trans (hψrange n x).2)
        (.of_forall fun x ↦ hlim.tendsto_at x))
  rw [hFlux hφS, hSource hφS]
  refine le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [← hFlux (hψsupp n), ← hSource (hψsupp n)]
  exact htest _ (hψsmooth n) (hS.of_isClosed_subset (isClosed_tsupport _) (hψsupp n))
    ((hψsupp n).trans hSU) (fun x ↦ (hψrange n x).1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem exists_lipschitzWith_nonneg_cutoff_sub
    {u v φ : E → ℝ} {A B ε : ℝ≥0}
    (hu : LipschitzOnWith A u U) (hv : LipschitzOnWith B v U)
    (herr : ∀ x ∈ U, |v x - u x| ≤ ε)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    (hφ₀ : ∀ x, 0 ≤ φ x) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ φ x * (v x - u x + ε)) ∧
      ∀ x, 0 ≤ φ x * (v x - u x + ε) := by
  have hdiff : LipschitzOnWith (B + A) (fun x ↦ v x - u x + (ε : ℝ)) U := by
    simpa using (hv.sub hu).add (LipschitzWith.const (ε : ℝ)).lipschitzOnWith
  obtain ⟨_, hφlip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ one_ne_zero
  obtain ⟨K, hK⟩ := hdiff.exists_lipschitzWith_mul_of_hasCompactSupport hφlip hφc hφU
  refine ⟨K, hK, fun x ↦ ?_⟩
  by_cases hx : φ x = 0
  · simp only [hx, zero_mul, le_refl]
  · have hl := (abs_le.mp (herr x (hφU (subset_tsupport _ hx)))).1
    exact mul_nonneg (hφ₀ x) (by linarith only [hl])

private theorem cutoff_sub_test
    (hU : IsOpen U) {F : E → E} {f : E → ℝ}
    (hF : LocallyIntegrableOn F U μ) (hf : LocallyIntegrableOn f U μ)
    (htest : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∀ x, 0 ≤ ψ x) →
      (∫ x in U, fderiv ℝ ψ x (F x) ∂μ) ≤ ∫ x in U, f x * ψ x ∂μ)
    {u v φ : E → ℝ} {A B ε : ℝ≥0} (hu : LipschitzOnWith A u U) (hv : LipschitzOnWith B v U)
    (herr : ∀ x ∈ U, |v x - u x| ≤ ε)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    (hφ₀ : ∀ x, 0 ≤ φ x) :
    let integrand := fun x ↦ φ x * (fderiv ℝ v x (F x) - fderiv ℝ u x (F x)) +
      (v x - u x + ε) * fderiv ℝ φ x (F x)
    IntegrableOn integrand U μ ∧ (∫ x in U, integrand x ∂μ) ≤
      ∫ x in U, f x * (φ x * (v x - u x + ε)) ∂μ := by
  obtain ⟨K, hψ, hψ₀⟩ := exists_lipschitzWith_nonneg_cutoff_sub hu hv herr hφ hφc hφU hφ₀
  have hψc : HasCompactSupport (fun x ↦ φ x * (v x - u x + (ε : ℝ))) := hφc.mul_right
  have hψU : tsupport (fun x ↦ φ x * (v x - u x + (ε : ℝ))) ⊆ U :=
    tsupport_mul_subset_left.trans hφU
  have heq : (fun x ↦ fderiv ℝ (fun y ↦ φ y * (v y - u y + (ε : ℝ))) x (F x))
      =ᵐ[μ.restrict U] fun x ↦ φ x * (fderiv ℝ v x (F x) - fderiv ℝ u x (F x)) +
        (v x - u x + ε) * fderiv ℝ φ x (F x) := by
    filter_upwards [ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae (hu.ae_differentiableWithinAt_of_mem (μ := μ)),
      ae_restrict_of_ae (hv.ae_differentiableWithinAt_of_mem (μ := μ))] with x hx hux hvx
    have du := (hux hx).differentiableAt (hU.mem_nhds hx)
    have dv := (hvx hx).differentiableAt (hU.mem_nhds hx)
    rw [fderiv_fun_mul (d := fun x ↦ v x - u x + (ε : ℝ))
      (hφ.differentiable one_ne_zero x) ((dv.sub du).add_const _),
      fderiv_add_const, fderiv_fun_sub dv du]
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
  refine ⟨(hψ.integrableOn_fderiv_apply_of_hasCompactSupport hψc hU.measurableSet hψU
    hF).congr_fun_ae heq, ?_⟩
  rw [← integral_congr_ae heq]
  exact integral_fderiv_apply_le_integral_mul_of_lipschitzWith hU hF hf htest hψ hψc hψU hψ₀

/-- Testing two weak divergence inequalities with opposite shifted cutoff differences controls
the pairing of the flux difference with the derivative difference. The two source terms and
the derivative of the cutoff appear explicitly. -/
theorem integral_fderiv_flux_sub_le
    (hU : IsOpen U) {F G : E → E} {f g : E → ℝ}
    (hF : LocallyIntegrableOn F U μ) (hG : LocallyIntegrableOn G U μ)
    (hf : LocallyIntegrableOn f U μ) (hg : LocallyIntegrableOn g U μ)
    (htestF : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∀ x, 0 ≤ ψ x) →
      (∫ x in U, fderiv ℝ ψ x (F x) ∂μ) ≤ ∫ x in U, f x * ψ x ∂μ)
    (htestG : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∀ x, 0 ≤ ψ x) →
      (∫ x in U, fderiv ℝ ψ x (G x) ∂μ) ≤ ∫ x in U, g x * ψ x ∂μ)
    {u v φ : E → ℝ} {A B ε : ℝ≥0} (hu : LipschitzOnWith A u U) (hv : LipschitzOnWith B v U)
    (herr : ∀ x ∈ U, |v x - u x| ≤ ε)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    (hφ₀ : ∀ x, 0 ≤ φ x) :
    (∫ x in U, φ x * (fderiv ℝ u x (G x - F x) - fderiv ℝ v x (G x - F x)) +
      fderiv ℝ φ x ((v x - u x + (ε : ℝ)) • F x + (u x - v x + (ε : ℝ)) • G x) ∂μ) ≤
      (∫ x in U, f x * (φ x * (v x - u x + ε)) ∂μ) +
      (∫ x in U, g x * (φ x * (u x - v x + ε)) ∂μ) := by
  have hFtest := cutoff_sub_test hU hF hf htestF hu hv herr hφ hφc hφU hφ₀
  have herr' : ∀ x ∈ U, |u x - v x| ≤ ε := by simpa only [abs_sub_comm] using herr
  have hGtest := cutoff_sub_test hU hG hg htestG hv hu herr' hφ hφc hφU hφ₀
  have hsum := add_le_add hFtest.2 hGtest.2
  rw [← integral_add hFtest.1 hGtest.1] at hsum
  convert hsum using 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  ring

end TauCeti.PDE
