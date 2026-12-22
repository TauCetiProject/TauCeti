/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.CurlFree
public import TauCeti.Analysis.PDE.Incompressible.Solenoidal
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.AtInfinity
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Curl-free fields annihilate solenoidal fields

Let `μ` be an additive Haar measure on a finite-dimensional real inner product space `E`, and let
`p` and `q` be finite conjugate exponents. Every solenoidal field `u ∈ Lᵖ_σ` pairs to zero with
every curl-free field `w ∈ Lᵠ`: `∫ ⟪u, w⟫ = 0`
(`TauCeti.integral_inner_eq_zero_of_mem_solenoidalLp_of_mem_curlFreeLp`). For test gradients `w`
this is the definition of `Lᵖ_σ`. The theorem covers every weak gradient in `Lᵠ`
(`TauCeti.HasWeakFDerivOn.mem_curlFreeLp`), even when its potential does not lie in any Lebesgue
space. It is the orthogonality behind the Helmholtz–Weyl decomposition, and, by duality, behind
the density of solenoidal test fields in `Lᵖ_σ`.

## The argument

The proof needs no potential of `w`. The pairing `G y = ∫ ⟪u, w(· - y)⟫` of `u` with the
translates of `w` is a continuous function of `y`.

*`G` is constant.* Let `ρ` be a smooth compactly supported function and `W = ρ ⋆ w`. Since `w` is
curl free, `DW` is symmetric at every point (`TauCeti.inner_fderiv_convolution_comm`), so
`∂_h ρ ⋆ w = ∂_h W = ∇⟪h, W⟫`. Both `⟪h, W⟫` and its gradient lie in `Lᵠ`, so this gradient pairs
to zero with the solenoidal field `u`. So `∫ (∂_h ρ) G = ∫ ⟪u, ∂_h ρ ⋆ w⟫ = 0` for every `ρ` and
`h`: the weak derivative of `G` vanishes.

*`G` vanishes at infinity*, since it is the convolution of `u ∈ Lᵖ` with the reflection of
`w ∈ Lᵠ` (`MeasureTheory.MemLp.tendsto_convolution_cobounded`). Hence `G = 0`, and `G 0` is the
pairing of `u` with `w`.

## Main declarations

* `TauCeti.inner_fderiv_convolution_comm`: the derivative of a mollified curl-free field is
  symmetric.
* `TauCeti.integral_inner_eq_zero_of_mem_solenoidalLp_of_mem_curlFreeLp`: curl-free fields in
  `Lᵠ` annihilate the solenoidal fields in `Lᵖ`.
* `TauCeti.IsSolenoidalOn.integral_inner_eq_zero_of_hasWeakFDerivOn`: in particular, weak
  gradients in `Lᵠ` annihilate solenoidal fields in `Lᵖ`.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer, 2011, Section III.1.
-/

public section

open MeasureTheory TopologicalSpace ContinuousLinearMap Filter Set LineDeriv
open scoped ContDiff Convolution Distributions ENNReal RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Mollified curl-free fields are classically curl free.** If `ρ` is smooth with compact support
and `w ∈ Lᵠ`, `1 ≤ q ≤ ∞`, is curl free, then the derivative of `ρ ⋆ w` is symmetric at every
point. -/
theorem inner_fderiv_convolution_comm {ρ : E → ℝ} (hρc : HasCompactSupport ρ)
    (hρ : ContDiff ℝ ∞ ρ) {w : Lp E q μ} (hw : w ∈ curlFreeLp E q μ) (x a b : E) :
    ⟪fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] (w : E → E)) x a, b⟫ =
      ⟪fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] (w : E → E)) x b, a⟫ := by
  have hloc : LocallyIntegrable (w : E → E) μ := (Lp.memLp w).locallyIntegrable Fact.out
  let ψ : 𝓓((⊤ : Opens E), ℝ) := reflectTranslateTestFunction ρ x hρ hρc fun _ _ ↦ trivial
  have hψ (a t : E) : (∂_{a} ψ) t = -fderiv ℝ ρ (x - t) a :=
    (TestFunction.lineDerivOp_apply ψ a t).trans
      (lineDeriv_reflectTranslateTestFunction ρ x hρ hρc _ t a)
  have key (a b : E) : ⟪fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] (w : E → E)) x a, b⟫ =
      -∫ t, (∂_{a} ψ) t * ⟪b, w t⟫ ∂μ := by
    have hint : Integrable (fun t ↦ fderiv ℝ ρ (x - t) a • w t) μ := by
      refine ((∂_{a} ψ).integrable_smul_of_memLp (Lp.memLp w)).neg.congr (.of_forall fun t ↦ ?_)
      simp only [Pi.neg_apply, hψ, neg_smul, neg_neg]
    rw [hρc.fderiv_convolution_left_apply _ (hρ.of_le (by simp)) hloc, convolution_lsmul_swap,
      real_inner_comm, ← integral_inner hint, ← integral_neg]
    simp only [hψ, real_inner_smul_right, neg_mul, neg_neg]
  rw [key, key, mem_curlFreeLp_iff.1 hw ψ b a]

/-- The field `∂_h ρ ⋆ w` is the gradient of `⟪h, ρ ⋆ w⟫`, so it pairs to zero with a solenoidal
field. -/
private theorem integral_inner_fderiv_convolution_eq_zero [p.HolderConjugate q]
    {ρ : E → ℝ} (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ) {u : Lp E p μ}
    (hu : u ∈ solenoidalLp E p μ) {w : Lp E q μ} (hw : w ∈ curlFreeLp E q μ) (h : E) :
    ∫ x, ⟪u x, ((fun y ↦ fderiv ℝ ρ y h) ⋆[lsmul ℝ ℝ, μ] (w : E → E)) x⟫ ∂μ = 0 := by
  have : q.HolderConjugate p := .symm
  have hloc : LocallyIntegrable (w : E → E) μ := (Lp.memLp w).locallyIntegrable Fact.out
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  set W : E → E := ρ ⋆[lsmul ℝ ℝ, μ] (w : E → E)
  have hWd : ContDiff ℝ 1 W := hρc.contDiff_convolution_left _ hρ1 hloc
  -- The derivative `∂_h W` is the gradient of `ψ = ⟪h, W⟫`.
  have hdW (x : E) : ((fun y ↦ fderiv ℝ ρ y h) ⋆[lsmul ℝ ℝ, μ] (w : E → E)) x =
      fderiv ℝ W x h := (hρc.fderiv_convolution_left_apply _ hρ1 hloc x h).symm
  have hψ1 : ContDiff ℝ 1 fun x ↦ ⟪h, W x⟫ := contDiff_const.inner ℝ hWd
  have hψd (x v : E) : fderiv ℝ (fun x ↦ ⟪h, W x⟫) x v = ⟪v, fderiv ℝ W x h⟫ := by
    rw [real_inner_comm, inner_fderiv_convolution_comm hρc hρ hw, real_inner_comm,
      fderiv_inner_apply ℝ (by fun_prop) (hWd.differentiable (by simp) x)]
    simp [W]
  have hWq : MemLp W q μ := Integrable.memLp_convolution _
    (hρ.continuous.integrable_of_hasCompactSupport hρc) (Lp.memLp w) Fact.out
  have hdWq : MemLp (fun x ↦ fderiv ℝ W x h) q μ := by
    simp only [← hdW]
    exact Integrable.memLp_convolution _ (((hρ.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hρc.fderiv_apply (𝕜 := ℝ) h))
      (Lp.memLp w) Fact.out
  have hint : Integrable (fun x ↦ fderiv ℝ (fun x ↦ ⟪h, W x⟫) x (u x)) μ := by
    simpa only [hψd] using
      MemLp.integrable_inner_of_holderConjugate (𝕜 := ℝ) (Lp.memLp u) hdWq
  have hint' : Integrable (fun x ↦ ⟪h, W x⟫ • u x) μ :=
    memLp_one_iff_integrable.1 (MemLp.smul (hWq.const_inner h) (Lp.memLp u))
  have key := HasWeakDivergenceOn.integral_apply_eq_neg_integral_mul (s := q) (s' := p) (t := q)
    (t' := p) (isSolenoidalOn_iff_hasWeakDivergenceOn.1 (mem_solenoidalLp_iff.1 hu))
    hψ1.contDiffOn.hasWeakFDerivOn_fderiv le_rfl (fun K _ ↦ (hWq.const_inner h).restrict K)
    (fun K hK ↦ (hψ1.continuous_fderiv (by simp)).continuousOn.memLp_restrict_of_subset_isCompact
      hK hK.measurableSet subset_rfl q)
    (fun K _ ↦ (Lp.memLp u).restrict K) (fun K _ ↦ .zero) hint (by simp) hint'
  simpa only [hψd, hdW, Pi.zero_apply, mul_zero, integral_zero, neg_zero] using key

/-- **Curl-free fields annihilate solenoidal fields.** For finite conjugate exponents `p` and `q`,
a solenoidal field `u ∈ Lᵖ` and a curl-free field `w ∈ Lᵠ` satisfy `∫ ⟪u, w⟫ = 0`. In particular
this holds when `w` is a weak gradient in `Lᵠ`. -/
theorem integral_inner_eq_zero_of_mem_solenoidalLp_of_mem_curlFreeLp [p.HolderConjugate q]
    (hp : p ≠ ⊤) (hq : q ≠ ⊤) {u : Lp E p μ} (hu : u ∈ solenoidalLp E p μ) {w : Lp E q μ}
    (hw : w ∈ curlFreeLp E q μ) : ∫ x, ⟪u x, w x⟫ ∂μ = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim _ (0 : E)]
  have : q.HolderConjugate p := .symm
  -- The pairing of `u` with the translates of `w`.
  let G : E → ℝ := fun y ↦ (Lp.memLp u).innerLpCLM ℝ (μ.translateLp q (-y) w)
  have hGc : Continuous G :=
    (ContinuousLinearMap.continuous _).comp
      ((Measure.continuous_translateLp hq w).comp continuous_neg)
  have hG : HasWeakFDerivOn μ ⊤ G 0 := by
    refine hasWeakFDerivOn_of_forall_integral_fderiv_smul hGc.locallyIntegrable
      locallyIntegrable_zero (fun ρ hρ hρc h ↦ ?_) ⊤
    have hk : Integrable (fun y ↦ fderiv ℝ ρ y h) μ :=
      ((hρ.continuous_fderiv (by simp)).clm_apply
        continuous_const).integrable_of_hasCompactSupport (hρc.fderiv_apply (𝕜 := ℝ) h)
    calc ∫ y, fderiv ℝ ρ y h • G y ∂μ
        = (Lp.memLp u).innerLpCLM ℝ (convolutionLp hq (fun y ↦ fderiv ℝ ρ y h) μ w) := by
          rw [convolutionLp_apply hq hk,
            ← integral_comp_comm _ (integrable_smul_translateLp hq hk w)]
          simp [G]
      _ = ∫ x, ⟪u x, ((fun y ↦ fderiv ℝ ρ y h) ⋆[lsmul ℝ ℝ, μ] (w : E → E)) x⟫ ∂μ := by
          rw [MemLp.innerLpCLM_apply]
          refine integral_congr_ae ?_
          filter_upwards [convolutionLp_ae_eq_convolution_coeFn hq hk w] with x hx
          rw [hx]
      _ = -∫ y, ρ y • (0 : E → E →L[ℝ] ℝ) y h ∂μ := by
          simp [integral_inner_fderiv_convolution_eq_zero hρc hρ hu hw h]
  have hconst (y : E) : G y = G 0 := by
    have hd (x : E) : HasFDerivAt G (0 : E →L[ℝ] ℝ) x :=
      hG.hasFDerivAt_of_continuousOn hGc.continuousOn continuousOn_const trivial
    exact is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x ↦ (hd x).differentiableAt)
      (fun x ↦ (hd x).fderiv) y 0
  have hlim : Tendsto G (Bornology.cobounded E) (𝓝 0) := by
    -- `G` is the convolution of `u` with the reflection of `w`.
    refine (MemLp.tendsto_convolution_cobounded (innerSL ℝ) hp hq (Lp.memLp u)
      ((Lp.memLp w).comp_measurePreserving (Measure.measurePreserving_neg μ))).congr fun y ↦ ?_
    simp only [G, MemLp.innerLpCLM_apply, convolution_def]
    refine integral_congr_ae ?_
    filter_upwards [Measure.coeFn_translateLp (-y) w] with x hx
    rw [hx, Function.comp_apply, Function.comp_apply, neg_sub, sub_eq_add_neg]
    exact innerSL_apply_apply ℝ (u x) _
  have h0 : G 0 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun y ↦ (hconst y).symm) hlim
  simpa [G, MemLp.innerLpCLM_apply] using h0

/-- **Weak gradients annihilate solenoidal fields.** For finite conjugate exponents `p` and `q`,
if `u ∈ Lᵖ` is solenoidal and a locally integrable `φ` has weak gradient `w ∈ Lᵠ`, then
`∫ ⟪u, w⟫ = 0`. The potential `φ` need not lie in any Lebesgue space. -/
theorem IsSolenoidalOn.integral_inner_eq_zero_of_hasWeakFDerivOn [p.HolderConjugate q]
    (hp : p ≠ ⊤) (hq : q ≠ ⊤) {u : E → E} (hu : IsSolenoidalOn μ ⊤ u) (hup : MemLp u p μ)
    {φ : E → ℝ} {w : E → E} (hφ : HasWeakFDerivOn μ ⊤ φ fun x ↦ innerSL ℝ (w x))
    (hwq : MemLp w q μ) : ∫ x, ⟪u x, w x⟫ ∂μ = 0 := by
  have hu' : hup.toLp u ∈ solenoidalLp E p μ :=
    mem_solenoidalLp_iff.2 (hu.congr_ae (ae_restrict_of_ae hup.coeFn_toLp.symm))
  have hw' : hwq.toLp w ∈ curlFreeLp E q μ := HasWeakFDerivOn.mem_curlFreeLp <|
    hφ.congr_ae_deriv <| ae_restrict_of_ae <| hwq.coeFn_toLp.mono fun x hx ↦ by simp only [hx]
  rw [← integral_inner_eq_zero_of_mem_solenoidalLp_of_mem_curlFreeLp hp hq hu' hw']
  refine integral_congr_ae ?_
  filter_upwards [hup.coeFn_toLp, hwq.coeFn_toLp] with x hx hx'
  rw [hx, hx']

end TauCeti
