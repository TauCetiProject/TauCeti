/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Continuous.Part
public import TauCeti.Probability.StochasticIntegral.Isometric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.SimpleProcess.Adjoint

/-!
# Stochastic integrals and the continuous part of a martingale

Let `X` be a square-integrable martingale with values in a Hilbert space, with continuous part `Xᶜ`
and purely discontinuous part `Xᵈ`. This file proves that the stochastic integral respects this
decomposition:

`(∫ B(V, dX))ᶜ = ∫ B(V, dXᶜ)` and `(∫ B(V, dX))ᵈ = ∫ B(V, dXᵈ)`,

for the elementary integral of a simple process `V` and for the isometric stochastic integral of a
square-integrable predictable process `V`.

The integral against a martingale without jumps has no jumps. The main point is that the integral
against a purely discontinuous martingale is purely discontinuous. By definition, such a martingale
`X` is orthogonal in the Hilbert space `ℳ²` to the martingales `Y` without jumps. The adjoint of
the elementary integral for this inner product is an elementary integral,

`⟪∫ B(V, dX), Y⟫ = ⟪X, ∫ B'(V, dY)⟫`, where `B' e` is the adjoint of `B e`,

and `∫ B'(V, dY)` has no jumps, so both sides vanish. The case of a general integrand follows by
density, as both subspaces of `ℳ²` are closed.

## Main statements

* `TauCeti.SimpleProcess.inner_integralL2ₗ`: the adjoint of the elementary integral in `ℳ²`.
* `TauCeti.SimpleProcess.isPurelyDiscontinuous_integral`,
  `TauCeti.isPurelyDiscontinuous_stochasticIntegralL2`: the elementary integral and the isometric
  stochastic integral against a purely discontinuous martingale are purely discontinuous.
* `TauCeti.IsSquareIntegrable.continuousPart_integral`,
  `TauCeti.IsSquareIntegrable.discontinuousPart_integral`: the two parts of an elementary integral.
* `TauCeti.IsSquareIntegrable.setLIntegral_eNorm_continuousPart_sub_sq_le`,
  `TauCeti.IsSquareIntegrable.setLIntegral_eNorm_discontinuousPart_sub_sq_le`: the second moments of
  the increments of `Xᶜ` and `Xᵈ` are at most those of `X`. So a measure which dominates `X` for the
  construction of the isometric integral also dominates `Xᶜ` and `Xᵈ`.
* `TauCeti.IsSquareIntegrable.continuousPart_stochasticIntegralL2`,
  `TauCeti.IsSquareIntegrable.discontinuousPart_stochasticIntegralL2`: the two parts of an isometric
  stochastic integral.

## References

* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §4.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17 and §20.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace TauCeti.SimpleProcess

namespace TauCeti

/-- A continuous bilinear map `B` with values in a Hilbert space has an adjoint in its second
variable. -/
private theorem exists_bilin_adjoint {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ B' : E →L[ℝ] G →L[ℝ] F, ∀ e x y, ⟪B e x, y⟫_ℝ = ⟪x, B' e y⟫_ℝ := by
  refine ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun e y ↦ (B e).adjoint y)
    (fun e e' y ↦ by simp) (fun c e y ↦ by simp) (fun e y y' ↦ map_add _ y y')
    fun c e y ↦ map_smul _ c y) ‖B‖ fun e y ↦ ?_, fun e x y ↦ ?_⟩
  · refine ((B e).adjoint.le_opNorm y).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
    exact B.le_opNorm e
  · exact ((B e).adjoint_inner_right x y).symm

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The elementary integral -/

namespace SimpleProcess

/-- If a path of `X` has no jumps, neither has the path of the elementary integral `V ●[B] X`. -/
theorem hasNoJumps_integral [OrderClosedTopology ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} (V : SimpleProcess E 𝓕)
    {X : ι → Ω → F} {ω : Ω} (hX : HasNoJumps (X · ω)) : HasNoJumps ((V ●[B] X) · ω) where
  continuous := V.continuous_integral hX.continuous
  eq_of_covBy s t hst := by
    have h (a : ι) : X (min a t) ω = X (min a s) ω := by
      rcases le_or_gt t a with ha | ha
      · rw [min_eq_right ha, min_eq_right (hst.le.trans ha), hX.eq_of_covBy hst]
      · rw [min_eq_left ha.le, min_eq_left (hst.le_of_lt ha)]
    simp only [integral_apply, h]

variable [OrderTopology ι] [SigmaFiniteFiltration P 𝓕]

/-- The elementary integral against a square-integrable martingale without jumps is in the space
`ℳ²_c(G)` of the square-integrable martingales without jumps. -/
theorem integralL2ₗ_mem_continuousSquareIntegrable [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} (V : SimpleProcess E 𝓕)
    (hX : IsSquareIntegrable X 𝓕 P) (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) :
    integralL2ₗ B hX V ∈ continuousSquareIntegrable G P 𝓕 := by
  rw [integralL2ₗ_apply, mk_mem_continuousSquareIntegrable]
  filter_upwards [hXj] with ω hω using V.hasNoJumps_integral hω

variable [SecondCountableTopology ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

/-- **The adjoint of the elementary integral in `ℳ²`.** If `⟪B e x, y⟫ = ⟪x, B' e y⟫` for all `e`,
`x` and `y`, then `⟪V ●[B] X, Y⟫ = ⟪X, V ●[B'] Y⟫` for the inner products of `ℳ²(G)` and `ℳ²(F)`. -/
theorem inner_integralL2ₗ {B' : E →L[ℝ] G →L[ℝ] F} (h : ∀ e x y, ⟪B e x, y⟫_ℝ = ⟪x, B' e y⟫_ℝ)
    {Y : ι → Ω → G} (V : SimpleProcess E 𝓕) (hX : IsSquareIntegrable X 𝓕 P)
    (hY : IsSquareIntegrable Y 𝓕 P) :
    ⟪integralL2ₗ B hX V, SquareIntegrable.mk Y hY.isAESquareIntegrable⟫_ℝ =
      ⟪SquareIntegrable.mk X hX.isAESquareIntegrable, integralL2ₗ B' hY V⟫_ℝ := by
  refine tendsto_nhds_unique (SquareIntegrable.tendsto_integral_inner _ _)
    ((SquareIntegrable.tendsto_integral_inner _ _).congr fun t ↦ ?_)
  have hV := V.integral_bilin_integral_eq (C := innerSL ℝ) (C' := innerSL ℝ) hX.martingale
    hY.martingale (by simpa only [innerSL_real_apply_apply] using h) (hX.memLp_two t)
    (hY.memLp_two t)
  simp only [innerSL_real_apply_apply] at hV
  refine Eq.trans (integral_congr_ae ?_) (hV.symm.trans (integral_congr_ae ?_))
  · filter_upwards [(SquareIntegrable.coeFn_mk X hX.isAESquareIntegrable).ae_eq_eval t,
      (coeFn_integralL2ₗ (B := B') hY V).ae_eq_eval t] with ω h₁ h₂
    rw [h₁, h₂]
  · filter_upwards [(SquareIntegrable.coeFn_mk Y hY.isAESquareIntegrable).ae_eq_eval t,
      (coeFn_integralL2ₗ (B := B) hX V).ae_eq_eval t] with ω h₁ h₂
    rw [h₁, h₂]

end SimpleProcess

variable [OrderTopology ι] [SecondCountableTopology ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

/-- **The elementary integral against a purely discontinuous martingale is purely
discontinuous.** -/
theorem SimpleProcess.isPurelyDiscontinuous_integral [SigmaFiniteFiltration P 𝓕]
    (V : SimpleProcess E 𝓕) (hX : IsSquareIntegrable X 𝓕 P) (hXd : IsPurelyDiscontinuous X 𝓕 P) :
    IsPurelyDiscontinuous (V ●[B] X) 𝓕 P := by
  obtain ⟨B', hB'⟩ := exists_bilin_adjoint B
  rw [← (V.isSquareIntegrable_integral hX).isAESquareIntegrable
    |>.mk_mem_orthogonal_continuousSquareIntegrable, ← SimpleProcess.integralL2ₗ_apply hX V,
    Submodule.mem_orthogonal']
  intro Y hY
  rw [← Y.mk_coeFn Y.isSquareIntegrable.isAESquareIntegrable,
    V.inner_integralL2ₗ hB' hX Y.isSquareIntegrable]
  exact Submodule.inner_left_of_mem_orthogonal
    (V.integralL2ₗ_mem_continuousSquareIntegrable Y.isSquareIntegrable
      (mem_continuousSquareIntegrable.1 hY))
    (hX.isAESquareIntegrable.mk_mem_orthogonal_continuousSquareIntegrable.2 hXd)

namespace IsSquareIntegrable

variable [IsFiniteMeasure P] [𝓕.IsComplete P] (hX : IsSquareIntegrable X 𝓕 P)

include hX

/-- **The continuous part of an elementary integral** is the integral against the continuous part:
`(V ●[B] X)ᶜ = V ●[B] Xᶜ`, up to indistinguishability. -/
theorem continuousPart_integral (V : SimpleProcess E 𝓕) :
    continuousPart (V ●[B] X) 𝓕 P ≡ᵐ[P] (V ●[B] continuousPart X 𝓕 P) := by
  have hXc := isSquareIntegrable_continuousPart X 𝓕 P
  refine ((V.isPurelyDiscontinuous_integral (B := B) hX.discontinuousPart
    hX.isAESquareIntegrable.isPurelyDiscontinuous_discontinuousPart).indist_continuousPart
    (V.isSquareIntegrable_integral hXc).isAESquareIntegrable ?_ ?_).symm
  · filter_upwards [ae_hasNoJumps_continuousPart X 𝓕 P] with ω hω using V.hasNoJumps_integral hω
  · rw [← SimpleProcess.integral_add_right, continuousPart_add_discontinuousPart]

/-- **The purely discontinuous part of an elementary integral** is the integral against the purely
discontinuous part: `(V ●[B] X)ᵈ = V ●[B] Xᵈ`, up to indistinguishability. -/
theorem discontinuousPart_integral (V : SimpleProcess E 𝓕) :
    TauCeti.discontinuousPart (V ●[B] X) 𝓕 P ≡ᵐ[P]
      (V ●[B] TauCeti.discontinuousPart X 𝓕 P) := by
  simpa only [discontinuousPart_def, SimpleProcess.integral_sub_right] using
    (Indistinguishable.refl P (V ●[B] X)).sub (hX.continuousPart_integral V)

/-! ### The second moments of the increments of the two parts -/

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
/-- The squared norm in `ℳ²(F)` of the elementary integral of the indicator of `(s, t] × A` is the
second moment over `A` of the increment over `(s, t]`. -/
private theorem eNorm_integralL2ₗ_indicator_IocProd_sq [SigmaFiniteFiltration P 𝓕] {s t : ι}
    (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ‖SimpleProcess.integralL2ₗ (ContinuousLinearMap.lsmul ℝ ℝ) hX
        ((ElementaryPredictableSet.IocProd s t hA).indicator 1)‖ₑ ^ 2 =
      ∫⁻ ω in A, ‖X t ω - X s ω‖ₑ ^ 2 ∂P := by
  classical
  set V : SimpleProcess ℝ 𝓕 := (ElementaryPredictableSet.IocProd s t hA).indicator 1
  have hV (r : ι) : (V ●[ContinuousLinearMap.lsmul ℝ ℝ] X) r =
      A.indicator fun ω ↦ X (min t r) ω - X (min s r) ω := by
    ext ω
    simp [V, ElementaryPredictableSet.integral_indicator_apply, ElementaryPredictableSet.I_IocProd,
      ElementaryPredictableSet.set_IocProd, hst]
  -- The elementary integral is constant after `t`, so the supremum of its norms is attained at `t`.
  have hsup : ⨆ r, eLpNorm ((V ●[ContinuousLinearMap.lsmul ℝ ℝ] X) r) 2 P =
      eLpNorm ((V ●[ContinuousLinearMap.lsmul ℝ ℝ] X) t) 2 P := by
    refine le_antisymm (iSup_le fun r ↦ ?_)
      (le_iSup (fun r ↦ eLpNorm ((V ●[ContinuousLinearMap.lsmul ℝ ℝ] X) r) 2 P) t)
    refine ((V.martingale_integral hX.martingale).eLpNorm_monotone one_le_two
      (le_max_left r t)).trans_eq ?_
    simp [hV, hst, hst.trans (le_max_right r t)]
  rw [SimpleProcess.integralL2ₗ_apply, SquareIntegrable.eNorm_mk, hsup, hV,
    eLpNorm_indicator_eq_eLpNorm_restrict (𝓕.le s A hA).nullMeasurableSet, min_self,
    min_eq_left hst]
  exact eLpNorm_two_sq_eq_lintegral
    ((hX.memLp_two t).sub (hX.memLp_two s)).aestronglyMeasurable.restrict

/-- **The increments of the continuous part have smaller second moments**: for `s ≤ t` and `A` known
at time `s`, `E[1_A ‖Xᶜ t - Xᶜ s‖²] ≤ E[1_A ‖X t - X s‖²]`. -/
theorem setLIntegral_eNorm_continuousPart_sub_sq_le {s t : ι} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ‖continuousPart X 𝓕 P t ω - continuousPart X 𝓕 P s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω in A, ‖X t ω - X s ω‖ₑ ^ 2 ∂P := by
  have hXc := isSquareIntegrable_continuousPart X 𝓕 P
  rw [← hXc.eNorm_integralL2ₗ_indicator_IocProd_sq hst hA,
    ← hX.eNorm_integralL2ₗ_indicator_IocProd_sq hst hA]
  set V : SimpleProcess ℝ 𝓕 := (ElementaryPredictableSet.IocProd s t hA).indicator 1
  have h : SimpleProcess.integralL2ₗ (ContinuousLinearMap.lsmul ℝ ℝ) hXc V =
      (continuousSquareIntegrable F P 𝓕).starProjection
        (SimpleProcess.integralL2ₗ (ContinuousLinearMap.lsmul ℝ ℝ) hX V) := by
    rw [SimpleProcess.integralL2ₗ_apply, SimpleProcess.integralL2ₗ_apply,
      ← IsAESquareIntegrable.mk_continuousPart]
    exact SquareIntegrable.mk_eq_mk.2 (hX.continuousPart_integral V).symm
  rw [h, ← ofReal_norm, ← ofReal_norm]
  gcongr
  exact Submodule.norm_starProjection_apply_le _ _

/-- **The increments of the purely discontinuous part have smaller second moments**: for `s ≤ t` and
`A` known at time `s`, `E[1_A ‖Xᵈ t - Xᵈ s‖²] ≤ E[1_A ‖X t - X s‖²]`. -/
theorem setLIntegral_eNorm_discontinuousPart_sub_sq_le {s t : ι} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ‖TauCeti.discontinuousPart X 𝓕 P t ω -
        TauCeti.discontinuousPart X 𝓕 P s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω in A, ‖X t ω - X s ω‖ₑ ^ 2 ∂P := by
  have hXd := hX.discontinuousPart
  rw [← hXd.eNorm_integralL2ₗ_indicator_IocProd_sq hst hA,
    ← hX.eNorm_integralL2ₗ_indicator_IocProd_sq hst hA]
  set V : SimpleProcess ℝ 𝓕 := (ElementaryPredictableSet.IocProd s t hA).indicator 1
  have h : SimpleProcess.integralL2ₗ (ContinuousLinearMap.lsmul ℝ ℝ) hXd V =
      (continuousSquareIntegrable F P 𝓕)ᗮ.starProjection
        (SimpleProcess.integralL2ₗ (ContinuousLinearMap.lsmul ℝ ℝ) hX V) := by
    rw [Submodule.starProjection_orthogonal_val, SimpleProcess.integralL2ₗ_apply,
      SimpleProcess.integralL2ₗ_apply, ← IsAESquareIntegrable.mk_discontinuousPart]
    exact SquareIntegrable.mk_eq_mk.2 (hX.discontinuousPart_integral V).symm
  rw [h, ← ofReal_norm, ← ofReal_norm]
  gcongr
  exact Submodule.norm_starProjection_apply_le _ _

end IsSquareIntegrable

/-! ### The isometric stochastic integral -/

section Isometric

variable [MeasurableSpace ι] [OpensMeasurableSpace ι] [IsFiniteMeasure P] [𝓕.IsComplete P]
  {ν : Measure (ι × Ω)} [IsFiniteMeasure ν]

/-- **The isometric stochastic integral against a martingale without jumps has no jumps**: it is in
the space `ℳ²_c(G)`. The martingale may have values in a Banach space. -/
theorem stochasticIntegralL2_mem_continuousSquareIntegrable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}
    (hX : IsSquareIntegrable X 𝓕 P) (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω))
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖X v ω - X u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) (V : L2Predictable E 𝓕 ν) :
    stochasticIntegralL2 B hX ν V ∈ continuousSquareIntegrable G P 𝓕 := by
  refine SimpleProcess.denseRange_toL2Predictable.induction_on
    (p := fun V ↦ stochasticIntegralL2 B hX ν V ∈ continuousSquareIntegrable G P 𝓕) V
    (isClosed_continuousSquareIntegrable.preimage (stochasticIntegralL2 B hX ν).continuous)
    fun W ↦ ?_
  rw [stochasticIntegralL2_toL2Predictable hX hν]
  exact W.integralL2ₗ_mem_continuousSquareIntegrable hX hXj

/-- **The isometric stochastic integral against a purely discontinuous martingale is purely
discontinuous.** -/
theorem isPurelyDiscontinuous_stochasticIntegralL2 (hX : IsSquareIntegrable X 𝓕 P)
    (hXd : IsPurelyDiscontinuous X 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖X v ω - X u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) (V : L2Predictable E 𝓕 ν) :
    IsPurelyDiscontinuous (stochasticIntegralL2 B hX ν V) 𝓕 P := by
  rw [← SquareIntegrable.mem_orthogonal_continuousSquareIntegrable]
  refine SimpleProcess.denseRange_toL2Predictable.induction_on
    (p := fun V ↦ stochasticIntegralL2 B hX ν V ∈ (continuousSquareIntegrable G P 𝓕)ᗮ) V
    ((Submodule.isClosed_orthogonal _).preimage (stochasticIntegralL2 B hX ν).continuous)
    fun W ↦ ?_
  rw [stochasticIntegralL2_toL2Predictable hX hν, SimpleProcess.integralL2ₗ_apply,
    IsAESquareIntegrable.mk_mem_orthogonal_continuousSquareIntegrable]
  exact W.isPurelyDiscontinuous_integral hX hXd

namespace IsSquareIntegrable

variable (hX : IsSquareIntegrable X 𝓕 P)
  (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
    ∫⁻ ω in A, ‖X v ω - X u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))

include hν

/-- The isometric stochastic integral against `X` is the sum of the integrals against `Xᶜ` and
`Xᵈ`. -/
theorem stochasticIntegralL2_eq_continuousPart_add_discontinuousPart :
    stochasticIntegralL2 B hX ν =
      stochasticIntegralL2 B (isSquareIntegrable_continuousPart X 𝓕 P) ν +
        stochasticIntegralL2 B hX.discontinuousPart ν := by
  refine stochasticIntegralL2_unique hX _ fun V ↦ ?_
  rw [FunLike.coe_add, Pi.add_apply, stochasticIntegralL2_toL2Predictable _
      fun u v huv A hA ↦ (hX.setLIntegral_eNorm_continuousPart_sub_sq_le huv hA).trans
        (hν u v huv A hA),
    stochasticIntegralL2_toL2Predictable _
      fun u v huv A hA ↦ (hX.setLIntegral_eNorm_discontinuousPart_sub_sq_le huv hA).trans
        (hν u v huv A hA)]
  simp only [SimpleProcess.integralL2ₗ_apply, SquareIntegrable.mk_add_mk,
    ← SimpleProcess.integral_add_right, continuousPart_add_discontinuousPart]

/-- **The continuous part of a stochastic integral** is the integral against the continuous part:
`(∫ B(V, dX))ᶜ = ∫ B(V, dXᶜ)`, up to indistinguishability. -/
theorem continuousPart_stochasticIntegralL2 (V : L2Predictable E 𝓕 ν) :
    continuousPart (stochasticIntegralL2 B hX ν V) 𝓕 P ≡ᵐ[P]
      stochasticIntegralL2 B (isSquareIntegrable_continuousPart X 𝓕 P) ν V := by
  refine ((isPurelyDiscontinuous_stochasticIntegralL2 (B := B) hX.discontinuousPart
    hX.isAESquareIntegrable.isPurelyDiscontinuous_discontinuousPart (fun u v huv A hA ↦
      (hX.setLIntegral_eNorm_discontinuousPart_sub_sq_le huv hA).trans (hν u v huv A hA))
    V).indist_continuousPart (SquareIntegrable.isSquareIntegrable _).isAESquareIntegrable
    (mem_continuousSquareIntegrable.1 (stochasticIntegralL2_mem_continuousSquareIntegrable _
      (ae_hasNoJumps_continuousPart X 𝓕 P) (fun u v huv A hA ↦
        (hX.setLIntegral_eNorm_continuousPart_sub_sq_le huv hA).trans (hν u v huv A hA)) V))
    ?_).symm
  rw [hX.stochasticIntegralL2_eq_continuousPart_add_discontinuousPart hν]
  exact SquareIntegrable.coeFn_add _ _

/-- **The purely discontinuous part of a stochastic integral** is the integral against the purely
discontinuous part: `(∫ B(V, dX))ᵈ = ∫ B(V, dXᵈ)`, up to indistinguishability. -/
theorem discontinuousPart_stochasticIntegralL2 (V : L2Predictable E 𝓕 ν) :
    TauCeti.discontinuousPart (stochasticIntegralL2 B hX ν V) 𝓕 P ≡ᵐ[P]
      stochasticIntegralL2 B hX.discontinuousPart ν V := by
  have h : stochasticIntegralL2 B hX ν V ≡ᵐ[P]
      stochasticIntegralL2 B (isSquareIntegrable_continuousPart X 𝓕 P) ν V +
        stochasticIntegralL2 B hX.discontinuousPart ν V := by
    rw [hX.stochasticIntegralL2_eq_continuousPart_add_discontinuousPart hν]
    exact SquareIntegrable.coeFn_add _ _
  simpa only [discontinuousPart_def, add_sub_cancel_left] using
    h.sub (hX.continuousPart_stochasticIntegralL2 (B := B) hν V)

end IsSquareIntegrable

end Isometric

end TauCeti
