/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Probability.Martingale.SquareIntegrable.Complete
public import TauCeti.Probability.Martingale.SquareIntegrable.InnerProduct
public import TauCeti.Probability.Process.SimpleProcess.Density
public import TauCeti.Probability.Process.SimpleProcess.Martingale
public import TauCeti.Probability.Process.Stieltjes.Doleans
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.SquareIntegrable.DoleansMeasure
import TauCeti.Probability.Process.SimpleProcess.Adjoint
import TauCeti.Probability.Process.SimpleProcess.L2Bound

/-!
# The isometric stochastic integral

Let `M` be a square-integrable martingale with values in a Banach space `F`, let `G` be a Hilbert
space and `B : E →L[ℝ] F →L[ℝ] G` a continuous bilinear map. The elementary integral `V ●[B] M` of a
simple process `V` is a square-integrable martingale. This file extends `V ↦ V ●[B] M` by continuity
to all predictable processes which are square integrable for a suitable measure `ν` on `ι × Ω`, with
values in the space `ℳ²(G)` of square-integrable martingales.

The condition on the finite measure `ν` is that it dominates the masses `E[1_A ‖M v - M u‖²]` on the
predictable rectangles `(u, v] × A`, `u ≤ v`, `A ∈ 𝓕 u`. The extension is then a continuous linear
map with norm at most `‖B‖`. If these masses are equal to `ν ((u, v] × A)`, if `ν` does not charge
the initial time and if `‖B e x‖ = ‖e‖ ‖x‖`, the extension preserves the norm: this is the Itô
isometry. If `F` is a Hilbert space, the Doléans measure of a nondecreasing right-continuous process
`A` such that `‖M‖² - A` is a martingale satisfies these conditions, and the isometry reads
`‖∫ B(V, dM)‖² = E[∫ ‖V_t‖² dA_t]`.

The space `ℳ²(G)` is complete because the filtration is complete and the measure `P` is finite.

## Main definitions

* `TauCeti.SimpleProcess.integralL2ₗ B hM`: the elementary integral as a linear map from simple
  processes to `ℳ²(G)`.
* `TauCeti.stochasticIntegralL2 B hM ν`: the isometric stochastic integral, a continuous linear map
  from `L2Predictable E 𝓕 ν` to `ℳ²(G)`.

## Main statements

* `TauCeti.SimpleProcess.eNorm_integralL2ₗ_indicator_IocProd_sq`: the norm in `ℳ²(G)` of the
  elementary integral of the indicator of a predictable rectangle.
* `TauCeti.SimpleProcess.inner_integralL2ₗ_left_eq_right`: the adjoint of the elementary integral
  in `ℳ²`.
* `TauCeti.stochasticIntegralL2_toL2Predictable`, `TauCeti.stochasticIntegralL2_unique`: the
  stochastic integral is the unique continuous linear map which agrees with the elementary integral
  on simple processes.
* `TauCeti.norm_stochasticIntegralL2_le`: its operator norm is at most `‖B‖`.
* `TauCeti.ae_tendstoUniformly_stochasticIntegralL2`: if integrands converge in `L²(ν)` with
  summable errors, then almost surely the integrals converge uniformly in time.
* `TauCeti.norm_stochasticIntegralL2_apply`, `TauCeti.inner_stochasticIntegralL2`: the **Itô
  isometry**, for the norm and for the inner product.
* `TauCeti.eNorm_stochasticIntegralL2_doleansMeasureOfMono_sq`: the Itô isometry for a compensator
  of `‖M‖²`.
* `TauCeti.setLIntegral_eNorm_stochasticIntegralL2_sub_sq_le`,
  `TauCeti.setLIntegral_eNorm_stochasticIntegralL2_sub_sq_eq`: the bound and the isometry for the
  increments over `(s, t]`, on an event known at time `s`.
* `TauCeti.stochasticIntegralL2_eq_comp_ofMeasureLE`: independence of the dominating measure.
* `TauCeti.SimpleProcess.integralL2ₗ_add_right`, `TauCeti.stochasticIntegralL2_add_right`:
  additivity in the martingale.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §18 and
  §§20–22.

## Provenance

The definitions of `integralL2ₗ` and `stochasticIntegralL2`, their agreement on simple processes and
the bounds on their norms are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/SquareIntegrable/IsometricIntegral.lean` by Rémy Degenne. There `ν` is the Doléans
measure of the predictable quadratic variation of `M`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace TauCeti.SimpleProcess

namespace TauCeti

section Dominating

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {M : ι → Ω → F}

/-! ### The elementary integral with values in `ℳ²(G)` -/

namespace SimpleProcess

section Banach

variable [OrderClosedTopology ι] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [SigmaFiniteFiltration P 𝓕]

/-- The elementary integral against a square-integrable martingale `M`, as a linear map from simple
processes to the space `ℳ²(G)` of square-integrable martingales. -/
def integralL2ₗ (B : E →L[ℝ] F →L[ℝ] G) (hM : IsSquareIntegrable M 𝓕 P) :
    SimpleProcess E 𝓕 →ₗ[ℝ] SquareIntegrable G P 𝓕 where
  toFun V := .mk (V ●[B] M) (V.isSquareIntegrable_integral hM).isAESquareIntegrable
  map_add' V W := by simp only [integral_add_left, SquareIntegrable.mk_add_mk]
  map_smul' c V := by simp only [integral_smul_left, SquareIntegrable.smul_mk, RingHom.id_apply]

variable {B : E →L[ℝ] F →L[ℝ] G} (hM : IsSquareIntegrable M 𝓕 P) (V : SimpleProcess E 𝓕)

/-- `integralL2ₗ B hM V` is the class of the elementary integral of `V`. -/
theorem integralL2ₗ_apply :
    integralL2ₗ B hM V =
      .mk (V ●[B] M) (V.isSquareIntegrable_integral hM).isAESquareIntegrable := (rfl)

/-- `integralL2ₗ B hM V` is represented by the elementary integral of `V`. -/
theorem coeFn_integralL2ₗ : integralL2ₗ B hM V ≡ᵐ[P] (V ●[B] M) := by
  rw [integralL2ₗ_apply]
  exact SquareIntegrable.coeFn_mk _ _

/-- The elementary integral in `ℳ²(G)` is additive in the martingale. -/
theorem integralL2ₗ_add_right {N : ι → Ω → F} (hN : IsSquareIntegrable N 𝓕 P)
    (V : SimpleProcess E 𝓕) :
    integralL2ₗ B (hM.add hN) V = integralL2ₗ B hM V + integralL2ₗ B hN V := by
  simp only [integralL2ₗ_apply, SquareIntegrable.mk_add_mk, integral_add_right]

end Banach

/-- The squared norm in `ℳ²(G)` of the elementary integral of `1_{(s, t] × A} e` is the second
moment over `A` of `B e (M t - M s)`. -/
theorem eNorm_integralL2ₗ_indicator_IocProd_sq [OrderTopology ι] [SecondCountableTopology ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [SigmaFiniteFiltration P 𝓕]
    {B : E →L[ℝ] F →L[ℝ] G} (hM : IsSquareIntegrable M 𝓕 P) (e : E) {s t : ι} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ‖integralL2ₗ B hM ((ElementaryPredictableSet.IocProd s t hA).indicator e)‖ₑ ^ 2 =
      ∫⁻ ω in A, ‖B e (M t ω - M s ω)‖ₑ ^ 2 ∂P := by
  classical
  set V : SimpleProcess E 𝓕 := (ElementaryPredictableSet.IocProd s t hA).indicator e
  have hV (r : ι) : (V ●[B] M) r = A.indicator fun ω ↦ B e (M (min t r) ω - M (min s r) ω) := by
    ext ω
    simp [V, ElementaryPredictableSet.integral_indicator_apply, ElementaryPredictableSet.I_IocProd,
      ElementaryPredictableSet.set_IocProd, hst]
  -- The elementary integral is constant after `t`, so the supremum of its norms is attained at `t`.
  have hsup : ⨆ r, eLpNorm ((V ●[B] M) r) 2 P = eLpNorm ((V ●[B] M) t) 2 P := by
    refine le_antisymm (iSup_le fun r ↦ ?_) (le_iSup (fun r ↦ eLpNorm ((V ●[B] M) r) 2 P) t)
    refine ((V.martingale_integral hM.martingale).eLpNorm_monotone one_le_two
      (le_max_left r t)).trans_eq ?_
    simp [hV, hst, hst.trans (le_max_right r t)]
  rw [integralL2ₗ_apply, SquareIntegrable.eNorm_mk, hsup, hV,
    eLpNorm_indicator_eq_eLpNorm_restrict (𝓕.le s A hA).nullMeasurableSet, min_self,
    min_eq_left hst]
  exact eLpNorm_two_sq_eq_lintegral
    ((B e).comp_memLp' ((hM.memLp_two t).sub (hM.memLp_two s))).aestronglyMeasurable.restrict

/-- **The adjoint of the elementary integral in `ℳ²`.** If `⟪B e x, y⟫ = ⟪x, B' e y⟫` for all `e`,
`x` and `y`, then `⟪V ●[B] M, N⟫ = ⟪M, V ●[B'] N⟫` for the inner products of `ℳ²(G)` and `ℳ²(F)`. -/
theorem inner_integralL2ₗ_left_eq_right {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [OrderTopology ι] [SecondCountableTopology ι] [SigmaFiniteFiltration P 𝓕]
    {B : E →L[ℝ] F →L[ℝ] G} {B' : E →L[ℝ] G →L[ℝ] F} (h : ∀ e x y, ⟪B e x, y⟫_ℝ = ⟪x, B' e y⟫_ℝ)
    {M : ι → Ω → F} {N : ι → Ω → G} (V : SimpleProcess E 𝓕) (hM : IsSquareIntegrable M 𝓕 P)
    (hN : IsSquareIntegrable N 𝓕 P) :
    ⟪integralL2ₗ B hM V, SquareIntegrable.mk N hN.isAESquareIntegrable⟫_ℝ =
      ⟪SquareIntegrable.mk M hM.isAESquareIntegrable, integralL2ₗ B' hN V⟫_ℝ := by
  refine tendsto_nhds_unique (SquareIntegrable.tendsto_integral_inner _ _)
    ((SquareIntegrable.tendsto_integral_inner _ _).congr fun t ↦ ?_)
  have hV := V.integral_bilin_integral_eq (C := innerSL ℝ) (C' := innerSL ℝ) hM.martingale
    hN.martingale (by simpa only [innerSL_real_apply_apply] using h) (hM.memLp_two t)
    (hN.memLp_two t)
  simp only [innerSL_real_apply_apply] at hV
  refine Eq.trans (integral_congr_ae ?_) (hV.symm.trans (integral_congr_ae ?_))
  · filter_upwards [(SquareIntegrable.coeFn_mk M hM.isAESquareIntegrable).ae_eq_eval t,
      (coeFn_integralL2ₗ (B := B') hN V).ae_eq_eval t] with ω h₁ h₂
    rw [h₁, h₂]
  · filter_upwards [(SquareIntegrable.coeFn_mk N hN.isAESquareIntegrable).ae_eq_eval t,
      (coeFn_integralL2ₗ (B := B) hM V).ae_eq_eval t] with ω h₁ h₂
    rw [h₁, h₂]

variable [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [SigmaFiniteFiltration P 𝓕] {B : E →L[ℝ] F →L[ℝ] G}
  {ν : Measure (ι × Ω)} [IsFiniteMeasure ν]

/-- If `ν` dominates the masses `E[1_A ‖M v - M u‖²]` on the predictable rectangles `(u, v] × A`,
the elementary integral is bounded, with constant `‖B‖`, from the norm of `L²(ν)` to the norm of
`ℳ²(G)`. -/
theorem norm_integralL2ₗ_le (hM : IsSquareIntegrable M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) (V : SimpleProcess E 𝓕) :
    ‖integralL2ₗ B hM V‖ ≤ ‖B‖ * ‖toL2Predictable E 𝓕 ν V‖ := by
  rw [integralL2ₗ_apply, SquareIntegrable.norm_mk, norm_toL2Predictable, ← toReal_eNorm B,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top (V.memLp 2 ν).eLpNorm_ne_top) <|
    iSup_le fun t ↦ V.eLpNorm_integral_apply_le hM.martingale (fun u v huv _ ↦ hν u v huv)
      ((hM.memLp_two t).sub (hM.memLp_two ⊥))

/-- **The Itô isometry for simple processes, in `ℳ²(G)`.** If `‖B e x‖ = ‖e‖ ‖x‖`, if `ν` gives the
mass `E[1_A ‖M v - M u‖²]` to the predictable rectangles `(u, v] × A`, and if `ν` does not charge
the initial time, the elementary integral preserves the norm. -/
theorem norm_integralL2ₗ_eq (hM : IsSquareIntegrable M 𝓕 P)
    (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖) (hν₀ : ν ({⊥} ×ˢ univ) = 0)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ν (Ioc u v ×ˢ A) = ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P) (V : SimpleProcess E 𝓕) :
    ‖integralL2ₗ B hM V‖ = ‖toL2Predictable E 𝓕 ν V‖ := by
  have hV : AEStronglyMeasurable (uncurry ⇑V) ν := (V.memLp 2 ν).aestronglyMeasurable
  have hN (t : ι) : AEStronglyMeasurable ((V ●[B] M) t) P :=
    ((V.isSquareIntegrable_integral hM).memLp_two t).aestronglyMeasurable
  have hmono : Monotone fun t : ι ↦ Ioc ⊥ t ×ˢ (univ : Set Ω) :=
    fun _ _ h ↦ prod_mono_left (Ioc_subset_Ioc_right h)
  have hunion : (⋃ t : ι, Ioc ⊥ t ×ˢ (univ : Set Ω)) = ({⊥} ×ˢ univ)ᶜ := by
    ext q
    simpa [← bot_lt_iff_ne_bot] using fun _ ↦ ⟨q.1, le_rfl⟩
  rw [integralL2ₗ_apply, SquareIntegrable.norm_mk, norm_toL2Predictable]
  congr 1
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  calc (⨆ t, eLpNorm ((V ●[B] M) t) 2 P) ^ 2
    _ = ⨆ t, ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
      rw [ENNReal.iSup_pow]
      refine iSup_congr fun t ↦ ?_
      rw [eLpNorm_two_sq_eq_lintegral (hN t)]
      exact V.lintegral_eNorm_integral_sq_eq hM.martingale hB (fun u v huv _ ↦ hν u v huv)
        ((hM.memLp_two t).sub (hM.memLp_two ⊥))
    _ = ∫⁻ q, ‖uncurry ⇑V q‖ₑ ^ 2 ∂ν := by
      have hms (t : ι) : MeasurableSet (Ioc ⊥ t ×ˢ (univ : Set Ω)) := measurableSet_Ioc.prod .univ
      simp_rw [← withDensity_apply _ (hms _), ← hmono.measure_iUnion, hunion,
        withDensity_apply _ ((measurableSet_singleton ⊥).prod .univ).compl]
      rw [Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hν₀)]
      rfl
    _ = eLpNorm (uncurry ⇑V) 2 ν ^ 2 := (eLpNorm_two_sq_eq_lintegral hV).symm

end SimpleProcess

/-! ### The extension to all integrands -/

open SimpleProcess

variable [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- The **isometric stochastic integral** `V ↦ ∫ B(V, dM)` against a square-integrable martingale
`M`, with values in the space `ℳ²(G)` of square-integrable martingales: the continuous extension to
`L2Predictable E 𝓕 ν` of the elementary integral `SimpleProcess.integralL2ₗ B hM`.

It is meaningful if `ν` dominates the masses `E[1_A ‖M v - M u‖²]` on the predictable rectangles
`(u, v] × A`, since then the elementary integral is bounded for the norm of `L²(ν)`
(`stochasticIntegralL2_toL2Predictable`). The usual choice for `ν` is the Doléans measure of the
predictable quadratic variation of `M`. If the elementary integral is not bounded for the norm of
`L²(ν)`, the value of the definition is `0`. -/
def stochasticIntegralL2 (B : E →L[ℝ] F →L[ℝ] G) (hM : IsSquareIntegrable M 𝓕 P)
    (ν : Measure (ι × Ω)) [IsFiniteMeasure ν] :
    L2Predictable E 𝓕 ν →L[ℝ] SquareIntegrable G P 𝓕 :=
  (integralL2ₗ B hM).extendOfNorm (toL2Predictable E 𝓕 ν)

variable {B : E →L[ℝ] F →L[ℝ] G} {ν : Measure (ι × Ω)} [IsFiniteMeasure ν]

/-- A continuous linear map which agrees with the elementary integral on simple processes is the
isometric stochastic integral. -/
theorem stochasticIntegralL2_unique (hM : IsSquareIntegrable M 𝓕 P)
    (T : L2Predictable E 𝓕 ν →L[ℝ] SquareIntegrable G P 𝓕)
    (hT : ∀ V : SimpleProcess E 𝓕, T (toL2Predictable E 𝓕 ν V) = integralL2ₗ B hM V) :
    stochasticIntegralL2 B hM ν = T :=
  LinearMap.extendOfNorm_unique denseRange_toL2Predictable ‖T‖
    (fun V ↦ hT V ▸ T.le_opNorm _) T (LinearMap.ext hT)

/-- If the integrands `W n` converge to `V` in `L²(ν)` with summable errors, their stochastic
integrals converge to the stochastic integral of `V` almost surely, uniformly in time. -/
theorem ae_tendstoUniformly_stochasticIntegralL2 (hM : IsSquareIntegrable M 𝓕 P)
    {W : ℕ → L2Predictable E 𝓕 ν} {V : L2Predictable E 𝓕 ν} (hW : ∑' n, ‖W n - V‖ₑ ≠ ∞) :
    ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ stochasticIntegralL2 B hM ν (W n) t ω)
      (stochasticIntegralL2 B hM ν V · ω) atTop := by
  refine SquareIntegrable.ae_tendstoUniformly_of_tsum_ne_top (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (eNorm_ne_top (x := stochasticIntegralL2 (E := E) B hM ν)) hW) ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  rw [← map_sub]
  exact ContinuousLinearMap.le_opENorm _ _

section Le

variable (hM : IsSquareIntegrable M 𝓕 P)
  (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
    ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))

include hν

/-- On simple processes, the isometric stochastic integral is the elementary integral. -/
theorem stochasticIntegralL2_toL2Predictable (V : SimpleProcess E 𝓕) :
    stochasticIntegralL2 B hM ν (toL2Predictable E 𝓕 ν V) = integralL2ₗ B hM V := by
  rw [stochasticIntegralL2]
  exact LinearMap.extendOfNorm_eq denseRange_toL2Predictable ⟨‖B‖, norm_integralL2ₗ_le hM hν⟩ V

/-- The operator norm of the isometric stochastic integral is at most `‖B‖`. -/
theorem norm_stochasticIntegralL2_le : ‖stochasticIntegralL2 B hM ν‖ ≤ ‖B‖ := by
  rw [stochasticIntegralL2]
  exact LinearMap.opNorm_extendOfNorm_le (f := integralL2ₗ B hM) (e := toL2Predictable E 𝓕 ν)
    denseRange_toL2Predictable (norm_nonneg B) (norm_integralL2ₗ_le hM hν)

/-- The isometric stochastic integral vanishes almost surely at the initial time. -/
theorem stochasticIntegralL2_bot_ae_eq_zero (V : L2Predictable E 𝓕 ν) :
    stochasticIntegralL2 B hM ν V ⊥ =ᵐ[P] 0 := by
  suffices h : SquareIntegrable.evalL2 G P 𝓕 ⊥ (stochasticIntegralL2 B hM ν V) = 0 from
    (SquareIntegrable.coeFn_evalL2 ⊥ _).symm.trans (h ▸ Lp.coeFn_zero G 2 P)
  refine denseRange_toL2Predictable.induction_on
    (p := fun V ↦ SquareIntegrable.evalL2 G P 𝓕 ⊥ (stochasticIntegralL2 B hM ν V) = 0) V
    (isClosed_eq (by fun_prop) continuous_const) fun W ↦ ?_
  rw [stochasticIntegralL2_toL2Predictable hM hν]
  refine Lp.ext (((SquareIntegrable.coeFn_evalL2 ⊥ _).trans
    ((coeFn_integralL2ₗ hM W).ae_eq_eval ⊥)).trans ?_)
  rw [integral_bot]
  exact (Lp.coeFn_zero G 2 P).symm

/-- The isometric stochastic integral does not depend on the dominating measure: for `ν ≤ ρ`, the
integral for `ρ` is the integral for `ν` of the same process. -/
theorem stochasticIntegralL2_eq_comp_ofMeasureLE {ρ : Measure (ι × Ω)} [IsFiniteMeasure ρ]
    (h : ν ≤ ρ) :
    stochasticIntegralL2 B hM ρ =
      (stochasticIntegralL2 B hM ν).comp (L2Predictable.ofMeasureLE E 𝓕 h) := by
  refine stochasticIntegralL2_unique hM _ fun V ↦ ?_
  rw [ContinuousLinearMap.comp_apply, L2Predictable.ofMeasureLE_toL2Predictable_simpleProcess,
    stochasticIntegralL2_toL2Predictable hM hν]

/-- The isometric stochastic integral is additive in the martingale: if `ν` dominates both `M` and
`N`, the integral against `M + N` is the sum of the integrals against `M` and `N`. -/
theorem stochasticIntegralL2_add_right {N : ι → Ω → F} (hN : IsSquareIntegrable N 𝓕 P)
    (hνN : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖N v ω - N u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) :
    stochasticIntegralL2 B (hM.add hN) ν =
      stochasticIntegralL2 B hM ν + stochasticIntegralL2 B hN ν := by
  refine stochasticIntegralL2_unique (hM.add hN) _ fun V ↦ ?_
  rw [FunLike.coe_add, Pi.add_apply, stochasticIntegralL2_toL2Predictable hM hν,
    stochasticIntegralL2_toL2Predictable hN hνN, integralL2ₗ_add_right]

end Le

section Eq

variable (hM : IsSquareIntegrable M 𝓕 P) (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
  (hν₀ : ν ({⊥} ×ˢ univ) = 0)
  (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
    ν (Ioc u v ×ˢ A) = ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P)

include hB hν₀ hν

/-- **The Itô isometry.** If `‖B e x‖ = ‖e‖ ‖x‖`, if `ν` gives the mass `E[1_A ‖M v - M u‖²]` to
the predictable rectangles `(u, v] × A`, and if `ν` does not charge the initial time, then the
stochastic integral preserves the norm: `sup_t ‖(∫ B(V, dM))_t‖_{L²} = ‖V‖_{L²(ν)}`. -/
theorem norm_stochasticIntegralL2_apply (V : L2Predictable E 𝓕 ν) :
    ‖stochasticIntegralL2 B hM ν V‖ = ‖V‖ := by
  rw [stochasticIntegralL2, ← LinearMap.extendOfIsometry_apply (integralL2ₗ B hM)
    denseRange_toL2Predictable (norm_integralL2ₗ_eq hM hB hν₀ hν)]
  exact LinearIsometry.norm_map _ V

end Eq

/-- **The Itô isometry**, for the inner products: under the hypotheses of
`norm_stochasticIntegralL2_apply` and for `E` an inner product space, the stochastic integral
preserves the inner product. -/
theorem inner_stochasticIntegralL2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : E →L[ℝ] F →L[ℝ] G} (hM : IsSquareIntegrable M 𝓕 P)
    (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖) (hν₀ : ν ({⊥} ×ˢ univ) = 0)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ν (Ioc u v ×ˢ A) = ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P) (V W : L2Predictable E 𝓕 ν) :
    ⟪stochasticIntegralL2 B hM ν V, stochasticIntegralL2 B hM ν W⟫_ℝ = ⟪V, W⟫_ℝ := by
  simp_rw [stochasticIntegralL2, ← LinearMap.extendOfIsometry_apply (integralL2ₗ B hM)
    denseRange_toL2Predictable (norm_integralL2ₗ_eq hM hB hν₀ hν)]
  exact LinearIsometry.inner_map_map _ V W

/-! ### Second moments of the increments -/

/-- Reduction to simple integrands. Let `r` be a closed relation, such as `≤` or `=`. If `r` holds
between the second moment over `A` of the increment on `(s, t]` of the elementary integral and
`c ∫_{(s, t] × A} ‖V‖² dν` for every simple process `V`, then it holds for every `V ∈ L²(ν)`. -/
private theorem setLIntegral_eNorm_stochasticIntegralL2_sub_sq_rel (hM : IsSquareIntegrable M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) {s t : ι} {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) {r : ℝ≥0∞ → ℝ≥0∞ → Prop}
    (hr : IsClosed {x : ℝ≥0∞ × ℝ≥0∞ | r x.1 x.2}) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ V : SimpleProcess E 𝓕, r (∫⁻ ω in A, ‖(V ●[B] M) t ω - (V ●[B] M) s ω‖ₑ ^ 2 ∂P)
      (c * ∫⁻ q in Ioc s t ×ˢ A, ‖V q.1 q.2‖ₑ ^ 2 ∂ν)) (V : L2Predictable E 𝓕 ν) :
    r (∫⁻ ω in A,
        ‖stochasticIntegralL2 B hM ν V t ω - stochasticIntegralL2 B hM ν V s ω‖ₑ ^ 2 ∂P)
      (c * ∫⁻ q in Ioc s t ×ˢ A, ‖V q‖ₑ ^ 2 ∂ν) := by
  refine denseRange_toL2Predictable.induction_on (p := fun V : L2Predictable E 𝓕 ν ↦
    r (∫⁻ ω in A,
        ‖stochasticIntegralL2 B hM ν V t ω - stochasticIntegralL2 B hM ν V s ω‖ₑ ^ 2 ∂P)
      (c * ∫⁻ q in Ioc s t ×ˢ A, ‖V q‖ₑ ^ 2 ∂ν)) V ?_ fun W ↦ ?_
  · exact hr.preimage (((SquareIntegrable.continuous_setLIntegral_eNorm_sub_sq s t A).comp
      (stochasticIntegralL2 B hM ν).continuous).prodMk ((ENNReal.continuous_const_mul hc).comp
        (L2Predictable.continuous_setLIntegral_eNorm_sq
          (measurableSet_predictable_Ioc_prod s t hA))))
  · have h₁ : ∫⁻ ω in A, ‖integralL2ₗ B hM W t ω - integralL2ₗ B hM W s ω‖ₑ ^ 2 ∂P =
        ∫⁻ ω in A, ‖(W ●[B] M) t ω - (W ●[B] M) s ω‖ₑ ^ 2 ∂P := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [(coeFn_integralL2ₗ (B := B) hM W).ae_eq_eval t,
        (coeFn_integralL2ₗ (B := B) hM W).ae_eq_eval s] with ω ht hs
      rw [ht, hs]
    have h₂ : ∫⁻ q in Ioc s t ×ˢ A, ‖toL2Predictable E 𝓕 ν W q‖ₑ ^ 2 ∂ν =
        ∫⁻ q in Ioc s t ×ˢ A, ‖W q.1 q.2‖ₑ ^ 2 ∂ν := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_eq_of_ae_eq_trim (coeFn_toL2Predictable W)] with q hq
      rw [hq, uncurry]
    rw [stochasticIntegralL2_toL2Predictable hM hν, h₁, h₂]
    exact h W

/-- If `ν` dominates the masses `E[1_A ‖M v - M u‖²]` on the predictable rectangles, then for
`N = ∫ B(V, dM)`, `s ≤ t` and `A ∈ 𝓕 s`,
`E[1_A ‖N t - N s‖²] ≤ ‖B‖² ∫_{(s, t] × A} ‖V‖² dν`. -/
theorem setLIntegral_eNorm_stochasticIntegralL2_sub_sq_le (hM : IsSquareIntegrable M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (V : L2Predictable E 𝓕 ν) {s t : ι} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A,
        ‖stochasticIntegralL2 B hM ν V t ω - stochasticIntegralL2 B hM ν V s ω‖ₑ ^ 2 ∂P ≤
      ‖B‖ₑ ^ 2 * ∫⁻ q in Ioc s t ×ˢ A, ‖V q‖ₑ ^ 2 ∂ν :=
  setLIntegral_eNorm_stochasticIntegralL2_sub_sq_rel hM hν hA OrderClosedTopology.isClosed_le'
    (by finiteness) (fun W ↦ W.setLIntegral_eNorm_integral_sub_sq_le hM.martingale
      (fun u v _ huv _ ↦ hν u v huv) hst ((hM.memLp_two t).sub (hM.memLp_two s)) hA) V

/-- **The Itô isometry for the increments.** If `‖B e x‖ = ‖e‖ ‖x‖` and if `ν` gives the mass
`E[1_A ‖M v - M u‖²]` to the predictable rectangles `(u, v] × A`, then for `N = ∫ B(V, dM)`,
`s ≤ t` and `A ∈ 𝓕 s`, `E[1_A ‖N t - N s‖²] = ∫_{(s, t] × A} ‖V‖² dν`. So the measure `‖V‖² dν`
has for `N` the property that `ν` has for `M`. -/
theorem setLIntegral_eNorm_stochasticIntegralL2_sub_sq_eq (hM : IsSquareIntegrable M 𝓕 P)
    (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ν (Ioc u v ×ˢ A) = ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P)
    (V : L2Predictable E 𝓕 ν) {s t : ι} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A,
        ‖stochasticIntegralL2 B hM ν V t ω - stochasticIntegralL2 B hM ν V s ω‖ₑ ^ 2 ∂P =
      ∫⁻ q in Ioc s t ×ˢ A, ‖V q‖ₑ ^ 2 ∂ν := by
  rw [← one_mul (∫⁻ q in Ioc s t ×ˢ A, ‖V q‖ₑ ^ 2 ∂ν)]
  refine setLIntegral_eNorm_stochasticIntegralL2_sub_sq_rel hM
    (fun u v huv A hA ↦ (hν u v huv A hA).ge) hA isClosed_diagonal ENNReal.one_ne_top
    (fun W ↦ ?_) V
  rw [one_mul]
  exact W.setLIntegral_eNorm_integral_sub_sq_eq hM.martingale hB
    (fun u v _ huv _ ↦ hν u v huv) hst ((hM.memLp_two t).sub (hM.memLp_two s)) hA

end Dominating

/-! ### The isometry for the Doléans measure -/

/-- **The Itô isometry**, in its classical form. Let `M` be a Hilbert-valued square-integrable
martingale and let `A` have nondecreasing right-continuous paths and be such that `‖M‖² - A` is a
martingale, for example the predictable quadratic variation of `M`. If `‖B e x‖ = ‖e‖ ‖x‖`, then the
stochastic integral of `V` has squared norm `E[∫ ‖V_t‖² dA_t]` in `ℳ²(G)`. The Doléans measure of
`A` is finite by `IsSquareIntegrable.isFiniteMeasure_doleansMeasureOfMono`. -/
theorem eNorm_stochasticIntegralL2_doleansMeasureOfMono_sq {ι Ω E F G : Type*} [LinearOrder ι]
    [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {M : ι → Ω → F} {A : ι → Ω → ℝ} {B : E →L[ℝ] F →L[ℝ] G}
    [IsFiniteMeasure (P.doleansMeasureOfMono A)] (hM : IsSquareIntegrable M 𝓕 P)
    (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hB : ∀ e x, ‖B e x‖ = ‖e‖ * ‖x‖)
    (V : L2Predictable E 𝓕 (P.doleansMeasureOfMono A)) :
    ‖stochasticIntegralL2 B hM (P.doleansMeasureOfMono A) V‖ₑ ^ 2 =
      ∫⁻ ω, ∫⁻ t, ‖V (t, ω)‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω) ∂P := by
  have hA (t : ι) : Measurable (A t) := (hMA.stronglyMeasurable_of_sub
    (fun t ↦ ((hM.martingale.stronglyMeasurable t).norm.pow 2).mono (𝓕.le t)) t).measurable
  have hV : StronglyMeasurable V := (Lp.stronglyMeasurable V).mono 𝓕.predictable_le_prod
  have h := norm_stochasticIntegralL2_apply hM hB
    (Measure.doleansMeasureOfMono_singleton_bot_prod P A univ)
    (fun u v huv S hS ↦ hM.martingale.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono
      hA_rc huv (hM.memLp_two v) hS) V
  rw [← Measure.lintegral_doleansMeasureOfMono (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc)
    (hV.eNorm.pow_const 2).aemeasurable, ← ofReal_norm, h, ofReal_norm, Lp.eNorm_def,
    eLpNorm_trim _ (Lp.stronglyMeasurable V), eLpNorm_two_sq_eq_lintegral hV.aestronglyMeasurable]

end TauCeti
