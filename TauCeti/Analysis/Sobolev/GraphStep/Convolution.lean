/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Sobolev.GraphStep.Density
import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Young
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Convolution on vector-valued `W^{1,p}`

Let `E` be a finite-dimensional real normed space with an additive Haar measure, let `V` and `W` be
Banach spaces, and let `L : K × V → W` be a continuous bilinear map. For `p < ∞` and
`1/r + 1/p = 1 + 1/q`, Young's inequality bounds the convolution along `L` of `k ∈ Lʳ(E; K)` and
`u ∈ Lᵖ(E; V)` in `L^q(E; W)`. If `u` has a weak derivative `Du ∈ Lᵖ`, then `k ⋆ u` has the weak
derivative `k ⋆ Du ∈ L^q`. This file proves this, and bundles the convolution as a continuous
bilinear map `Lʳ(E; K) × W^{1,p}(E; V) → W^{1,q}(E; W)`.

The kernel need not be smooth or compactly supported, and it may be operator-valued: for
`K = V →L[ℝ] W` and the evaluation `L`, the convolution is `x ↦ ∫ k(y) (u(x - y)) dy`.

The derivative is computed classically for smooth compactly supported `u`. Such fields are dense in
`W^{1,p}`, and the graph of the weak derivative is closed.

## Main declarations

* `ContinuousLinearMap.convolutionW1pL`: convolution as a continuous bilinear map.
* `ContinuousLinearMap.coeFn_prev_convolutionW1pL`,
  `ContinuousLinearMap.coeFn_weakFDeriv_convolutionW1pL`: its field `k ⋆ u` and its weak derivative
  `k ⋆ Du`.
* `ContinuousLinearMap.norm_prev_convolutionW1pL_le`,
  `ContinuousLinearMap.norm_weakFDeriv_convolutionW1pL_le`: Young's inequality for both.
* `MeasureTheory.MemLp.convolutionW1pL`: the operator given by a fixed operator-valued kernel in
  `Lʳ`, represented by the pointwise convolutions of the field and of its weak derivative
  (`MeasureTheory.MemLp.coeFn_prev_convolutionW1pL`,
  `MeasureTheory.MemLp.coeFn_weakFDeriv_convolutionW1pL`). It depends continuously on the kernel
  (`MeasureTheory.MemLp.norm_convolutionW1pL_apply_sub_le`).
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open MeasureTheory TopologicalSpace
open scoped Convolution ENNReal

variable {E K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {μ : Measure E} [μ.IsAddHaarMeasure]
  [μ.IsNegInvariant] {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
  (L : K →L[ℝ] V →L[ℝ] W) (hp : p ≠ ∞) (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (k : Lp K r μ)
  (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp V p (μ.restrict (⊤ : Opens E)))))

/-- The class of `k ⋆ u` in `L^q(μ)`. -/
private def convPrev : Lp W q μ := L.convolutionLpL μ h k (topBaseL _ u)

/-- The class of `k ⋆ Du` in `L^q(μ)`. -/
private def convDeriv : Lp (E →L[ℝ] W) q μ :=
  (L.precompR E).convolutionLpL μ h k
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ) (weakFDeriv _ u))

/-- The classes of `k ⋆ u` and `k ⋆ Du` as a jet that depends continuously on `u`. -/
private def convJetL :
    WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp V p (μ.restrict (⊤ : Opens E)))) →L[ℝ]
      WeakDerivStepJetLp μ ⊤ q (Lp W q (μ.restrict (⊤ : Opens E))) W :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp <|
    ((castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap.comp ((L.convolutionLpL μ h k).comp (topBaseL _))).prod <|
      (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap.comp <| ((L.precompR E).convolutionLpL μ h k).comp <|
          (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).toContinuousLinearEquiv
            |>.toContinuousLinearMap.comp (weakFDerivL _)

/-! The two components of `convJetL` are `convPrev` and `convDeriv` by definition: the
projections of `WithLp.prodContinuousLinearEquiv` undo the pairing `ContinuousLinearMap.prod`. -/

omit [CompleteSpace W] in
private theorem fst_convJetL : WithLp.fst (convJetL L h k u) =
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).symm (convPrev L h k u) := rfl

omit [CompleteSpace W] in
private theorem snd_convJetL : WithLp.snd (convJetL L h k u) =
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).symm (convDeriv L h k u) := by
  rw [convDeriv, ← weakFDerivL_apply]
  rfl

omit [CompleteSpace W] in
private theorem coeFn_convPrev :
    ⇑(convPrev L h k u) =ᵐ[μ] (k : E → K) ⋆[L, μ] ⇑(prev _ u) := by
  refine (L.coeFn_convolutionLpL h k _).trans (.of_eq ?_)
  rw [coeFn_topBaseL, ContinuousLinearMap.id_apply]

omit [CompleteSpace W] in
private theorem coeFn_convDeriv :
    ⇑(convDeriv L h k u) =ᵐ[μ] (k : E → K) ⋆[L.precompR E, μ] ⇑(weakFDeriv _ u) := by
  refine ((L.precompR E).coeFn_convolutionLpL h k _).trans (.of_eq ?_)
  rw [funext (coeFn_castLpₗᵢ _ _)]

include hp in
/-- The jet of `k ⋆ u` and `k ⋆ Du` is in the graph. This holds for smooth compactly supported
fields, which are dense, and the graph is closed. -/
private theorem convJetL_mem : convJetL L h k u ∈ weakDerivStepSubmodule μ ⊤ q
    (ContinuousLinearMap.id ℝ (Lp W q (μ.restrict (⊤ : Opens E)))) := by
  refine induction_on_contDiff_hasCompactSupport hp u
    ((weakDerivStepSubmodule μ ⊤ q _).isClosed.preimage (convJetL L h k).continuous)
    fun v φ hφ hφc hv ↦ ?_
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hk : LocallyIntegrable k μ := (Lp.memLp k).locallyIntegrable Fact.out
  have hd (x : E) := hφc.hasFDerivAt_convolution_right L hk hφ₁ x
  have hDv : ⇑(weakFDeriv _ v) =ᵐ[μ] fderiv ℝ φ := by
    rw [← Measure.ae_restrict_coe_opens_top]
    exact ((hasWeakFDerivOn_base_prev _ v).congr_ae hv).ae_eq
      hφ₁.contDiffOn.hasWeakFDerivOn_fderiv
  rw [Measure.ae_restrict_coe_opens_top] at hv
  have h₁ : ⇑(convPrev L h k v) =ᵐ[μ] (k : E → K) ⋆[L, μ] φ :=
    (coeFn_convPrev L h k v).trans (.of_eq (convolution_congr L .rfl hv))
  have h₂ : ⇑(convDeriv L h k v) =ᵐ[μ] fderiv ℝ ((k : E → K) ⋆[L, μ] φ) := by
    refine (coeFn_convDeriv L h k v).trans (.of_eq ?_)
    rw [convolution_congr _ .rfl hDv]
    exact funext fun x ↦ (hd x).fderiv.symm
  have hweak : HasWeakFDerivOn μ ⊤ ((k : E → K) ⋆[L, μ] φ)
      (fderiv ℝ ((k : E → K) ⋆[L, μ] φ)) :=
    hasWeakFDerivOn_of_differentiableOn
      ((((Lp.memLp _).ae_eq h₂).locallyIntegrable Fact.out).locallyIntegrableOn _)
      fun x _ ↦ (hd x).differentiableAt
  rw [SetLike.mem_coe, mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn, fst_convJetL, snd_convJetL]
  refine (hweak.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [ae_restrict_of_ae h₁] with x hx
    rw [ContinuousLinearMap.id_apply, castLpₗᵢ_symm, coeFn_castLpₗᵢ, hx]
  · filter_upwards [ae_restrict_of_ae h₂] with x hx
    rw [castLpₗᵢ_symm, coeFn_castLpₗᵢ, hx]

/-- The convolution `k ⋆ u` as an element of `W^{1,q}`. -/
private def conv :
    WeakDerivStep μ ⊤ q (ContinuousLinearMap.id ℝ (Lp W q (μ.restrict (⊤ : Opens E)))) :=
  ⟨convJetL L h k u, convJetL_mem L hp h k u⟩

private theorem prev_conv : prev _ (conv L hp h k u) =
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).symm (convPrev L h k u) := by
  rw [prev_coe, conv, fst_convJetL]

private theorem weakFDeriv_conv : weakFDeriv _ (conv L hp h k u) =
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).symm (convDeriv L h k u) := by
  rw [weakFDeriv_coe, conv, snd_convJetL]

private theorem norm_prev_conv_le : ‖prev _ (conv L hp h k u)‖ ≤ ‖L‖ * ‖k‖ * ‖prev _ u‖ := by
  rw [prev_conv, LinearIsometryEquiv.norm_map, convPrev]
  refine (L.norm_convolutionLpL_apply_apply_le h k _).trans_eq ?_
  rw [norm_topBaseL, ContinuousLinearMap.id_apply]

private theorem norm_weakFDeriv_conv_le :
    ‖weakFDeriv _ (conv L hp h k u)‖ ≤ ‖L‖ * ‖k‖ * ‖weakFDeriv _ u‖ := by
  rw [weakFDeriv_conv, LinearIsometryEquiv.norm_map, convDeriv]
  refine ((L.precompR E).norm_convolutionLpL_apply_apply_le h k _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  gcongr
  exact L.norm_precompR_le E

private theorem norm_conv_le : ‖conv L hp h k u‖ ≤ ‖L‖ * ‖k‖ * ‖u‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq, mul_pow,
    norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq _ u, mul_add, ← mul_pow, ← mul_pow]
  gcongr
  · exact norm_prev_conv_le L hp h k u
  · exact norm_weakFDeriv_conv_le L hp h k u

omit k u in
/-- **Convolution from `W^{1,p}` to `W^{1,q}`** as a continuous bilinear map. Let
`L : K × V → W` be a continuous bilinear map into a Banach space, let `p < ∞` and
`1/r + 1/p = 1 + 1/q`. The convolution `k ⋆ u` along `L` of `k ∈ Lʳ(E; K)` and
`u ∈ W^{1,p}(E; V)` is in `W^{1,q}(E; W)`, with weak derivative `k ⋆ Du`. -/
def _root_.ContinuousLinearMap.convolutionW1pL : Lp K r μ →L[ℝ]
    WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp V p (μ.restrict (⊤ : Opens E)))) →L[ℝ]
      WeakDerivStep μ ⊤ q (ContinuousLinearMap.id ℝ (Lp W q (μ.restrict (⊤ : Opens E)))) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (conv L hp h)
      (fun k₁ k₂ u ↦ WeakDerivStep.ext <| by
        simp only [prev_add, prev_conv, convPrev, map_add, add_apply])
      (fun c k u ↦ WeakDerivStep.ext <| by
        simp only [prev_smul, prev_conv, convPrev, map_smul, smul_apply])
      (fun k u₁ u₂ ↦ WeakDerivStep.ext <| by simp only [prev_add, prev_conv, convPrev, map_add])
      (fun c k u ↦ WeakDerivStep.ext <| by simp only [prev_smul, prev_conv, convPrev, map_smul]))
    ‖L‖ fun k u ↦ by
      rw [LinearMap.mk₂_apply]
      exact norm_conv_le L hp h k u

private theorem convolutionW1pL_apply_apply :
    L.convolutionW1pL (μ := μ) hp h k u = conv L hp h k u :=
  rfl

/-- The convolution is represented by the pointwise convolution of the fields. -/
theorem _root_.ContinuousLinearMap.coeFn_prev_convolutionW1pL :
    ⇑(prev _ (L.convolutionW1pL (μ := μ) hp h k u)) =ᵐ[μ] (k : E → K) ⋆[L, μ] ⇑(prev _ u) := by
  filter_upwards [coeFn_convPrev L h k u] with x hx
  rw [← hx, convolutionW1pL_apply_apply, prev_conv, castLpₗᵢ_symm, coeFn_castLpₗᵢ]

/-- **The weak derivative of a convolution** is the convolution with the weak derivative:
`D(k ⋆ u) = k ⋆ Du`. -/
theorem _root_.ContinuousLinearMap.coeFn_weakFDeriv_convolutionW1pL :
    ⇑(weakFDeriv _ (L.convolutionW1pL (μ := μ) hp h k u)) =ᵐ[μ]
      (k : E → K) ⋆[L.precompR E, μ] ⇑(weakFDeriv _ u) := by
  filter_upwards [coeFn_convDeriv L h k u] with x hx
  rw [← hx, convolutionW1pL_apply_apply, weakFDeriv_conv, castLpₗᵢ_symm, coeFn_castLpₗᵢ]

/-- Young's inequality for the field: `‖k ⋆ u‖_q ≤ ‖L‖ ‖k‖_r ‖u‖_p`. -/
theorem _root_.ContinuousLinearMap.norm_prev_convolutionW1pL_le :
    ‖prev _ (L.convolutionW1pL (μ := μ) hp h k u)‖ ≤ ‖L‖ * ‖k‖ * ‖prev _ u‖ :=
  norm_prev_conv_le L hp h k u

/-- Young's inequality for the weak derivative: `‖D(k ⋆ u)‖_q ≤ ‖L‖ ‖k‖_r ‖Du‖_p`. -/
theorem _root_.ContinuousLinearMap.norm_weakFDeriv_convolutionW1pL_le :
    ‖weakFDeriv _ (L.convolutionW1pL (μ := μ) hp h k u)‖ ≤ ‖L‖ * ‖k‖ * ‖weakFDeriv _ u‖ :=
  norm_weakFDeriv_conv_le L hp h k u

/-- Young's inequality in the graph norm: `‖k ⋆ u‖ ≤ ‖L‖ ‖k‖_r ‖u‖`. -/
theorem _root_.ContinuousLinearMap.norm_convolutionW1pL_apply_apply_le :
    ‖L.convolutionW1pL (μ := μ) hp h k u‖ ≤ ‖L‖ * ‖k‖ * ‖u‖ :=
  norm_conv_le L hp h k u

/-- The bound for the difference of the convolutions with two kernels. It is stated for a general
kernel space because unification is slow on spaces of operators. -/
private theorem norm_convolutionW1pL_sub_apply_le (k' : Lp K r μ) :
    ‖L.convolutionW1pL (μ := μ) hp h k u - L.convolutionW1pL (μ := μ) hp h k' u‖ ≤
      ‖L‖ * ‖k - k'‖ * ‖u‖ := by
  rw [← sub_apply, ← map_sub]
  exact norm_conv_le L hp h _ u

end TauCeti.WeakDerivStep

/-! ### Operator-valued kernels -/

namespace MeasureTheory.MemLp

open TauCeti TauCeti.WeakDerivStep TopologicalSpace
open scoped Convolution ENNReal

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {μ : Measure E} [μ.IsAddHaarMeasure]
  [μ.IsNegInvariant] {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {k k' : E → V →L[ℝ] W}
  (hk : MemLp k r μ) (hk' : MemLp k' r μ) (hr : 1 ≤ r) (hp : p ≠ ∞) (h : r⁻¹ + p⁻¹ = 1 + q⁻¹)
  (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp V p (μ.restrict (⊤ : Opens E)))))

/-- **Convolution with an operator-valued kernel from `W^{1,p}` to `W^{1,q}`.** For `k ∈ Lʳ` with
values in `V →L[ℝ] W`, `p < ∞` and `1/r + 1/p = 1 + 1/q`, this is the operator from `W^{1,p}(E; V)`
to `W^{1,q}(E; W)` that sends `u` to `x ↦ ∫ t, k t (u (x - t)) ∂μ`. -/
noncomputable def convolutionW1pL :
    WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp V p (μ.restrict (⊤ : Opens E)))) →L[ℝ]
      WeakDerivStep μ ⊤ q (ContinuousLinearMap.id ℝ (Lp W q (μ.restrict (⊤ : Opens E)))) :=
  have : Fact (1 ≤ r) := ⟨hr⟩
  ContinuousLinearMap.convolutionW1pL (K := V →L[ℝ] W) (V := V) (W := W) (μ := μ)
    (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hp h (hk.toLp k)

/-- Convolution with an operator-valued kernel is represented by the pointwise convolution. -/
theorem coeFn_prev_convolutionW1pL : ⇑(prev _ (hk.convolutionW1pL hr hp h u)) =ᵐ[μ]
    k ⋆[ContinuousLinearMap.id ℝ (V →L[ℝ] W), μ] ⇑(prev _ u) := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  rw [← convolution_congr _ hk.coeFn_toLp .rfl]
  exact ContinuousLinearMap.coeFn_prev_convolutionW1pL (K := V →L[ℝ] W) _ hp h _ u

/-- The weak derivative of a convolution with an operator-valued kernel is the convolution with the
weak derivative, `x ↦ ∫ t, k t ∘L Du (x - t) ∂μ`. -/
theorem coeFn_weakFDeriv_convolutionW1pL : ⇑(weakFDeriv _ (hk.convolutionW1pL hr hp h u)) =ᵐ[μ]
    k ⋆[(ContinuousLinearMap.id ℝ (V →L[ℝ] W)).precompR E, μ] ⇑(weakFDeriv _ u) := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  rw [← convolution_congr _ hk.coeFn_toLp .rfl]
  exact ContinuousLinearMap.coeFn_weakFDeriv_convolutionW1pL (K := V →L[ℝ] W) _ hp h _ u

/-- Young's inequality for the field of a convolution: `‖k ⋆ u‖_q ≤ ‖k‖_r ‖u‖_p`. -/
theorem norm_prev_convolutionW1pL_le :
    ‖prev _ (hk.convolutionW1pL hr hp h u)‖ ≤ (eLpNorm k r μ).toReal * ‖prev _ u‖ := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  refine (ContinuousLinearMap.norm_prev_convolutionW1pL_le (K := V →L[ℝ] W) _ hp h _ u).trans ?_
  rw [Lp.norm_toLp]
  gcongr
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg ContinuousLinearMap.norm_id_le

/-- Young's inequality for the weak derivative of a convolution:
`‖D(k ⋆ u)‖_q ≤ ‖k‖_r ‖Du‖_p`. -/
theorem norm_weakFDeriv_convolutionW1pL_le :
    ‖weakFDeriv _ (hk.convolutionW1pL hr hp h u)‖ ≤
      (eLpNorm k r μ).toReal * ‖weakFDeriv _ u‖ := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  refine (ContinuousLinearMap.norm_weakFDeriv_convolutionW1pL_le (K := V →L[ℝ] W) _ hp h _ u).trans
    ?_
  rw [Lp.norm_toLp]
  gcongr
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg ContinuousLinearMap.norm_id_le

/-- **Young's inequality for the difference of two kernels.** In `W^{1,q}`, the convolutions of
`u ∈ W^{1,p}` with `k` and `k'` differ by at most `‖k - k'‖_r ‖u‖`. -/
theorem norm_convolutionW1pL_apply_sub_le :
    ‖hk.convolutionW1pL hr hp h u - hk'.convolutionW1pL hr hp h u‖ ≤
      (eLpNorm (k - k') r μ).toReal * ‖u‖ := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  refine (norm_convolutionW1pL_sub_apply_le (K := V →L[ℝ] W) _ hp h (hk.toLp k) u
    (hk'.toLp k')).trans ?_
  rw [← toLp_sub, Lp.norm_toLp]
  gcongr
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg ContinuousLinearMap.norm_id_le

end MeasureTheory.MemLp
