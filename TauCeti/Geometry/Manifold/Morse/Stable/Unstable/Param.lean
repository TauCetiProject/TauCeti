/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Embedding
public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import TauCeti.Geometry.Manifold.Morse.NormalizedChart
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# The parametrization of the unstable manifold by the negative coordinates

Let `X` be an adapted pseudo-gradient of a Morse function `f` on a compact manifold `M`, with flow
`Φ`, and `φ` a Morse chart at a critical point `x` in which `X` is linear. The coordinates of
negative weight form a vector space `V` of dimension the index of `x`, on which the flow acts by
`c ↦ e^t c`. This file parametrizes the unstable manifold `W^u(x)` by `V`, by the map

`u(c) = Φ_T (φ⁻¹ (e^{-T} c))`,

where `T` is any time after which `e^{-t} c` stays in the chart; the result does not depend on it.
So `u` is `φ⁻¹` near `0`, and `Φ_s (u(c)) = u(e^s c)`.

The stable manifold is parametrized in `TauCeti.Geometry.Manifold.Morse.Stable.Embedding`, by the
stable subspace of the chart, with an explicit time `T` depending on a scale `δ`. Reversing the
pseudo-gradient turns that parametrization into `u`, which gives that `u` is a smooth embedding with
image `W^u(x)`. The reason to take `V` as the space of parameters, and a formula with no scale, is
that `V` carries the orientation data of the integral Morse complex (`TauCeti.MorseOrientation`),
and that the derivative of `u` is then the unstable frame
(`TauCeti.IsAdaptedPseudoGradient.unstableFrame`), which transports these orientations along
`W^u(x)`. This is what is needed to integrate forms over the oriented manifold `W^u(x)`
(`TauCeti.Geometry.Manifold.Morse.Stable.Unstable.Integral`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.unstableParam`: the parametrization of `W^u(x)`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `unstableParam_eq`: the defining formula, for every admissible time `T`.
* `flow_unstableParam`: the flow acts on the parameters by the scalings.
* `eventually_apply_unstableParam_le`: near the critical point, `f` decreases at least quadratically
  in the parameters.
* `isSmoothEmbedding_unstableParam` and `range_unstableParam`: the parametrization is a smooth
  embedding with image `W^u(x)`.
* `mfderiv_unstableParam`: its derivative is the unstable frame.
* `unstableFrame_unstableParam_self`: at the point of parameter `c`, the frame of `c` is `X`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.1.
-/

public section

open Filter Function Manifold Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {x : M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- For every `c` there is a time after which the vectors `e^{-t} d`, for `d` near `c`, stay in the
chart. -/
private theorem MorseChart.exists_forall_negativeExtend_mem_target
    (φ : MorseChart E f x) (c : {i // φ.weight i < 0} → ℝ) :
    ∃ T : ℝ, ∀ d : {i // φ.weight i < 0} → ℝ, ‖d‖ < ‖c‖ + 1 → ∀ t, T ≤ t →
      φ.negativeExtend (Real.exp (-t) • d) ∈ φ.toChart.target := by
  obtain ⟨r, hr, hrT⟩ := φ.exists_pos_forall_norm_lt_mem_target
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Real.exp (-T) * (‖c‖ + 1) < r := by
    have h : Tendsto (fun T : ℝ ↦ Real.exp (-T) * (‖c‖ + 1)) atTop (𝓝 (0 * (‖c‖ + 1))) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).mul_const _
    rw [zero_mul] at h
    exact (h.eventually (gt_mem_nhds hr)).exists
  refine ⟨T, fun d hd t ht ↦ ?_⟩
  have hdr : ‖Real.exp (-t) • d‖ < r := by
    rw [norm_smul_of_nonneg (Real.exp_pos _).le]
    refine lt_of_le_of_lt ?_ hT
    gcongr
  generalize Real.exp (-t) • d = d' at hdr ⊢
  simpa using hrT (φ.coord (φ.negativeExtend d')) (by simpa using hdr)

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) (φ : MorseChart E f x)

/-- The **parametrization of the unstable manifold** of the centre of the Morse chart `φ` by the
space of coordinates of negative weight: the point `Φ_T (φ⁻¹ (e^{-T} c))`, where `Φ` is the flow
and `T` is a time after which the vectors `e^{-t} c` stay in the chart. It is only meant as a
parametrization of `W^u(x)` when `X` is linear in the chart (the hypothesis `hφ`, satisfied for
instance by the chart of orientation data): then the result does not depend on the choice of `T`
(`TauCeti.IsAdaptedPseudoGradient.unstableParam_eq`) and is a smooth embedding with image `W^u(x)`
(`TauCeti.IsAdaptedPseudoGradient.range_unstableParam`). For other charts it is just a formula. -/
noncomputable def unstableParam (c : {i // φ.weight i < 0} → ℝ) : M :=
  let T := Classical.epsilon fun T : ℝ ↦
    ∀ t, T ≤ t → φ.negativeExtend (Real.exp (-t) • c) ∈ φ.toChart.target
  hX.flow T (φ.toChart.symm (φ.negativeExtend (Real.exp (-T) • c)))

variable {φ}
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
include hφ

/-- Flowing along the unstable axis of the chart: if the vectors `e^{-t} c` stay in the chart for
the times `t ≥ T`, the points `Φ_t (φ⁻¹ (e^{-t} c))` agree for these times. -/
private theorem flow_toChart_symm_negativeExtend_eq {c : {i // φ.weight i < 0} → ℝ} {T T' : ℝ}
    (hT : ∀ t, T ≤ t → φ.negativeExtend (Real.exp (-t) • c) ∈ φ.toChart.target) (hTT' : T ≤ T') :
    hX.flow T' (φ.toChart.symm (φ.negativeExtend (Real.exp (-T') • c))) =
      hX.flow T (φ.toChart.symm (φ.negativeExtend (Real.exp (-T) • c))) := by
  have hlin (s : ℝ) : φ.coord.symm (φ.linearFlow s
      (φ.coord (φ.negativeExtend (Real.exp (-T') • c)))) =
        φ.negativeExtend (Real.exp (-(T' - s)) • c) := by
    rw [φ.linearFlow_coord_negativeExtend, ← map_smul, LinearEquiv.symm_apply_apply, ← map_smul,
      smul_smul, ← Real.exp_add]
    congr 3
    ring
  have h := hX.flow_toChart_symm_of_forall_mem_uIcc φ hφ (t := T' - T)
    (z := φ.coord (φ.negativeExtend (Real.exp (-T') • c))) fun s hs ↦ by
      rw [uIcc_of_le (sub_nonneg.2 hTT')] at hs
      rw [hlin]
      exact hT _ (by linarith [hs.2])
  rw [hlin, LinearEquiv.symm_apply_apply, sub_sub_cancel] at h
  rw [← h, ← Flow.map_add, add_sub_cancel]

/-- **The parametrization does not depend on the time.** For every time `T` after which the
vectors `e^{-t} c` stay in the chart, the parametrization of `c` is `Φ_T (φ⁻¹ (e^{-T} c))`. -/
theorem unstableParam_eq {c : {i // φ.weight i < 0} → ℝ} {T : ℝ}
    (hT : ∀ t, T ≤ t → φ.negativeExtend (Real.exp (-t) • c) ∈ φ.toChart.target) :
    hX.unstableParam φ c = hX.flow T (φ.toChart.symm (φ.negativeExtend (Real.exp (-T) • c))) := by
  have h := Classical.epsilon_spec
    (p := fun T : ℝ ↦ ∀ t, T ≤ t → φ.negativeExtend (Real.exp (-t) • c) ∈ φ.toChart.target) ⟨T, hT⟩
  rw [unstableParam]
  exact (hX.flow_toChart_symm_negativeExtend_eq hφ h (le_max_left _ T)).symm.trans
    (hX.flow_toChart_symm_negativeExtend_eq hφ hT (le_max_right _ T))

/-- **The parametrization is equivariant.** The flow of the pseudo-gradient acts on the parameters
by the scalings: `Φ_s (u(c)) = u(e^s c)`. -/
theorem flow_unstableParam (s : ℝ) (c : {i // φ.weight i < 0} → ℝ) :
    hX.flow s (hX.unstableParam φ c) = hX.unstableParam φ (Real.exp s • c) := by
  obtain ⟨T, hT⟩ := φ.exists_forall_negativeExtend_mem_target c
  have hc := lt_add_one ‖c‖
  have hexp (t : ℝ) : Real.exp (-t) • Real.exp s • c = Real.exp (-(t - s)) • c := by
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [hX.unstableParam_eq hφ (hT c hc), hX.unstableParam_eq hφ (T := s + T) fun t ht ↦ ?_, hexp,
    add_sub_cancel_left, Flow.map_add]
  rw [hexp]
  exact hT c hc _ (by linarith)

/-- Near `0`, the parametrization is the inverse of the chart. -/
theorem eventually_unstableParam_eq :
    ∀ᶠ c in 𝓝 (0 : {i // φ.weight i < 0} → ℝ), φ.negativeExtend c ∈ φ.toChart.target ∧
      hX.unstableParam φ c = φ.toChart.symm (φ.negativeExtend c) := by
  obtain ⟨r, hr, hrT⟩ := φ.exists_pos_forall_norm_lt_mem_target
  filter_upwards [Metric.ball_mem_nhds 0 hr] with c hc
  have hT (t : ℝ) (ht : 0 ≤ t) : φ.negativeExtend (Real.exp (-t) • c) ∈ φ.toChart.target := by
    have h := φ.coord_symm_linearFlow_coord_negativeExtend_mem_target hrT (c := c)
      (by simpa using hc) (neg_nonpos.2 ht)
    rwa [φ.linearFlow_coord_negativeExtend, ← map_smul, LinearEquiv.symm_apply_apply,
      ← map_smul] at h
  exact ⟨by simpa using hT 0 le_rfl, by simpa using hX.unstableParam_eq hφ hT⟩

/-- **A Morse function decreases quadratically along an unstable manifold, near the critical
point**: `f (u(c)) ≤ f x - ‖c‖² / 2` for small parameters `c`. -/
theorem eventually_apply_unstableParam_le :
    ∀ᶠ c in 𝓝 (0 : {i // φ.weight i < 0} → ℝ), f (hX.unstableParam φ c) ≤ f x - ‖c‖ ^ 2 / 2 := by
  filter_upwards [hX.eventually_unstableParam_eq hφ] with c hc
  set y := φ.toChart.symm (φ.negativeExtend c)
  have hy : φ.toChart y = φ.negativeExtend c := φ.toChart.right_inv hc.1
  have hval := φ.apply_eq_sub_norm_normalizedChart_sq (φ.toChart.map_target hc.1)
    ((φ.forall_coord_eq_zero_iff_normalizedChart y).1 fun i hi ↦ by
      rw [hy, φ.coord_negativeExtend_of_not_weight_neg c hi.not_gt])
  have hle := pow_le_pow_left₀ (norm_nonneg _)
    (φ.norm_coord_le_sqrt_two_mul_norm_normalizedChart y) 2
  rw [hy, φ.norm_coord_negativeExtend, mul_pow, Real.sq_sqrt zero_le_two] at hle
  rw [hc.2, hval]
  linarith

/-- The parametrization sends `0` to the critical point. -/
theorem unstableParam_zero : hX.unstableParam φ 0 = x := by
  rw [(hX.eventually_unstableParam_eq hφ).self_of_nhds.2, map_zero, ← φ.apply_self,
    φ.toChart.left_inv φ.mem_source]

/-- **The parametrization of `W^u(x)` is that of the stable manifold of the reversed field.** The
unstable manifold of `x` for `X` is the stable manifold of `x` for `-X`, and `negativeExtend`
identifies the coordinates of negative weight with the stable subspace of the negated chart. In
particular the parametrization is a smooth embedding with image `W^u(x)`. -/
private theorem exists_linearEquiv_unstableParam_eq (hf : IsMorse 𝓘(ℝ, E) f)
    (h : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x) :
    ∃ (δ : ℝ) (e : ({i // φ.weight i < 0} → ℝ) ≃ₗ[ℝ] (φ.neg h).stableSubspace),
      hX.unstableParam φ = (hX.neg hf).stableParam (φ.neg h) δ ∘ e ∧
      IsSmoothEmbedding 𝓘(ℝ, (φ.neg h).stableSubspace) 𝓘(ℝ, E) ∞
        ((hX.neg hf).stableParam (φ.neg h) δ) ∧
      range ((hX.neg hf).stableParam (φ.neg h) δ) = hX.flow.unstableSet x := by
  obtain ⟨δ, hδ, hδT, hemb, hrange, -, -⟩ :=
    (hX.neg hf).exists_isSmoothEmbedding_stableParam (φ.neg h) (φ.coord_mfderiv_neg hφ h)
  let e : ({i // φ.weight i < 0} → ℝ) ≃ₗ[ℝ] (φ.neg h).stableSubspace :=
    LinearEquiv.ofBijective (φ.negativeExtend.codRestrict _ fun c ↦
        (φ.mem_neg_stableSubspace_iff h).2 fun _ hi ↦ φ.coord_negativeExtend_of_not_weight_neg c hi)
      ⟨fun c c' hc ↦ φ.injective_negativeExtend (congrArg Subtype.val hc), fun v ↦
        ⟨φ.negativeCoord v, Subtype.ext (φ.negativeExtend_negativeCoord
          ((φ.mem_neg_stableSubspace_iff h).1 v.property))⟩⟩
  have he (c) : (e c : E) = φ.negativeExtend c := rfl
  refine ⟨δ, e, funext fun c ↦ ?_, hemb, by rw [hrange, hX.unstableSet_eq_stableSet_neg hf]⟩
  -- The time used by the parametrization of the stable manifold is admissible.
  have hT (t : ℝ) (ht : Real.log (1 + ‖e c‖ / δ) ≤ t) :
      φ.negativeExtend (Real.exp (-t) • c) ∈ φ.toChart.target := by
    have h' := hδT (Real.exp (-t) • e c) <| by
      refine lt_of_le_of_lt ?_ ((φ.neg h).norm_exp_neg_log_smul_lt hδ (e c))
      rw [norm_smul_of_nonneg (Real.exp_pos _).le, norm_smul_of_nonneg (Real.exp_pos _).le]
      gcongr
    rwa [φ.neg_toChart, ← map_smul, he] at h'
  rw [hX.unstableParam_eq hφ hT, comp_apply]
  simp [stableParam_def, hX.neg_flow hf, he]

/-- **The parametrization of the unstable manifold is a smooth embedding.** -/
theorem isSmoothEmbedding_unstableParam (hf : IsMorse 𝓘(ℝ, E) f) :
    IsSmoothEmbedding 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) ∞ (hX.unstableParam φ) := by
  obtain ⟨δ, e, heq, hemb, -⟩ := hX.exists_linearEquiv_unstableParam_eq hφ hf
    (hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero φ.mfderiv_self)
  rw [heq]
  exact isSmoothEmbedding_comp_continuousLinearEquiv e.toContinuousLinearEquiv hemb

/-- **The parametrization covers the unstable manifold.** Its image is `W^u(x)`. -/
theorem range_unstableParam (hf : IsMorse 𝓘(ℝ, E) f) :
    range (hX.unstableParam φ) = hX.flow.unstableSet x := by
  obtain ⟨δ, e, heq, -, hrange⟩ := hX.exists_linearEquiv_unstableParam_eq hφ hf
    (hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero φ.mfderiv_self)
  rw [heq, e.surjective.range_comp, hrange]

/-- The parametrization takes values in the unstable manifold. -/
theorem unstableParam_mem_unstableSet (hf : IsMorse 𝓘(ℝ, E) f) (c : {i // φ.weight i < 0} → ℝ) :
    hX.unstableParam φ c ∈ hX.flow.unstableSet x :=
  hX.range_unstableParam hφ hf ▸ mem_range_self c

/-- **The derivative of the parametrization is the unstable frame.** At every `c`, the derivative
of the parametrization of `W^u(x)` is the unstable frame at the image of `c`. So the parametrization
carries an orientation of the coordinates of negative weight to the orientation of `W^u(x)` that it
induces through the frame. -/
theorem mfderiv_unstableParam (c : {i // φ.weight i < 0} → ℝ) :
    mfderiv 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) (hX.unstableParam φ) c =
      hX.unstableFrame φ (hX.unstableParam φ c) := by
  -- A time `T` admissible for all points near `c`.
  obtain ⟨T, hT⟩ := φ.exists_forall_negativeExtend_mem_target c
  set γ : ({i // φ.weight i < 0} → ℝ) → M := fun d ↦ φ.toChart.symm (φ.negativeExtend d)
  let L : ({i // φ.weight i < 0} → ℝ) →L[ℝ] ({i // φ.weight i < 0} → ℝ) :=
    Real.exp (-T) • .id ℝ _
  have heq : hX.unstableParam φ =ᶠ[𝓝 c] hX.flow T ∘ γ ∘ L := by
    filter_upwards [(continuous_norm.tendsto c).eventually (gt_mem_nhds (lt_add_one ‖c‖))]
      with d hd
    exact hX.unstableParam_eq hφ (hT d hd)
  have hc := hT c (lt_add_one ‖c‖)
  have hlin (t : ℝ) (ht : t ≤ 0) : φ.coord.symm (φ.linearFlow t (φ.coord (φ.negativeExtend
      (Real.exp (-T) • c)))) ∈ φ.toChart.target := by
    have h := hc (T - t) (by linarith)
    rwa [neg_sub, sub_eq_add_neg, Real.exp_add, ← smul_smul, map_smul,
      ← φ.coord.symm_apply_apply (Real.exp t • _), map_smul,
      ← φ.linearFlow_coord_negativeExtend] at h
  have hγ := (φ.contMDiffAt_toChart_symm_negativeExtend (hc T le_rfl)).mdifferentiableAt (by simp)
  have hflow := ((hX.contMDiff_flow_apply T).mdifferentiable (by simp) (γ (L c))).hasMFDerivAt
  have hcomp := hflow.comp c (hγ.hasMFDerivAt.comp c L.hasMFDerivAt)
  have h0 := zero_mem_linearBackwardTimes_toChart_symm_negativeExtend (hX := hX) hlin
  ext d : 1
  have hF := unstableFrame_flow hφ h0 T d
  rw [hX.unstableFrame_toChart_symm_negativeExtend_eq_mfderiv hφ hlin] at hF
  rw [(hcomp.congr_of_eventuallyEq heq).mfderiv, show hX.unstableParam φ c = _ from
    heq.self_of_nhds]
  refine Eq.trans ?_ hF.symm
  -- The derivative of the scaling by `e^{-T}` multiplies by `e^{-T}`.
  exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flow T) (γ (L c)))
    (map_smul (mfderiv 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) γ (L c)) (Real.exp (-T)) d)).trans
      (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flow T) (γ (L c))) _ _)

/-- **The unstable frame on the parameter is the pseudo-gradient**: the derivative of
`s ↦ u(e^s c) = Φ_s (u(c))` at `s = 0`. -/
theorem unstableFrame_unstableParam_self (hf : IsMorse 𝓘(ℝ, E) f) (c : {i // φ.weight i < 0} → ℝ) :
    hX.unstableFrame φ (hX.unstableParam φ c) c = X (hX.unstableParam φ c) := by
  have hexp : HasFDerivAt (fun s : ℝ ↦ Real.exp s • c)
      (ContinuousLinearMap.toSpanSingleton ℝ c) 0 := by
    simpa using ((Real.hasDerivAt_exp 0).smul_const c).hasFDerivAt
  have hu := ((hX.isSmoothEmbedding_unstableParam hφ hf).isImmersion.contMDiff.mdifferentiable
    (by simp) (Real.exp 0 • c)).hasMFDerivAt.comp (0 : ℝ) hexp.hasMFDerivAt
  have hflow := hX.isMIntegralCurve_flow (hX.unstableParam φ c) 0
  rw [show (fun s ↦ hX.flow s (hX.unstableParam φ c)) =
    hX.unstableParam φ ∘ fun s : ℝ ↦ Real.exp s • c from
      funext fun s ↦ hX.flow_unstableParam hφ s c] at hflow
  rw [hX.mfderiv_unstableParam hφ] at hu
  have h : hX.unstableFrame φ (hX.unstableParam φ (Real.exp 0 • c)) ((1 : ℝ) • c) =
      (1 : ℝ) • X (hX.unstableParam φ (Real.exp 0 • c)) :=
    congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) (hasMFDerivAt_unique hu hflow)
  rwa [Real.exp_zero, one_smul, one_smul] at h

end IsAdaptedPseudoGradient

end TauCeti
