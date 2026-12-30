/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Integrals of pullbacks of forms are bounded in Sobolev norm

Let `u : W → M` be a map from a finite-dimensional space to a compact manifold and `μ` a measure on
`W`. Suppose that the pullback along `u` of every continuous `k`-form `θ` on `M`, evaluated on fixed
vectors `b` of `W`, is integrable. For `dim M < 2 s` this forces an estimate, by the closed graph
theorem: `∫_W |(u^* θ)(b)| dμ ≤ C ‖θ‖_{H^s}` for a constant `C` independent of `θ`
(`TauCeti.SquareChartPartition.exists_integral_norm_mpullback_apply_le`).

The case in view is that of the parametrization of an unstable manifold of a Morse–Smale
pseudo-gradient, along which continuous forms are integrable although the unstable manifold is not
compact.

## Main results

* `TauCeti.SquareChartPartition.exists_integral_norm_mpullback_apply_le`: the estimate.

## References

* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module
open scoped ContDiff Manifold Topology

universe u

namespace TauCeti.SquareChartPartition

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] {k : ℕ} {κ : Type*} [Fintype κ]
  (P : SquareChartPartition κ 𝓘(ℝ, E) ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x))
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] {μ : Measure W}

/-- Evaluation of the continuous representative of `w ∈ H^s` at a point, on fixed vectors, is
continuous in `w`. -/
private theorem continuous_continuousSection_apply_apply {s : ℝ} (hs : finrank ℝ E < 2 * s) (x : M)
    (v : Fin k → E) : Continuous fun w : P.sobolevSpace s ↦
      (P.continuousSection hs w x : E [⋀^Fin k]→L[ℝ] ℝ) v := by
  have h : Continuous fun w : P.sobolevSpace s ↦ P.continuousSection hs w x :=
    (FiberBundle.totalSpaceMk_isInducing (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) x).continuous_iff.2
      ((P.continuous_totalSpace_continuousSection hs).comp (Continuous.prodMk_left x))
  exact (ContinuousAlternatingMap.apply ℝ E ℝ v).continuous.comp h

/-- **Integrals of pullbacks are bounded in Sobolev norm.** Let `u : W → M` be a map to a compact
manifold and `b` vectors of `W`. If `(u^* θ)(b)` is integrable for every continuous `k`-form `θ` on
`M` and `dim M < 2 s`, then `∫ |(u^* θ)(b)| ≤ C ‖θ‖_{H^s}` for a constant `C` and every smooth
`k`-form `θ`. -/
theorem exists_integral_norm_mpullback_apply_le {s : ℝ} (hs : finrank ℝ E < 2 * s) (u : W → M)
    (b : Fin k → W)
    (hint : ∀ θ : RoughForm 𝓘(ℝ, E) M ℝ k, IsSmoothForm 𝓘(ℝ, E) 0 θ →
      Integrable (fun c ↦ mpullback 𝓘(ℝ, W) 𝓘(ℝ, E) u θ c b) μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : SmoothForm 𝓘(ℝ, E) M ℝ k,
      ∫ c, ‖mpullback 𝓘(ℝ, W) 𝓘(ℝ, E) u θ.val c b‖ ∂μ ≤
        C * ‖P.ofContMDiffSection s (SmoothBundleForm.toContMDiffSection θ)‖ := by
  have hsmooth (w : P.sobolevSpace s) :
      IsSmoothForm 𝓘(ℝ, E) 0 (P.continuousSection hs w : RoughForm 𝓘(ℝ, E) M ℝ k) :=
    (isSmoothForm_def 0 _).2 (contMDiff_zero_iff.2
      ((P.continuous_totalSpace_continuousSection hs).comp (Continuous.prodMk_right w)))
  -- Integration of the pullback of the continuous representative, as a map to `L¹`.
  let L : P.sobolevSpace s →ₗ[ℝ] Lp ℝ 1 μ :=
    { toFun w := (hint _ (hsmooth w)).toL1
      map_add' w w' := by
        rw [← Integrable.toL1_add, Integrable.toL1_eq_toL1_iff]
        refine .of_forall fun c ↦ ?_
        simp only [map_add]
        rfl
      map_smul' a w := by
        rw [RingHom.id_apply, ← Integrable.toL1_smul, Integrable.toL1_eq_toL1_iff]
        refine .of_forall fun c ↦ ?_
        simp only [map_smul]
        rfl }
  have hL (w : P.sobolevSpace s) : L w =ᵐ[μ] fun c ↦
      mpullback 𝓘(ℝ, W) 𝓘(ℝ, E) u (P.continuousSection hs w) c b :=
    Integrable.coeFn_toL1 (hint _ (hsmooth w))
  -- Its graph is closed: a limit in `L¹` is an almost everywhere limit of a subsequence, and
  -- convergence in `H^s` implies pointwise convergence.
  have hcont : Continuous L := L.continuous_of_seq_closed_graph fun w w₀ y hw hy ↦ by
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
    refine Lp.ext ?_
    filter_upwards [hae, ae_all_iff.2 fun i ↦ hL (w (ns i)), hL w₀] with c hc hci hc₀
    rw [hc₀]
    refine tendsto_nhds_unique hc ?_
    simp only [Function.comp_apply, hci]
    have hval (w : P.sobolevSpace s) :
        mpullback 𝓘(ℝ, W) 𝓘(ℝ, E) u (P.continuousSection hs w) c b =
          (P.continuousSection hs w (u c) : E [⋀^Fin k]→L[ℝ] ℝ)
            fun i ↦ mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E) u c (b i) := mpullback_apply _ _ c b
    simp only [hval]
    exact ((P.continuous_continuousSection_apply_apply hs (u c) _).tendsto w₀).comp
      (hw.comp hns.tendsto_atTop)
  let T : P.sobolevSpace s →L[ℝ] Lp ℝ 1 μ := ⟨L, hcont⟩
  refine ⟨‖T‖, T.opNorm_nonneg, fun θ ↦ le_trans (le_of_eq ?_) (T.le_opNorm _)⟩
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [hL (P.ofContMDiffSection s (SmoothBundleForm.toContMDiffSection θ))] with c hc
  refine congrArg norm (Eq.trans ?_ hc.symm)
  rw [P.continuousSection_ofContMDiffSection hs]
  exact congrArg (fun A : RoughForm 𝓘(ℝ, E) M ℝ k ↦ mpullback 𝓘(ℝ, W) 𝓘(ℝ, E) u A c b)
    (funext fun x ↦ (SmoothBundleForm.toContMDiffSection_apply θ x).symm)

end TauCeti.SquareChartPartition
