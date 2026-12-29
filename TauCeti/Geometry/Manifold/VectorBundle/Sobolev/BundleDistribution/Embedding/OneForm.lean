/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# One-forms small in `H^s` are uniformly small

Let `M` be a compact Riemannian manifold of dimension `n` and `V → M` a vector bundle whose fibre
norm is continuous. For `n < 2 s` the Sobolev space `H^s` embeds into the continuous sections
(`TauCeti.SquareChartPartition.continuousSection`), so a smooth `V`-valued one-form `α` close to
zero in `H^s` is uniformly small: `|α(w)| ≤ δ |w|` for every tangent vector `w`
(`TauCeti.SquareChartPartition.eventually_forall_ofContMDiffSection_eq_norm_apply_le`).

The proof only uses the continuity of the embedding and the compactness of the unit ball bundle of
`TM`.
-/

public section

noncomputable section

open Bundle Filter Module
open scoped Manifold ContDiff Topology

namespace TauCeti.SquareChartPartition

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

variable {ν : Type*} [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, NormedSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm F V]
  (B : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **One-forms small in `H^s` are uniformly small**, `dim M < 2 s`: for every `δ > 0`, the smooth
`V`-valued one-forms `α` which are close enough to zero in `H^s` satisfy `|α(w)| ≤ δ |w|` for every
tangent vector `w`. -/
theorem eventually_forall_ofContMDiffSection_eq_norm_apply_le
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s),
      ∀ α : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] F, fun x : M ↦ TangentSpace I₀ x →L[ℝ] V x⟯,
        B.ofContMDiffSection s α = a → ∀ x w, ‖α x w‖ ≤ δ * ‖w‖ := by
  have hK : IsCompact {v : TangentBundle I₀ M | v.proj ∈ Set.univ ∧ ‖v.snd‖ ≤ 1} :=
    isCompact_univ.norm_le_bundle 1
  -- The continuous representative of `a ∈ H^s` is jointly continuous in `a` and the vector.
  have hc : Continuous fun p : B.sobolevSpace s × TangentBundle I₀ M ↦
      ‖B.continuousSection hs p.1 p.2.proj p.2.snd‖ :=
    (ContinuousFiberNorm.continuous_norm (F := F) (E := V)).comp
      (Continuous.clm_bundle_apply (𝕜 := ℝ)
        ((B.continuous_totalSpace_continuousSection hs).comp (continuous_fst.prodMk
          ((FiberBundle.continuous_proj _ _).comp continuous_snd))) continuous_snd)
  have h0 (v : TangentBundle I₀ M) : ‖B.continuousSection hs 0 v.proj v.snd‖ = 0 := by
    rw [map_zero, Pi.zero_apply, zero_apply, norm_zero]
  have hev := hK.eventually_forall_of_forall_eventually
    (P := fun (a : B.sobolevSpace s) v ↦ ‖B.continuousSection hs a v.proj v.snd‖ < δ)
    fun v _ ↦ hc.continuousAt.eventually_lt_const ((h0 v).trans_lt hδ)
  filter_upwards [hev] with a ha α hα x w
  subst hα
  simp only [B.continuousSection_ofContMDiffSection] at ha
  rcases eq_or_ne w 0 with rfl | hw
  · rw [map_zero, norm_zero (E := V x), norm_zero (E := TangentSpace I₀ x), mul_zero]
  · have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h := (ha ⟨x, ‖w‖⁻¹ • w⟩ ⟨Set.mem_univ _, by simp [norm_smul, hw'.ne']⟩).le
    rwa [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hw', mul_comm] at h

end TauCeti.SquareChartPartition
