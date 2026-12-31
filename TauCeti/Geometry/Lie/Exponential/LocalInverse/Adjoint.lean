/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Module
public import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Exponential.LocalInverse.ContMDiff

/-!
# The local logarithm is equivariant for conjugation

Let `G` be a finite-dimensional real Lie group whose Lie algebra carries an `Ad`-invariant norm, for
example a compact group. The exponentials of the vectors of norm less than a small `r` form an open
neighbourhood of the identity which is invariant under conjugation, and on it the local logarithm
`mulInvariantLog` is smooth, inverts the exponential and satisfies
`log (h g h⁻¹) = Ad_h (log g)`.

## Main results

* `TauCeti.Lie.exists_isOpen_forall_mulInvariantLog_conj`: the conjugation-invariant neighbourhoods
  on which the logarithm is equivariant.
-/

public section

noncomputable section

open Filter Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G]

/-- **The local logarithm is equivariant for conjugation.** If the norm of the Lie algebra is
`Ad`-invariant, then the identity has an open neighbourhood `W`, invariant under conjugation, on
which the local logarithm is smooth, has norm less than a given `r > 0`, inverts the exponential and
satisfies `log (h g h⁻¹) = Ad_h (log g)`. -/
theorem exists_isOpen_forall_mulInvariantLog_conj [IsIsometricSMul G (AdjointModule I G)] {r : ℝ}
    (hr : 0 < r) :
    ∃ W : Set G, IsOpen W ∧ 1 ∈ W ∧ ∀ g ∈ W,
      -- `GroupLieAlgebra I G` is `E` by definition; the ascription states smoothness of the
      -- logarithm as a map to the normed space `E`.
      ContMDiffAt I 𝓘(ℝ, E) ∞ (fun g : G ↦ (show E from mulInvariantLog (I := I) (G := G) g)) g ∧
      ‖AdjointModule.of (mulInvariantLog (I := I) (G := G) g)‖ < r ∧
      mulInvariantExp (I := I) (G := G) (mulInvariantLog (I := I) (G := G) g) = g ∧
      ∀ h : G, h * g * h⁻¹ ∈ W ∧ mulInvariantLog (I := I) (G := G) (h * g * h⁻¹) =
        adjointContinuousLinearMap (I := I) h (mulInvariantLog (I := I) (G := G) g) := by
  let e : AdjointModule I G → G := fun v ↦ mulInvariantExp (AdjointModule.of.symm v)
  let l : G → AdjointModule I G := fun g ↦ AdjointModule.of (mulInvariantLog g)
  have he₀ : e 0 = 1 := by simp only [e, map_zero, mulInvariantExp_zero]
  have hec : Continuous e := (contMDiff_mulInvariantExp (I := I) (G := G)).continuous.comp
    (AdjointModule.of (I := I) (G := G)).symm.continuous
  -- A neighbourhood of the identity on which the logarithm is smooth and inverts `exp`.
  have hO : ∀ᶠ g in 𝓝 (1 : G), (ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun g : G ↦ (show E from mulInvariantLog (I := I) (G := G) g)) g ∧ e (l g) = g) :=
    eventually_contMDiffAt_mulInvariantLog.and (eventually_mulInvariantExp_log.mono fun g hg ↦ by
      simpa [e, l] using hg)
  have hlog : ∀ᶠ v in 𝓝 (0 : AdjointModule I G), l (e v) = v := by
    have h := (AdjointModule.of (I := I) (G := G)).symm.continuous.tendsto 0
    rw [map_zero] at h
    filter_upwards [h.eventually (eventually_mulInvariantLog_exp (I := I) (G := G))] with v hv
    exact (congrArg AdjointModule.of hv).trans (ContinuousLinearEquiv.apply_symm_apply _ v)
  have hO' := (hec.tendsto 0).eventually (he₀.symm ▸ hO.eventually_nhds)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hlog.and hO')
  let δ := min ρ r
  have hδ (v : AdjointModule I G) (hv : ‖v‖ < δ) : l (e v) = v ∧ ∀ᶠ g in 𝓝 (e v),
      ContMDiffAt I 𝓘(ℝ, E) ∞
        (fun g : G ↦ (show E from mulInvariantLog (I := I) (G := G) g)) g ∧ e (l g) = g :=
    hball v (mem_ball_zero_iff.2 (hv.trans_le (min_le_left _ _)))
  have hconj (h : G) (v : AdjointModule I G) : h * e v * h⁻¹ = e (h • v) := by
    simp only [e, AdjointModule.of_symm_smul, adjointContinuousLinearMap_eq_coe,
      ContinuousLinearEquiv.coe_coe, conj_mulInvariantExp_eq_adjointContinuousLinearEquiv]
  refine ⟨e '' Metric.ball 0 δ, isOpen_iff_mem_nhds.2 ?_, ⟨0, by simp [δ, hρ, hr], he₀⟩, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    obtain ⟨hlv, hev⟩ := hδ v hv
    have hlc : ContinuousAt l (e v) :=
      (AdjointModule.of (I := I) (G := G)).continuous.continuousAt.comp
        hev.self_of_nhds.1.continuousAt
    filter_upwards [hev, hlc (Metric.isOpen_ball.mem_nhds
      (by rw [hlv]; exact mem_ball_zero_iff.2 hv : l (e v) ∈ Metric.ball 0 δ))] with g hg hgl
    exact ⟨l g, hgl, hg.2⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    obtain ⟨hlv, hev⟩ := hδ v hv
    have hsv (h : G) : ‖h • v‖ < δ := by
      have := dist_smul h v 0
      rw [smul_zero, dist_zero_right, dist_zero_right] at this
      rwa [this]
    refine ⟨hev.self_of_nhds.1, ?_, by simpa [e, l] using hev.self_of_nhds.2, fun h ↦ ⟨?_, ?_⟩⟩
    · exact (congrArg norm hlv).trans_lt (hv.trans_le (min_le_right _ _))
    · rw [hconj]
      exact ⟨h • v, mem_ball_zero_iff.2 (hsv h), rfl⟩
    · refine AdjointModule.of.injective ?_
      rw [hconj, ← AdjointModule.smul_of]
      exact (hδ _ (hsv h)).1.trans (congrArg (h • ·) hlv.symm)

end TauCeti.Lie
