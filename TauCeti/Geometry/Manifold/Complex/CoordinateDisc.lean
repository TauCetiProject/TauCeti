/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Coordinate discs on a Riemann surface

Around each point `b` of a Riemann surface `S`, and inside any neighbourhood of `b`, there is an
open embedding `φ : ℂ → S` with `φ 0 = b` that is pseudoholomorphic at `0` with injective
derivative there (`TauCeti.exists_isOpenEmbedding_isPseudoholomorphicAt_zero`). It is the inverse
of a chart after the radial diffeomorphism `OpenPartialHomeomorph.univBall` of `ℂ` onto a small
ball, so it is smooth, but it is complex linear to first order only at `0`: the radial map is not
holomorphic away from the origin.

Such a map lets a statement about the local orientation of `S` at `b` be read on all of `ℂ`, for
instance when a frame of a bundle over `S` is chosen along it.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

/-- **A coordinate disc on a Riemann surface.** Around each point `b`, inside a given
neighbourhood of `b`, there is an open embedding `φ : ℂ → S` with `φ 0 = b`, pseudoholomorphic at
`0` with injective derivative there. It is the inverse of a chart after a radial diffeomorphism of
`ℂ` onto a small ball, so it is complex linear to first order at `0` but not elsewhere. -/
theorem exists_isOpenEmbedding_isPseudoholomorphicAt_zero {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] (b : S) {U : Set S}
    (hU : U ∈ 𝓝 b) :
    ∃ φ : C(ℂ, S), IsOpenEmbedding φ ∧ φ 0 = b ∧ range φ ⊆ U ∧
      IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ S) φ 0 ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0) := by
  set χ := chartAt ℂ b
  have hb : χ b ∈ χ.target := χ.map_source (mem_chart_source ℂ b)
  have hV : χ.target ∩ χ.symm ⁻¹' U ∈ 𝓝 (χ b) :=
    Filter.inter_mem (χ.open_target.mem_nhds hb)
      ((χ.continuousAt_symm hb).preimage_mem_nhds (by rwa [χ.left_inv (mem_chart_source ℂ b)]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hmem : ∀ z : ℂ, OpenPartialHomeomorph.univBall (χ b) r z ∈ χ.target ∩ χ.symm ⁻¹' U :=
    fun z ↦ hball (OpenPartialHomeomorph.univBall_mem_ball hr _ z)
  set P := (OpenPartialHomeomorph.univBall (χ b) r).trans χ.symm
  have hPs : P.source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source,
      OpenPartialHomeomorph.symm_source, univ_inter, eq_univ_iff_forall]
    exact fun z ↦ (hmem z).1
  set z := OpenPartialHomeomorph.univBall (χ b) r 0
  -- `φ` is the inverse chart after the radial map, whose derivative at `0` is `r • id`.
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OpenPartialHomeomorph.univBall (χ b) r) 0
      (r • ContinuousLinearMap.id ℝ ℂ) := by
    rw [← OpenPartialHomeomorph.fderiv_univBall_zero hr (χ b)]
    exact ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero
      0).hasFDerivAt.hasMFDerivAt
  have hu : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ ℂ)
      (OpenPartialHomeomorph.univBall (χ b) r) 0 :=
    isPseudoholomorphicAt_of_hasMFDerivAt hd fun w ↦
      (congrArg (r • ·) (ofComplexManifold_apply (E := ℂ) (0 : ℂ) w)).trans
        ((smul_comm r Complex.I (show ℂ from w)).trans
          (ofComplexManifold_apply (E := ℂ) z (r • w)).symm)
  have hχ := isPseudoholomorphicAt_chartAt_symm (E := ℂ) (M := S) (x₀ := b) (hmem 0).1
  rw [← ofComplexManifold_self_eq_constSmooth] at hχ
  -- The inverse chart is the inverse of the extended chart, with invertible derivative.
  have hχe : (χ.symm : ℂ → S) = (extChartAt 𝓘(ℝ, ℂ) b).symm := by
    rw [extChartAt_coe_symm]
    rfl
  have hinv : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) b).symm z).IsInvertible :=
    isInvertible_mfderiv_extChartAt_symm (by simpa [z] using (hmem 0).1)
  -- The underlying function of `P` is `χ.symm ∘ univBall (χ b) r`.
  have hPc : (P : ℂ → S) = χ.symm ∘ OpenPartialHomeomorph.univBall (χ b) r :=
    OpenPartialHomeomorph.coe_trans _ _
  refine ⟨⟨P, continuousOn_univ.1 (hPs ▸ P.continuousOn)⟩, P.isOpenEmbedding hPs, ?_,
    ?_, hχ.comp hu, ?_⟩
  · rw [ContinuousMap.coe_mk, hPc, Function.comp_apply,
      OpenPartialHomeomorph.univBall_apply_zero, χ.left_inv (mem_chart_source ℂ b)]
  · rintro _ ⟨z, rfl⟩
    exact (hmem z).2
  · rw [ContinuousMap.coe_mk, hPc, hχe]
    -- `erw`: `HasMFDerivAt.comp` states the derivative of the composite with the underlying
    -- function of `univBall` written as a field projection rather than as a coercion.
    erw [((mdifferentiableAt_of_isInvertible_mfderiv hinv).hasMFDerivAt.comp 0 hd).mfderiv]
    exact fun v w h ↦ smul_right_injective ℂ hr.ne' (hinv.injective h)

end TauCeti
