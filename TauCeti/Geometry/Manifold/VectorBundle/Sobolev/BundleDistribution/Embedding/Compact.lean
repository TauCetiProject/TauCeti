/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Compact

/-!
# `H^s`-bounded smooth sections take values in a compact set

Let `V` be a smooth real vector bundle of finite rank over a compact manifold `M` of dimension `n`,
and let `H^s(V)` be the Sobolev space of distributional sections of `V`
(`TauCeti.SquareChartPartition.sobolevSpace`), for a real order `s` with `2 s > n`. `V` carries no
metric, and pointwise bounds on sections are expressed by compact subsets of its total space. By the
Sobolev embedding `H^s ⊆ C⁰` (`TauCeti.SquareChartPartition.continuousSection`), a family of smooth
sections which is bounded in `H^s` takes its values in a compact set: the readings of the continuous
representatives in the charts of a finite bundle atlas are bounded by the `H^s` norm.

## Main results

* `TauCeti.SquareChartPartition.exists_isCompact_forall_mem_of_norm_ofContMDiffSection_le`: the
  compact set.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

universe u

namespace TauCeti.SquareChartPartition

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))

/-- The readings in a chart of the continuous representatives of the elements of `H^s`, `2 s > n`,
are bounded by the `H^s` norm. -/
private theorem exists_norm_coord_continuousSection_le {s : ℝ} (hs : finrank ℝ E < 2 * s)
    (A : FiniteBundleAtlas E M F V) (i : Fin A.n) :
    ∃ C, 0 ≤ C ∧ ∀ (w : B.sobolevSpace s), ∀ y ∈ A.image i,
      ‖A.coord i (B.continuousSection hs w) y‖ ≤ C * ‖w‖ := by
  have hsub := A.closure_image_subset_target_inter_preimage_baseSet i
  have : CompactSpace (closure (A.image i : Set E)) :=
    isCompact_iff_compactSpace.1 (A.isCompact_closure_image i)
  have hc : Continuous fun p : B.sobolevSpace s × closure (A.image i : Set E) ↦
      A.coord i (B.continuousSection hs p.1) p.2 :=
    (continuous_snd.comp ((A.triv i).continuousOn.comp_continuous
      ((B.continuous_totalSpace_continuousSection hs).comp (continuous_fst.prodMk
        ((A.chart i).continuousOn_symm.comp_continuous
          (continuous_subtypeVal.comp continuous_snd) fun p ↦ (hsub p.2.property).1)))
      fun p ↦ (A.triv i).mem_source.2 (hsub p.2.property).2)).congr fun p ↦
        (A.coord_def i _ _).symm
  -- The readings as a continuous map to the continuous functions on the closure of the image.
  let G := ContinuousMap.curry ⟨_, hc⟩
  have hG : G 0 = 0 := ContinuousMap.ext fun y ↦ by
    simp only [G, ContinuousMap.curry_apply, ContinuousMap.coe_mk, map_zero, zero_apply,
      A.coord_def, Pi.zero_apply]
    exact congrArg Prod.snd ((A.triv i).zeroSection ℝ (hsub y.property).2)
  obtain ⟨ε, hε, hεG⟩ := Metric.continuousAt_iff.1 G.continuous.continuousAt 1 one_pos
  refine ⟨2 / ε, by positivity, fun w y hy ↦ ?_⟩
  obtain hw | hw := (norm_nonneg w).eq_or_lt
  · rw [norm_eq_zero.1 hw.symm, map_zero, A.coord_zero i hy]
    simp
  -- By homogeneity it suffices to bound `w` of norm `ε / 2`.
  have hc₀ : 0 < ε / (2 * ‖w‖) := by positivity
  have h := hεG (x := (ε / (2 * ‖w‖)) • w) (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hc₀.le, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hw.ne', ← half_lt_self_iff] at *
    linarith)
  rw [hG, dist_zero_right] at h
  have h' :=
    (ContinuousMap.norm_coe_le_norm (G ((ε / (2 * ‖w‖)) • w)) ⟨y, subset_closure hy⟩).trans h.le
  simp only [G, ContinuousMap.curry_apply, ContinuousMap.coe_mk, map_smul, A.coord_smul i _ _ hy,
    norm_smul, Real.norm_of_nonneg hc₀.le] at h'
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  calc ‖A.coord i (B.continuousSection hs w) y‖ * ε
      = 2 * ‖w‖ * (ε / (2 * ‖w‖) * ‖A.coord i (B.continuousSection hs w) y‖) := by
        field_simp
    _ ≤ 2 * ‖w‖ * 1 := by gcongr
    _ = 2 * ‖w‖ := mul_one _

/-- **`H^s`-bounded sections take values in a compact set** for a real order `s` with `2 s > n`,
where `n` is the dimension of `M`: for every `R` there is a compact subset of the total space of `V`
which contains the values of all smooth sections of `V` whose `H^s` norm is at most `R`. -/
theorem exists_isCompact_forall_mem_of_norm_ofContMDiffSection_le {s : ℝ}
    (hs : finrank ℝ E < 2 * s) (R : ℝ) :
    ∃ K : Set (TotalSpace F V), IsCompact K ∧ ∀ u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
      ‖B.ofContMDiffSection s u‖ ≤ R → ∀ x, TotalSpace.mk' F x (u x) ∈ K := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := E) (M := M) (F := F) (V := V)
  -- The readings of the continuous representatives in chart `i` are bounded by the `H^s` norm.
  choose C hC₀ hC using B.exists_norm_coord_continuousSection_le hs A
  obtain ⟨K, hK, hKu⟩ := A.exists_isCompact_forall_mem_of_norm_coord_le fun i ↦ C i * R
  refine ⟨K, hK, fun u huR ↦ hKu u fun i y hy ↦ ?_⟩
  have h := hC i (B.ofContMDiffSection s u) y hy
  rw [continuousSection_ofContMDiffSection] at h
  exact h.trans (mul_le_mul_of_nonneg_left huR (hC₀ i))

end TauCeti.SquareChartPartition
