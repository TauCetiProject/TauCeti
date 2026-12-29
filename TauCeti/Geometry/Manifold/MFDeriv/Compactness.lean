/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.ExtChartAt
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Compactness of maps into a compact manifold with bounded tangent maps

Let `u n : M → N` be a sequence of differentiable maps from a σ-compact finite-dimensional manifold
without boundary to a compact Hausdorff manifold. If the tangent maps of the `u n` send vectors near
each vector `v` of `M`, for large `n`, into a compact subset of the tangent bundle of `N`, then a
subsequence of the `u n` converges locally uniformly to a continuous map
(`TauCeti.exists_strictMono_tendsto_of_tangentMap_mem_isCompact`). No metric on `M` or `N` is
chosen: the bound on the derivatives is stated in the tangent bundle, and the locally uniform
convergence as a joint limit in the index and the point.

This is the Arzelà–Ascoli theorem, applied to the maps `f ∘ u n` for a smooth injective map `f` of
`N` into a Euclidean space.

## Main results

* `TauCeti.equicontinuous_of_eventually_norm_mvfderiv_le`: maps into a normed space whose tangent
  maps are locally bounded, uniformly for large indices, are equicontinuous.
* `TauCeti.exists_strictMono_tendsto_of_tangentMap_mem_isCompact`: compactness of maps into a
  compact manifold with bounded tangent maps.

## References

* M. W. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 2, §1 and §4 (compact-open
  topologies on spaces of maps between manifolds).
-/

public section

open Bundle Filter Function Manifold Set Topology
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- If the tangent maps of the functions `h n` into a normed space are bounded near every vector for
large `n`, then so are their derivatives in the chart at `x`, near `x`. -/
private theorem exists_eventually_norm_fderiv_comp_extChartAt_symm_le [I.Boundaryless] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℕ → M → F}
    (hd : ∀ n, MDifferentiable I 𝓘(ℝ, F) (h n))
    (hb : ∀ v : TangentBundle I M, ∃ B : ℝ, ∀ᶠ p : ℕ × TangentBundle I M in atTop ×ˢ 𝓝 v,
      ‖mvfderiv I (h p.1) p.2.proj p.2.snd‖ ≤ B) (x : M) :
    ∃ C : ℝ, ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝 (extChartAt I x x),
      DifferentiableAt ℝ (h p.1 ∘ (extChartAt I x).symm) p.2 ∧
        ‖fderiv ℝ (h p.1 ∘ (extChartAt I x).symm) p.2‖ ≤ C := by
  let φ := extChartAt I x
  let b := Module.finBasis ℝ E
  have hr : range I ∈ 𝓝 (φ x) := by rw [I.range_eq_univ]; exact univ_mem
  have htarget : φ.target ∈ 𝓝 (φ x) :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  have hsymm {y : E} (hy : y ∈ φ.target) : MDifferentiableAt 𝓘(ℝ, E) I φ.symm y :=
    ((contMDiffOn_extChartAt_symm (n := 1) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hpartial (j) : ∃ B : ℝ, ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝 (φ x),
      ‖fderiv ℝ (h p.1 ∘ φ.symm) p.2 (b j)‖ ≤ B := by
    obtain ⟨B, hB⟩ := hb ⟨x, b j⟩
    refine ⟨B, ?_⟩
    have ht := TangentBundle.tendsto_tangentMap_extChartAt_symm (I := I) ⟨x, b j⟩ hr
    filter_upwards [(tendsto_fst.prodMk (ht.comp tendsto_snd)).eventually hB,
      tendsto_snd.eventually htarget] with p hp hpt
    have h₁ := mvfderiv_comp_apply p.2 (hd p.1 _) (hsymm hpt)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2).symm (b j))
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at h₁
    rw [h₁]
    exact hp
  choose B hB using hpartial
  obtain ⟨C, _, hop⟩ := b.exists_opNorm_le (F := F)
  refine ⟨C * ∑ j, |B j|, ?_⟩
  filter_upwards [eventually_all.2 hB, tendsto_snd.eventually htarget] with p hp hpt
  exact ⟨((hd p.1 _).comp p.2 (hsymm hpt)).differentiableAt,
    hop (by positivity) fun j ↦ (hp j).trans <| (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j ↦ |B j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))⟩

/-- **Equicontinuity from bounded tangent maps.** Maps from a manifold without boundary into a
normed space whose tangent maps are bounded near every tangent vector, uniformly for large indices,
are equicontinuous. -/
theorem equicontinuous_of_eventually_norm_mvfderiv_le [I.Boundaryless] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℕ → M → F}
    (hd : ∀ n, MDifferentiable I 𝓘(ℝ, F) (h n))
    (hb : ∀ v : TangentBundle I M, ∃ B : ℝ, ∀ᶠ p : ℕ × TangentBundle I M in atTop ×ˢ 𝓝 v,
      ‖mvfderiv I (h p.1) p.2.proj p.2.snd‖ ≤ B) : Equicontinuous h := by
  intro x
  let φ := extChartAt I x
  obtain ⟨D, hbound⟩ := exists_eventually_norm_fderiv_comp_extChartAt_symm_le hd hb x
  obtain ⟨S, hS, T, hT, hST⟩ := eventually_prod_iff.1 hbound
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hS
  obtain ⟨ρ, hρ, hρT⟩ := Metric.eventually_nhds_iff_ball.1 hT
  -- So a tail of the sequence, read in the chart, has derivatives bounded by `D` on a ball.
  have hball : EquicontinuousOn (fun n ↦ h (n + n₀) ∘ φ.symm) (Metric.ball (φ x) ρ) :=
    equicontinuousOn_of_forall_isCompact_norm_fderiv_le Metric.isOpen_ball
      (fun n z hz ↦ (hST (hn₀ _ (Nat.le_add_left n₀ n)) (hρT z hz)).1.differentiableWithinAt)
      fun _ _ hC ↦ ⟨D, fun n z hz ↦ (hST (hn₀ _ (Nat.le_add_left n₀ n)) (hρT z (hC hz))).2⟩
  have hφx := (hball (φ x) (Metric.mem_ball_self hρ)).equicontinuousAt
    (Metric.ball_mem_nhds _ hρ)
  refine equicontinuousAt_of_equicontinuousAt_add n₀ (fun U hU ↦ ?_)
    fun n _ ↦ (hd n).continuous.continuousAt
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt (I := I) x) (hφx U hU)] with y hy hyU n
  have h₁ := hyU n
  rw [comp_apply, comp_apply, show φ.symm (φ y) = y from φ.left_inv hy,
    show φ.symm (φ x) = x from φ.left_inv (mem_extChartAt_source x)] at h₁
  exact h₁

/-- **Compactness of maps with bounded tangent maps.** Let `u n : M → N` be differentiable maps from
a σ-compact manifold without boundary to a compact Hausdorff manifold. If for every tangent vector
`v` of `M` there is a compact subset of the tangent bundle of `N` which contains the images of
vectors near `v` under the tangent maps of the `u n` for large `n`, then a subsequence of the `u n`
converges locally uniformly to a continuous map. -/
theorem exists_strictMono_tendsto_of_tangentMap_mem_isCompact [I.Boundaryless]
    [FiniteDimensional ℝ E'] [IsManifold I' ∞ N] [CompactSpace N] [T2Space N]
    [SigmaCompactSpace M] {u : ℕ → M → N}
    (hu : ∀ n, MDifferentiable I I' (u n))
    (hK : ∀ v : TangentBundle I M, ∃ K : Set (TangentBundle I' N), IsCompact K ∧
      ∀ᶠ p : ℕ × TangentBundle I M in atTop ×ˢ 𝓝 v, tangentMap I I' (u p.1) p.2 ∈ K) :
    ∃ (φ : ℕ → ℕ) (w : M → N), StrictMono φ ∧ Continuous w ∧
      ∀ x, Tendsto (fun p : ℕ × M ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (w x)) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨d, f, hf, hfi, -⟩ :=
    (isCompact_univ (X := N)).exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I')
  have hfe : IsClosedEmbedding f := hf.continuous.isClosedEmbedding (injOn_univ.1 hfi)
  have hfd (y : N) : MDifferentiableAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f y :=
    hf.mdifferentiable (by simp) y
  have he : Equicontinuous fun n ↦ f ∘ u n := by
    refine equicontinuous_of_eventually_norm_mvfderiv_le (I := I)
      (fun n x ↦ (hfd _).comp x (hu n x)) fun v ↦ ?_
    obtain ⟨K, hKc, hKv⟩ := hK v
    have hc : Continuous fun q : TangentBundle I' N ↦
        ‖mvfderiv I' f q.proj q.snd‖ :=
      ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) _
        𝓘(ℝ, EuclideanSpace ℝ (Fin d))).continuous.comp
          (ContMDiff.continuous_tangentMap hf (by simp))).norm
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨B, hKv.mono fun p hp ↦ ?_⟩
    have h₁ := hB _ hp
    rw [norm_norm] at h₁
    rw [mvfderiv_comp_apply _ (hfd _) (hu _ _)]
    exact h₁
  obtain ⟨g, φ, hφ, hlim⟩ := ArzelaAscoli.exists_strictMono_tendsto
    (f := fun n ↦ (⟨f ∘ u n, hf.continuous.comp (hu n).continuous⟩ : C(M, _))) he
    fun x ↦ ⟨range f, isCompact_range hf.continuous, fun n ↦ mem_range_self _⟩
  have hjoint (x : M) : Tendsto (fun p : ℕ × M ↦ f (u (φ p.1) p.2)) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) := by
    have h₁ := tendstoLocallyUniformly_iff_forall_tendsto.1
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hlim) x
    exact Uniform.tendsto_nhds_right.2 (((Uniform.continuousAt_iff'_right.1
      g.continuous.continuousAt).comp tendsto_snd).uniformity_trans h₁)
  have hg (x : M) : g x ∈ range f := hfe.isClosed_range.mem_of_tendsto (hjoint x)
    (.of_forall fun p ↦ mem_range_self _)
  choose w hw using hg
  refine ⟨φ, w, hφ, hfe.continuous_iff.2 (g.continuous.congr fun x ↦ (hw x).symm), fun x ↦ ?_⟩
  rw [hfe.isInducing.tendsto_nhds_iff, hw]
  exact hjoint x

end TauCeti
