/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Orthogonal projections onto approximating subspaces

Let `U i` be subspaces of an inner product space `E`, indexed along a filter `l`, such that every
vector is a limit along `l` of vectors `w i ∈ U i`; the subspaces need not be nested, as in a
sequence of finite-element spaces on refined meshes. By the best-approximation property, the
orthogonal projections onto `U i` then converge pointwise to the identity, and since they have
norm at most `1`, they also map convergent families to convergent families. Mathlib's
`Submodule.starProjection_tendsto_self` is the case of a monotone family with dense union.

## Main results

* `Submodule.tendsto_starProjection_self_of_exists_tendsto`: if `v` is a limit of
  vectors of `U i`, the projections of `v` onto `U i` converge to `v`.
* `Submodule.tendsto_starProjection_of_tendsto`: if the projections onto `U i` converge to `v`
  at `v` and `v i → v`, then the projections of `v i` converge to `v`.
* `Submodule.tendsto_starProjection_self_of_tendsto_infDist`: if the distance of `v` to `U i`
  tends to `0`, the projections of `v` onto `U i` converge to `v`.

The lemmas `tendsto_starProjection_self_of_exists_tendsto` and
`tendsto_starProjection_of_tendsto` are adapted from local steps of
`tendsto_inner_galerkinCovariance` in
`MSSS/Lattice/SPDE.lean` of https://github.com/bjbraams/lean-MSSS.
-/

public section

open Filter
open scoped Topology

namespace Submodule

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {l : Filter ι} {U : ι → Submodule 𝕜 E} [∀ i, (U i).HasOrthogonalProjection]

/-- If `v` is a limit along `l` of vectors `w i ∈ U i`, then the orthogonal projections
of `v` onto `U i` converge to `v`. -/
theorem tendsto_starProjection_self_of_exists_tendsto {v : E}
    (hv : ∃ w : ι → E, (∀ i, w i ∈ U i) ∧ Tendsto w l (𝓝 v)) :
    Tendsto (fun i ↦ (U i).starProjection v) l (𝓝 v) := by
  obtain ⟨w, hw, hlim⟩ := hv
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hlim
  calc ‖(U i).starProjection v - v‖ = ‖v - (U i).starProjection v‖ := norm_sub_rev _ _
    _ = ⨅ x : U i, ‖v - (x : E)‖ := starProjection_minimal v
    _ ≤ ‖v - w i‖ :=
      ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨w i, hw i⟩ : U i)
    _ = ‖w i - v‖ := norm_sub_rev _ _

/-- If the distance of `v` to `U i` tends to `0`, then the orthogonal projections of `v` onto
`U i` converge to `v`. -/
theorem tendsto_starProjection_self_of_tendsto_infDist {v : E}
    (hv : Tendsto (fun i ↦ Metric.infDist v (U i : Set E)) l (𝓝 0)) :
    Tendsto (fun i ↦ (U i).starProjection v) l (𝓝 v) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_comm _ v, dist_starProjection_eq_infDist] using hv

/-- If the orthogonal projections onto `U i` converge to `v` at `v` and `v i → v`, then the
projections of `v i` onto `U i` converge to `v`. -/
theorem tendsto_starProjection_of_tendsto {v : ι → E} {v₀ : E}
    (hU : Tendsto (fun i ↦ (U i).starProjection v₀) l (𝓝 v₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i ↦ (U i).starProjection (v i)) l (𝓝 v₀) := by
  have herr : Tendsto (fun i ↦ (U i).starProjection (v i - v₀)) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hv ⊢
    simp only [sub_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i ↦ (U i).norm_starProjection_apply_le _) hv
  simpa only [map_sub, sub_add_cancel, zero_add] using herr.add hU

end Submodule
