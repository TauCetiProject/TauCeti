/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Gluing families of linear maps between tangent spaces along a pair of maps

Let `f : Q → M` and `g : Q → N` be maps from a manifold `Q`, and consider families of linear maps
`A q : T_{f q} M → T_{g q} N`, smooth in the tangent coordinates `inTangentCoordinates` of Mathlib,
in which the smoothness of `mfderiv` along a map is stated. Such families are not sections of a
vector bundle over `Q` with a Mathlib bundle structure, so the gluing theorem for sections,
`exists_contMDiffSection_forall_mem_convex_of_local`, does not apply to them directly.

This file proves the corresponding local-to-global principle
(`TauCeti.exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local`): if `S q` is a
convex set of linear maps for every `q`, and near every point of `Q` there is a family of maps
`A q ∈ S q`, `C^n` in tangent coordinates, then there is one such family on all of `Q`. The local
families are glued by a smooth partition of unity: in the tangent coordinates at a point, the
glued family is the corresponding combination of the coordinate expressions of the local families
(`ContinuousLinearMap.inCoordinates_finsum`), and its values are convex combinations of values
lying in the convex sets `S q`.

## Main results

* `TauCeti.exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local`: families of linear
  maps between tangent spaces with values in convex sets glue along a pair of maps.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E F E' H G H' M N Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ F G} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold I 1 M] [IsManifold K 1 N]
  [IsManifold J ∞ Q]

/-- **Families of linear maps between tangent spaces glue.** Let `f : Q → M` and `g : Q → N` be
maps from a Hausdorff `σ`-compact manifold `Q` modelled on a finite-dimensional space, and let
`S q` be a convex set of linear maps `T_{f q} M → T_{g q} N` for every `q`. If every point of `Q`
has an open neighbourhood `U` with a family `A q ∈ S q` for `q ∈ U` which is `C^n` in tangent
coordinates at the points of `U`, then there is a family `A q ∈ S q` for all `q` which is `C^n` in
tangent coordinates everywhere. -/
theorem exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local [T2Space Q]
    [SigmaCompactSpace Q] {n : ℕ∞} {f : Q → M} {g : Q → N}
    {S : ∀ q, Set (TangentSpace I (f q) →L[ℝ] TangentSpace K (g q))} (hS : ∀ q, Convex ℝ (S q))
    (hloc : ∀ q₀, ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧
      ∃ A : ∀ q, TangentSpace I (f q) →L[ℝ] TangentSpace K (g q),
        (∀ q ∈ U, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) n (inTangentCoordinates I K f g A q) q) ∧
        ∀ q ∈ U, A q ∈ S q) :
    ∃ A : ∀ q, TangentSpace I (f q) →L[ℝ] TangentSpace K (g q),
      (∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) n (inTangentCoordinates I K f g A q) q) ∧
      ∀ q, A q ∈ S q := by
  choose U hUo hqU A hAs hAm using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate J isClosed_univ U hUo
    fun q _ ↦ mem_iUnion.2 ⟨q, hqU q⟩
  refine ⟨fun q ↦ ∑ᶠ j, ρ j q • A j q, fun q₀ ↦ ?_, fun q ↦ ?_⟩
  · -- In tangent coordinates at `q₀`, the glued family is the glued coordinate expressions.
    have heq : inTangentCoordinates I K f g (fun q ↦ ∑ᶠ j, ρ j q • A j q) q₀ =
        fun q ↦ ∑ᶠ j, ρ j q • inTangentCoordinates I K f g (A j) q₀ q := by
      funext q
      -- The sum runs over the finitely many `j` with `ρ j q ≠ 0`.
      rw [inTangentCoordinates,
        ContinuousLinearMap.inCoordinates_finsum (ϕ := fun j ↦ ρ j q • A j q)
          ((ρ.locallyFinite.point_finite q).subset fun j hj ↦
            Function.support_smul_subset_left _ _ hj)]
      simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates_smul]
    rw [heq]
    exact ρ.contMDiffAt_finsum fun j hj ↦ hAs j q₀ (hρ j hj)
  · exact (hS q).finsum_mem (fun j ↦ ρ.nonneg j q) (ρ.sum_eq_one (mem_univ q))
      fun j hj ↦ hAm j q (hρ j (subset_tsupport _ hj))

end TauCeti
