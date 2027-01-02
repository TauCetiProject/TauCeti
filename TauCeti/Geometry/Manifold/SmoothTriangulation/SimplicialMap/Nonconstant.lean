/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.SimplicialMap.Orientation
import TauCeti.Geometry.Manifold.SmoothTriangulation.Null

/-!
# Non-constancy of orientation-preserving simplicial maps

An orientation-preserving simplicial map on a smoothly triangulated manifold of positive dimension
is non-constant on each nonempty open subset. Every such subset meets an open top simplex, where
the map has invertible differential. This applies in particular to the range of an open map.
-/

public section

open Set Module Filter AbstractSimplicialComplex
open TauCeti.Manifold.Orientation
open _root_.PreAbstractSimplicialComplex (SimplicialMap)
open scoped Manifold Topology

namespace TauCeti.IsOrientationPreservingSimplicialMap

variable {α β : Type*} [DecidableEq β] {A : AbstractSimplicialComplex α}
  {B : AbstractSimplicialComplex β} {s : SimplicialMap A.toPreAbstractSimplicialComplex
    B.toPreAbstractSimplicialComplex}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {κM : Realization A ≃ₜ M}
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N] {κN : Realization B ≃ₜ N} {ι : Type*} [Fintype ι] [Nonempty ι]
  {oM : Manifold.Orientation I M ι} {oN : Manifold.Orientation J N ι}

/-- A map with nonempty open range has non-constant composite with an orientation-preserving
simplicial map out of a smoothly triangulated manifold of positive dimension. -/
theorem exists_ne_comp_of_isOpen_range [MeasurableSpace E] [BorelSpace E]
    (h : IsOrientationPreservingSimplicialMap oM oN κM κN s)
    (hM : IsSmoothTriangulation I 1 κM) {X : Type*} [Nonempty X]
    {q : X → M} (hq : IsOpen (range q)) :
    ∃ x y, (simplicialManifoldMap κM κN s ∘ q) x ≠ (simplicialManifoldMap κM κN s ∘ q) y := by
  let p := simplicialManifoldMap κM κN s
  obtain ⟨z, hz, hzr⟩ :=
    (Manifold.dense_of_mem_ae hM.ae_card_support_eq).exists_mem_open hq (range_nonempty q)
  have hz' : (κM.symm z).val.support.card = finrank ℝ E + 1 := hz
  have hp : IsOrientationPreservingAt oM oN p z := by
    exact isOrientationPreservingSimplicialMap_iff.mp h
      (carrier A (κM.symm z)) (by simpa only [carrier_val] using hz') z
      ⟨κM.symm z, (carrier_val A (κM.symm z)).symm, κM.apply_symm_apply z⟩
  have hinj := hp.isInvertible_mfderiv.injective
  have hrange := hq.mem_nhds hzr
  obtain ⟨x, _⟩ := hzr
  by_contra! hconst
  have heq : p =ᶠ[𝓝 z] fun _ ↦ p (q x) := by
    filter_upwards [hrange] with y hy
    obtain ⟨w, rfl⟩ := hy
    exact hconst w x
  have hzero : mfderiv I J p z = 0 := by
    rw [heq.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  have : Nontrivial (TangentSpace I z) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [oM.finrank_tangentSpace_eq z]
    exact Fintype.card_pos)
  obtain ⟨v, hv⟩ := _root_.exists_ne (0 : TangentSpace I z)
  exact hv (hinj (by simp [hzero]))

end TauCeti.IsOrientationPreservingSimplicialMap
