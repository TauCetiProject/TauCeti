/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Orbit
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Compact convergence of orbit derivatives of smooth vectors

Convergence in the smooth-vector topology is uniform convergence on every compact
set of the orbit maps and all their left-invariant word derivatives. The forward
implication uses the uniform operator bound on a compact set. For the reverse
implication it suffices to evaluate each word derivative at the identity.

## References

* W. Casselman, *Canonical Extensions of Harish-Chandra Modules to Representations of G*,
  Canadian Journal of Mathematics 41 (1989), Lemmas 1.1–1.2.
-/

open scoped ContDiff Manifold

namespace ContRepresentation.LieSmoothSpace

open Filter Topology TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι : Type*} [Fintype ι]
  {X : ι → LeftInvariantDerivation I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- A net converges in the word-seminorm topology precisely when every left-invariant word
derivative of its orbit maps converges uniformly on every compact subset of the group. The empty
word includes convergence of the orbit maps themselves. -/
public theorem tendsto_nhds_iff_tendstoUniformlyOn_frameDerivWord [CompleteSpace V]
    (hπ : ∀ v, Continuous fun g ↦ π g v) {A : Type*} {l : Filter A}
    {u : A → LieSmoothSpace I π X} {v : LieSmoothSpace I π X} :
    Tendsto u l (𝓝 v) ↔
      ∀ (w : List ι) (K : Set G), IsCompact K →
        TendstoUniformlyOn
          (fun a ↦ frameDerivWord I (fun j ↦ mulInvariantVectorField
            (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint (X j))) w
              (fun g ↦ π g ((u a).toSmooth : V)))
          (frameDerivWord I (fun j ↦ mulInvariantVectorField
            (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint (X j))) w
            (fun g ↦ π g (v.toSmooth : V))) l K := by
  classical
  simp only [frameDerivWord_orbit]
  constructor
  · intro hu w K hK
    obtain ⟨B, hB, hbound⟩ := exists_norm_apply_le_of_isCompact hπ hK
    refine tendstoUniformlyOn_of_dist_le
      (u := fun a ↦ B * seminormFamily I π X w.length (u a - v)) ?_
      (.of_forall fun a g hg ↦ ?_)
    · simpa only [mul_zero] using ((tendsto_nhds.1 hu) w.length).const_mul B
    · have happ := hbound g hg (wordAction I π X w (u a - v).toSmooth)
      have hle := norm_wordAction_le_wordSeminorm X (k := w.length) (w := w) le_rfl
        (u a - v).toSmooth
      simpa only [dist_eq_norm, seminormFamily_apply, toSmooth_sub, map_sub,
        Submodule.coe_sub] using happ.trans (mul_le_mul_of_nonneg_left hle hB)
  · intro hu
    apply tendsto_nhds_of_forall_tendsto_wordAction
    intro w
    simpa only [map_one, one_apply_eq_self] using
      tendstoUniformlyOn_singleton_iff_tendsto.1 (hu w {1} isCompact_singleton)

end ContRepresentation.LieSmoothSpace
