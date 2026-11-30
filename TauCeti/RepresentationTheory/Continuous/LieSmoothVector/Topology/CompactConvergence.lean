/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Orbit
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Compact convergence of orbit derivatives of smooth vectors

Convergence in the smooth-vector topology is uniform convergence on every compact
set of the orbit maps and all their left-invariant word derivatives. The forward
implication uses the uniform operator bound on a compact set. For the reverse
implication it suffices to evaluate each word derivative at the identity.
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
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hBδ⟩ := exists_pos_mul_lt hε B
    have hword := ((withSeminorms I π X).tendsto_nhds u v).1 hu w.length δ hδ
    filter_upwards [hword] with a ha g hg
    rw [seminormFamily_apply] at ha
    rw [dist_comm, dist_eq_norm, ← map_sub, ← Submodule.coe_sub, ← map_sub, ← toSmooth_sub]
    exact (hbound g hg _).trans_lt <| (mul_le_mul_of_nonneg_left
      ((norm_wordAction_le_wordSeminorm X le_rfl _).trans ha.le) hB).trans_lt hBδ
  · intro hu
    refine tendsto_nhds.2 fun k ↦ ?_
    simp only [seminormFamily_apply, wordSeminorm_apply, toSmooth_sub, map_sub, Submodule.coe_sub]
    rw [show (0 : ℝ) = ∑ _ : BoundedWord ι k, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun w _ ↦ tendsto_iff_norm_sub_tendsto_zero.1 ?_
    simpa using tendstoUniformlyOn_singleton_iff_tendsto.1
      (hu (List.ofFn w.2) {1} isCompact_singleton)

end ContRepresentation.LieSmoothSpace
