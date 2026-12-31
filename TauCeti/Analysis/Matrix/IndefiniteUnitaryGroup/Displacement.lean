/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ProperAction
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.MetricSpace.IsometricSMul
import TauCeti.Topology.MetricSpace.ProperlyDiscontinuous

/-!
# Small displacements over compact subsets of the ball quotient

For a discrete subgroup of the projective unitary group, all elements moving a given point
sufficiently little have a common fixed point in the ball. A single threshold works over a
compact subset of the quotient, even in the presence of torsion.

## Main results

* `IsCompact.exists_pos_forall_ballDist_smul_lt_imp_smul_eq_self` gives the uniform threshold.
* `Subgroup.tendsto_quotientMk_cocompact_of_tendsto_ballDist_smul` shows that points with
  vanishing displacement under fixed-point-free elements escape every compact part of the quotient.
-/

public section

open Filter Metric MulAction Set Topology TauCeti TauCeti.Matrix

namespace Subgroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)} [DiscreteTopology Γ]

/-- Over a compact subset of the quotient there is a uniform displacement threshold.
At each point all elements moving it less than this threshold have a common fixed point
in the open ball. -/
theorem _root_.IsCompact.exists_pos_forall_ballDist_smul_lt_imp_smul_eq_self
    {K : Set (orbitRel.Quotient Γ (ball (0 : EuclideanSpace 𝕜 q) 1))} (hK : IsCompact K) :
    ∃ ε > 0, ∀ x : ball (0 : EuclideanSpace 𝕜 q) 1, Quotient.mk _ x ∈ K →
      ∃ y : ball (0 : EuclideanSpace 𝕜 q) 1, ∀ γ ∈ Γ, ballDist (γ • x).val x.val < ε →
        γ • y = y := by
  obtain ⟨L, hL, hsub⟩ := (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ)
    (T := ball (0 : EuclideanSpace 𝕜 q) 1)).isOpenMap.exists_isCompact_subset_image hK
      (subset_range_of_surjective Quotient.mk_surjective K)
  obtain ⟨ε, hε, hsmall⟩ := (hL.image HyperbolicBall.homeomorphBall.symm.continuous)
    |>.exists_pos_forall_dist_smul_lt_imp_smul_eq_self Γ
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  obtain ⟨z, hz, he⟩ := hsub hx
  obtain ⟨g, rfl⟩ := orbitRel_apply.mp (Quotient.exact he)
  obtain ⟨y, hy⟩ := hsmall _ (mem_image_of_mem _ hz)
  refine ⟨g.val⁻¹ • y.toBall, fun γ hγ hdist ↦ ?_⟩
  let k := g.val * γ * g.val⁻¹
  have hk : k ∈ Γ := Γ.mul_mem (Γ.mul_mem g.property hγ) (Γ.inv_mem g.property)
  have hd : dist (k • HyperbolicBall.homeomorphBall.symm (g • x))
      (HyperbolicBall.homeomorphBall.symm (g • x)) < ε := by
    rw [dist_conj_smul, HyperbolicBall.dist_def]
    simpa only [Subgroup.smul_def, HyperbolicBall.homeomorphBall_symm_apply,
      HyperbolicBall.toBall_smul, inv_smul_smul] using hdist
  have hf := hy ⟨k, hk⟩ (by rwa [mk_smul])
  rw [mk_smul, ← mem_fixedBy, HyperbolicBall.mem_fixedBy_iff, mem_fixedBy] at hf
  rw [mul_smul, mul_smul] at hf
  exact eq_inv_smul_iff.mpr hf

variable (Γ) in
/-- If the displacements of a family of fixed-point-free elements tend to zero, the
corresponding points escape every compact subset of the quotient. -/
theorem tendsto_quotientMk_cocompact_of_tendsto_ballDist_smul {ι : Type*} {l : Filter ι}
    {x : ι → ball (0 : EuclideanSpace 𝕜 q) 1}
    {γ : ι → ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜}
    (hγ : ∀ᶠ i in l, γ i ∈ Γ ∧ fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) (γ i) = ∅)
    (hd : Tendsto (fun i ↦ ballDist (γ i • x i).val (x i).val) l (𝓝 0)) :
    Tendsto (fun i ↦ Quotient.mk (orbitRel Γ _) (x i)) l (cocompact _) := by
  refine hasBasis_cocompact.tendsto_right_iff.mpr fun K hK ↦ ?_
  obtain ⟨ε, hε, h⟩ := hK.exists_pos_forall_ballDist_smul_lt_imp_smul_eq_self
  filter_upwards [hγ, hd.eventually_lt_const hε] with i hgi hi
  intro hmem
  obtain ⟨y, hy⟩ := h (x i) hmem
  exact eq_empty_iff_forall_notMem.mp hgi.2 y (mem_fixedBy.mpr (hy _ hgi.1 hi))

end Subgroup
