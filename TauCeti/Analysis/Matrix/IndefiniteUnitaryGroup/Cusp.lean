/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import TauCeti.Analysis.InnerProductSpace.Euclidean.BallDist
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Basic
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Powers
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.TranslationLength
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ProperAction
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.MetricSpace.ProperlyDiscontinuous

/-!
# Cusp points of a subgroup of the projective unitary group

A cusp point is a point of the boundary sphere fixed by a parabolic element. Cusp points
are invariant under the subgroup and unchanged on passing to a commensurable subgroup.
The finite-index proof adapts the positive-power argument from
`TauCeti/Analysis/Complex/Fuchsian/Cusp/FiniteIndex.lean` at
`38ecd6e11b535a4ee1ec5b05e4ee2c1908dacd99`, itself based on `IsCusp.of_isFiniteRelIndex` in
`Mathlib/NumberTheory/ModularForms/Cusps.lean` at `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.

For a discrete subgroup, points moved by arbitrarily little by fixed-point-free elements
must leave every compact part of the quotient. In particular a radius towards a cusp
escapes in the quotient, so a cocompact discrete subgroup has no cusp points. The argument
allows torsion, since small displacement over a compact set only forces a fixed point.

## Main results

* `Subgroup.isBallCuspPoint_iff_of_isFiniteRelIndex`
* `Subgroup.IsBallCuspPoint.tendsto_quotientMk_cocompact`
* `Subgroup.not_isBallCuspPoint_of_compactSpace_quotient`

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.
-/

public section

open Filter Matrix Metric MulAction Real Set Topology
open Matrix.GeneralLinearGroup TauCeti TauCeti.Matrix
open TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

namespace Subgroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {Γ Δ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)}
  {b : sphere (0 : EuclideanSpace 𝕜 q) 1}

/-- A **cusp point** of a subgroup of `PU(1, q)` is a boundary fixed point of a parabolic
element of the subgroup. -/
def IsBallCuspPoint (Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜))
    (b : sphere (0 : EuclideanSpace 𝕜 q) 1) : Prop :=
  ∃ γ ∈ Γ, IsParabolic γ ∧ γ • b = b

theorem isBallCuspPoint_iff :
    Γ.IsBallCuspPoint b ↔ ∃ γ ∈ Γ, IsParabolic γ ∧ γ • b = b :=
  Iff.rfl

/-- The cusp criterion in terms of a lift to the indefinite unitary group.
`isParabolic_mk_iff` expresses the type of the lift entirely in terms of `ballMap`. -/
theorem isBallCuspPoint_iff_exists_ballMap :
    Γ.IsBallCuspPoint b ↔ ∃ g : indefiniteUnitaryGroup (Fin 1) q 𝕜,
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈ Γ ∧
      IsParabolic (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∧
      ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b := by
  rw [isBallCuspPoint_iff]
  constructor
  · rintro ⟨γ, hγ, hp, hb⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    exact ⟨g, hγ, hp, mem_fixedBy_sphere_mk.mp (mem_fixedBy.mpr hb)⟩
  · rintro ⟨g, hg, hp, hb⟩
    exact ⟨_, hg, hp, mem_fixedBy.mp (mem_fixedBy_sphere_mk.mpr hb)⟩

/-- Cusp points persist under enlargement of the group. -/
theorem IsBallCuspPoint.mono (hb : Γ.IsBallCuspPoint b) (h : Γ ≤ Δ) : Δ.IsBallCuspPoint b := by
  obtain ⟨γ, hγ, hp, hfix⟩ := hb
  exact ⟨γ, h hγ, hp, hfix⟩

/-- The cusp set is invariant under the subgroup. -/
theorem IsBallCuspPoint.smul (hb : Γ.IsBallCuspPoint b) (g : Γ) : Γ.IsBallCuspPoint (g • b) := by
  obtain ⟨γ, hγ, hp, hfix⟩ := hb
  refine ⟨g.val * γ * g.val⁻¹, Γ.mul_mem (Γ.mul_mem g.property hγ) (Γ.inv_mem g.property),
    isParabolic_conj_iff.mpr hp, ?_⟩
  rw [Subgroup.smul_def, mul_smul, inv_smul_smul, mul_smul, hfix]

@[simp]
theorem isBallCuspPoint_smul_iff (g : Γ) :
    Γ.IsBallCuspPoint (g • b) ↔ Γ.IsBallCuspPoint b :=
  ⟨fun hb ↦ by simpa using hb.smul g⁻¹, fun hb ↦ hb.smul g⟩

/-- Finite relative index suffices to transfer a cusp, even without inclusion. -/
theorem IsBallCuspPoint.of_isFiniteRelIndex [Δ.IsFiniteRelIndex Γ] (hb : Γ.IsBallCuspPoint b) :
    Δ.IsBallCuspPoint b := by
  obtain ⟨γ, hγ, hp, hfix⟩ := hb
  obtain ⟨n, hn, -, hpow⟩ := exists_pow_mem_of_relIndex_ne_zero Δ.relIndex_ne_zero hγ
  refine ⟨γ ^ n, hpow.1, (isParabolic_pow_iff hn.ne').mpr hp, mem_fixedBy.mp ?_⟩
  rw [fixedBy_sphere_pow_eq hp.fixedBy_ball_eq_empty hn.ne']
  exact mem_fixedBy.mpr hfix

/-- A finite-index subgroup and its ambient group have the same cusp points. -/
theorem isBallCuspPoint_iff_of_isFiniteRelIndex [Δ.IsFiniteRelIndex Γ] (h : Δ ≤ Γ) :
    Δ.IsBallCuspPoint b ↔ Γ.IsBallCuspPoint b :=
  ⟨fun hb ↦ hb.mono h, IsBallCuspPoint.of_isFiniteRelIndex⟩

/-- Commensurable subgroups have the same cusp points. -/
theorem Commensurable.isBallCuspPoint_iff (h : Γ.Commensurable Δ) :
    Γ.IsBallCuspPoint b ↔ Δ.IsBallCuspPoint b := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨IsBallCuspPoint.of_isFiniteRelIndex, IsBallCuspPoint.of_isFiniteRelIndex⟩

variable [DiscreteTopology Γ]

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
  have : ProperlyDiscontinuousSMul Γ (HyperbolicBall 𝕜 q) :=
    HyperbolicBall.homeomorphBall.continuous.properlyDiscontinuousSMul fun γ x ↦ by
      simp [Subgroup.smul_def]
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

/-- The projection of the radius towards a cusp point leaves every compact subset of
the orbit space. The parameter is chosen so that the distance from the origin is `√2 |t|`. -/
theorem IsBallCuspPoint.tendsto_quotientMk_cocompact (hb : Γ.IsBallCuspPoint b) :
    Tendsto (fun t : ℝ ↦ Quotient.mk (orbitRel Γ (ball (0 : EuclideanSpace 𝕜 q) 1))
      ⟨(tanh t : 𝕜) • b.val, mem_ball_zero_iff.mpr (by
        rw [norm_smul, RCLike.norm_ofReal, mem_sphere_zero_iff_norm.mp b.property, mul_one]
        exact abs_tanh_lt_one t)⟩) atTop (cocompact _) := by
  obtain ⟨g, hg, hp, hgb⟩ := isBallCuspPoint_iff_exists_ballMap.mp hb
  refine Γ.tendsto_quotientMk_cocompact_of_tendsto_ballDist_smul
    (γ := fun _ ↦ g) (Eventually.of_forall fun _ ↦ ⟨hg, hp.fixedBy_ball_eq_empty⟩) ?_
  have hnorm := mem_sphere_zero_iff_norm.mp b.property
  have hlim := tendsto_ballDist_ballMap_smul g.property hnorm hgb
  rw [← translationLength_mk_of_ballMap_eq_self hnorm.le hgb, hp.translationLength_eq_zero] at hlim
  have ht : Tendsto tanh atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_tanh_atTop, Eventually.of_forall tanh_lt_one⟩
  refine (hlim.comp ht).congr fun t ↦ ?_
  rw [Function.comp_apply, ballDist_comm, coe_mk_smul_ball]

variable (Γ) [CompactSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ⧸ Γ)]

/-- A cocompact discrete subgroup has no cusp points, even if it has torsion. -/
theorem not_isBallCuspPoint_of_compactSpace_quotient
    (b : sphere (0 : EuclideanSpace 𝕜 q) 1) : ¬ Γ.IsBallCuspPoint b := by
  intro hb
  have := (compactSpace_quotient_iff_compactSpace_orbitRelQuotient_ball Γ).mp inferInstance
  exact hb.tendsto_quotientMk_cocompact.neBot.ne cocompact_eq_bot

/-- A cocompact discrete subgroup of the projective unitary group contains no
parabolic elements. -/
theorem not_isParabolic_of_mem_of_compactSpace_quotient
    {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} (hγ : γ ∈ Γ) : ¬ IsParabolic γ := by
  intro hp
  obtain ⟨b, hb⟩ := nonempty_fixedBy_sphere hp.fixedBy_ball_eq_empty
  exact Γ.not_isBallCuspPoint_of_compactSpace_quotient b ⟨γ, hγ, hp, mem_fixedBy.mp hb⟩

end Subgroup
