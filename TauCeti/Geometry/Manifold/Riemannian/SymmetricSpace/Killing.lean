/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.SymmetricPair
public import Mathlib.Algebra.Lie.Killing

/-!
# The Killing metric on `G ⧸ K`

Let `θ` be a Cartan involution of a real Lie group `G` (`TauCeti.Lie.CartanInvolution`) whose Lie
algebra is semisimple, `K = G^θ` its fixed subgroup and `𝔭 = ker (dθ + 1)`. The Killing form `B` is
positive definite on `𝔭` and invariant under `Ad`, so it determines a `G`-invariant Riemannian
metric on `G ⧸ K` (`TauCeti.Lie.CartanInvolution.killingMetric`). It is complete, and `G ⧸ K` is a
Riemannian symmetric space with symmetry `[g] ↦ [θ g]` at the base point.

`TauCeti.Lie.IsSymmetricPair.invariantMetric` gives the metrics of the other `Ad(K)`-invariant inner
products on `𝔭`, without the hypothesis that the Lie algebra is semisimple.

## Main definitions

* `TauCeti.Lie.CartanInvolution.killingMetric`: the `G`-invariant metric on `G ⧸ K` which is `B|𝔭`
  at the base point.

## Main results

* `TauCeti.Lie.CartanInvolution.killingMetric_inner_tangentEquiv`,
  `TauCeti.Lie.CartanInvolution.killingMetric_inner_mfderiv_smul` and
  `TauCeti.Lie.CartanInvolution.eq_killingMetric`: the metric is `B` on `𝔭 = T_o(G ⧸ K)`, `G` acts
  by isometries, and these properties characterise it.
* `TauCeti.Lie.CartanInvolution.completeSpace_killingMetric`: the metric is complete.
* `TauCeti.Lie.CartanInvolution.isRiemannianSymmetricSpace_killingMetric`: `G ⧸ K` is a Riemannian
  symmetric space.

## References

* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §6.
* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI.
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie.CartanInvolution

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [LieAlgebra.IsSemisimple ℝ (LeftInvariantDerivation I G)]
  (D : CartanInvolution I G)

variable [I.Boundaryless]

/-- **The Killing metric on `G ⧸ K`**: the `G`-invariant Riemannian metric which is the Killing form
on `𝔭 = T_o(G ⧸ K)`, for a Cartan involution of a Lie group with semisimple Lie algebra. -/
def killingMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦
        TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) x) :=
  D.isSymmetricPair.invariantMetric (killingForm ℝ (LeftInvariantDerivation I G))
    (fun X _ Y _ ↦ LieModule.traceForm_comm ℝ _ _ X Y)
    (fun _ hX hX0 ↦ D.isCartanInvolution_differential.killingForm_apply_self_pos_of_mem_cartanP
      hX hX0)
    (fun k _ X _ Y _ ↦ LieAlgebra.killingForm_of_equiv_apply (Ad (I := I) k) X Y)

/-- At the base point the Killing metric is the Killing form on `𝔭`. -/
@[simp]
theorem killingMetric_inner_tangentEquiv (X Y : D.differential.cartanP) :
    D.killingMetric.inner ((1 : G) : G ⧸ D.fixedSubgroup) (D.isSymmetricPair.tangentEquiv X)
      (D.isSymmetricPair.tangentEquiv Y) =
      killingForm ℝ (LeftInvariantDerivation I G) X Y :=
  D.isSymmetricPair.invariantMetric_inner_tangentEquiv X Y

/-- `G` acts on `G ⧸ K` by isometries of the Killing metric. -/
theorem killingMetric_inner_mfderiv_smul (g : G) (x : G ⧸ D.fixedSubgroup)
    (v w : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) x) :
    D.killingMetric.inner (g • x)
        (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup)
          𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup)
          (fun y : G ⧸ D.fixedSubgroup ↦ g • y) x v)
        (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup)
          𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup)
          (fun y : G ⧸ D.fixedSubgroup ↦ g • y) x w) =
      D.killingMetric.inner x v w :=
  D.isSymmetricPair.invariantMetric_inner_mfderiv_smul g x v w

/-- **Uniqueness of the Killing metric**: it is the only Riemannian metric on `G ⧸ K` for which `G`
acts by isometries and which is the Killing form on `𝔭` at the base point. -/
theorem eq_killingMetric
    (m : ContMDiffRiemannianMetric 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦
        TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) x))
    (hm : ∀ (g : G) (x : G ⧸ D.fixedSubgroup)
      (v w : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) x),
      m.inner (g • x)
        (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup)
          𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup)
          (fun y : G ⧸ D.fixedSubgroup ↦ g • y) x v)
        (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup)
          𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup)
          (fun y : G ⧸ D.fixedSubgroup ↦ g • y) x w) = m.inner x v w)
    (hmB : ∀ X Y : D.differential.cartanP,
      m.inner ((1 : G) : G ⧸ D.fixedSubgroup) (D.isSymmetricPair.tangentEquiv X)
        (D.isSymmetricPair.tangentEquiv Y) =
        killingForm ℝ (LeftInvariantDerivation I G) X Y) :
    m = D.killingMetric :=
  D.isSymmetricPair.eq_invariantMetric _ _ _ m hm hmB

/-- **`G ⧸ K` with its Killing metric is a Riemannian symmetric space**, for a Cartan involution `θ`
of a Lie group with semisimple Lie algebra, with fixed subgroup `K`. The symmetry at the base point
is `[g] ↦ [θ g]` (`TauCeti.Lie.CartanInvolution.geodesicSymmetry_killingMetric_mk_one`). -/
theorem isRiemannianSymmetricSpace_killingMetric :
    letI : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦
        TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) x) :=
      ⟨D.killingMetric.toRiemannianMetric⟩
    IsRiemannianSymmetricSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (G ⧸ D.fixedSubgroup) :=
  D.isSymmetricPair.isRiemannianSymmetricSpace_invariantMetric

/-- **The geodesic symmetry of the Killing metric at the base point is `[g] ↦ [θ g]`.** -/
theorem geodesicSymmetry_killingMetric_mk_one (g : G) :
    letI : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦
        TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) x) :=
      ⟨D.killingMetric.toRiemannianMetric⟩
    haveI := D.isRiemannianSymmetricSpace_killingMetric
    geodesicSymmetry 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup)
      ((1 : G) : G ⧸ D.fixedSubgroup) (g : G ⧸ D.fixedSubgroup) = (D.θ g : G) := by
  let _ : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦
      TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) x) :=
    ⟨D.killingMetric.toRiemannianMetric⟩
  have := D.isRiemannianSymmetricSpace_killingMetric
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup) (fun x : G ⧸ D.fixedSubgroup ↦
        TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) x) :=
    Bundle.instIsContMDiffRiemannianBundle D.killingMetric
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : IsClosed (D.fixedSubgroup : Set G) := D.isClosed_fixedSubgroup
  have hs := (D.isSymmetricPair.isSymmetryAt_symmetryIsometry
    D.killingMetric_inner_mfderiv_smul).eq_geodesicSymmetry
  exact (DFunLike.congr_fun hs.symm _).trans
    ((congrFun (D.isSymmetricPair.coe_symmetryIsometry D.killingMetric_inner_mfderiv_smul) _).trans
      (D.isSymmetricPair.symmetry_mk g))

/-- **The Killing metric on `G ⧸ K` is complete** for its Riemannian distance. -/
theorem completeSpace_killingMetric :
    letI : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦
        TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) x) :=
      ⟨D.killingMetric.toRiemannianMetric⟩
    haveI : IsContinuousRiemannianBundle (Subgroup.QuotientModelSpace I D.fixedSubgroup)
        (fun x : G ⧸ D.fixedSubgroup ↦
          TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup) x) :=
      Bundle.instIsContinuousRiemannianBundle D.killingMetric.toContinuousRiemannianMetric
    letI : EMetricSpace (G ⧸ D.fixedSubgroup) :=
      haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
      haveI : IsClosed (D.fixedSubgroup : Set G) := D.isClosed_fixedSubgroup
      EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Subgroup.QuotientModelSpace I D.fixedSubgroup)
        (G ⧸ D.fixedSubgroup)
    CompleteSpace (G ⧸ D.fixedSubgroup) :=
  D.isSymmetricPair.completeSpace_invariantMetric

end TauCeti.Lie.CartanInvolution
