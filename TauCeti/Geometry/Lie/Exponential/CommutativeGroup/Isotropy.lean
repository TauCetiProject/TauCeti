/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer

import TauCeti.Geometry.Lie.Subgroup.PeriodLattice
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Isotropy algebras of actions of compact commutative Lie groups are rational

Let a compact commutative Lie group `G` act smoothly on a manifold `M`, and let `i : N →+ 𝔤` be an
integral lattice with `exp (2π ξ) = 1` for `ξ ∈ i(N)`. The stabilizer `G_x` of a point `x` is a
compact commutative Lie group with Lie algebra the isotropy algebra `𝔤_x`
(`TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer`), so `𝔤_x` is spanned by the period vectors of
`G` it contains (`TauCeti.Lie.span_periodLatticeOfSubgroup_eq_top`). As `i(N)` has finite index in
the period lattice, `𝔤_x` is spanned by the lattice vectors `i n` it contains.

## Main results

* `TauCeti.Lie.isotropy_fundamental_le_span_image`: the isotropy algebras of a smooth action of a
  compact commutative Lie group are spanned by the lattice vectors they contain.
-/

public section

open Real
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {N : Type*} [AddCommGroup N] {i : N →+ E}

/-- **The isotropy algebras of a torus action are rational.** Let a compact commutative Lie group
`G` act smoothly on a manifold `M`, and let `i : N →+ 𝔤` be an integral lattice with
`exp (2π ξ) = 1` for `ξ ∈ i(N)`. Then the isotropy algebra `𝔤_x` of every point `x` is spanned
by the lattice vectors `i n` that it contains. -/
theorem isotropy_fundamental_le_span_image [T2Space G] (hi : Toric.IsIntegralLattice i)
    (hint : ∀ n, mulInvariantExp (I := I) (G := G) ((2 * π) • i n) = 1) (x : M) :
    ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule ≤
      Submodule.span ℝ
        (i '' {n | i n ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x}) := by
  have := FiniteDimensional.of_locallyCompact_manifold G I
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : T1Space M := I'.t1Space M
  have hH : IsClosed (MulAction.stabilizer G x : Set G) :=
    isClosed_stabilizer (continuous_id.smul continuous_const)
  set e := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  -- The Lie algebra of the compact stabilizer `G_x`, read in `𝔤` through `e`, is `𝔤_x`, and it is
  -- spanned by the period vectors of `G` it contains.
  have hspan : Submodule.span ℝ ((periodLattice I G ⊓
      (lieSubalgebraOfSubgroup (I := I) (MulAction.stabilizer G x)).toSubmodule.toAddSubgroup :
        AddSubgroup _) : Set (LeftInvariantDerivation I G)) =
      (lieSubalgebraOfSubgroup (I := I) (MulAction.stabilizer G x)).toSubmodule := by
    rw [← map_subtype_periodLatticeOfSubgroup]
    simp only [AddSubgroup.coe_map, LinearMap.toAddMonoidHom_coe, Submodule.span_image,
      span_periodLatticeOfSubgroup_eq_top hH.isCompact, Submodule.map_top, Submodule.range_subtype]
  rw [lieSubalgebraOfSubgroup_stabilizer (I' := I') BoundarylessManifold.isInteriorPoint x]
    at hspan
  have hmem {Y : LeftInvariantDerivation I G} :
      Y ∈ ((InfinitesimalAction.fundamental I G I' M).isotropy x).comap
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLieHom ↔
        e Y ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x := by
    rw [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom,
      leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
  -- The lattice `i(N)` lies in the period lattice of `G`.
  have hle : i.range ≤ (periodLatticeMap I G).range := by
    rintro _ ⟨n, rfl⟩
    exact (mulInvariantExp_two_pi_smul_eq_one_iff I G _).1 (hint n)
  intro ξ hξ
  have hX : e.symm ξ ∈ Submodule.span ℝ ((periodLattice I G ⊓
      (((InfinitesimalAction.fundamental I G I' M).isotropy x).comap
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLieHom).toSubmodule.toAddSubgroup :
        AddSubgroup _) : Set (LeftInvariantDerivation I G)) := by
    rw [hspan, LieSubalgebra.mem_toSubmodule, hmem, e.apply_symm_apply]
    exact hξ
  -- Pushing the span forward along `e`, it suffices that each `e Y` lies in the span.
  rw [← e.apply_symm_apply ξ]
  refine (Submodule.map_span_le e.toLinearMap _ _).2 (fun Y hY ↦ ?_)
    (Submodule.mem_map_of_mem hX)
  -- `e Y` is a period vector of `G` in `𝔤_x`, and `i(N)` has finite index in the period lattice.
  have h := hi.mem_span_image_of_mem (isIntegralLattice_periodLatticeMap I G) hle
    (n' := ⟨Y, hY.1⟩) (W := ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule)
    (by rw [periodLatticeMap_apply]; exact hmem.1 hY.2)
  rw [periodLatticeMap_apply] at h
  exact h

end TauCeti.Lie
