/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Stabilizer
public import TauCeti.Topology.Algebra.GroupAction.TorsionOnStabilizers
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# Characters of locally free actions are torsion on the stabilizers

Let a compact Lie group `G` act smoothly on a compact Hausdorff manifold `M` with trivial isotropy
algebras, that is, locally freely. The stabilizers are finite
(`ProperSMul.finite_stabilizer_of_isotropy_eq_bot`), so every continuous character `χ : G → U(1)`
has a nonzero power which is trivial on all of them. This is the hypothesis under which the orbifold
line bundle `M ×_χ ℂ` over `M ⧸ G` has a rational first Chern class.

## Main results

* `TauCeti.IsTorsionOnStabilizers.of_isotropy_eq_bot`: for a locally free action of a compact Lie
  group on a compact manifold, every character is torsion on the stabilizers.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]

/-- **Locally free actions.** If a compact Lie group acts smoothly on a compact Hausdorff manifold
with trivial isotropy algebras, its stabilizers are finite, and every continuous character is
torsion on them. -/
theorem IsTorsionOnStabilizers.of_isotropy_eq_bot [CompactSpace M] [T2Space M]
    (h : ∀ x : M, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) (χ : G →ₜ* Circle) :
    IsTorsionOnStabilizers M χ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := ContMDiffSMul.continuousSMul (I := I) (I' := I') (G := G) (M := M) ∞
  have := properSMul_of_compactSpace G M
  exact .of_finite_stabilizer
    (fun x ↦ (ProperSMul.finite_stabilizer_of_isotropy_eq_bot I (h x)).to_subtype) χ

end TauCeti
