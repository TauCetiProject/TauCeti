/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.LocallyConvex.Bipolar
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Topology.Algebra.Module.Orthogonal

/-!
# The bipolar theorem

Mathlib proves the bipolar theorem for a compatible dual system
`B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` (`LinearMap.flip_polar_polar` for nonempty sets, and
`LinearMap.flip_polar_polar_eq_closedAbsConvexHull_insert_zero` for arbitrary sets, where
adjoining zero matters for the empty set). This file derives consequences of it.

* For a nonempty absolutely convex set in a real or complex locally convex space, its bipolar
  with respect to `topDualPairing` is its closure (`AbsConvex.bipolar_eq_closure`), and a point
  outside the closure is separated by a continuous linear functional in the polar
  (`AbsConvex.exists_mem_polar_norm_apply_gt_one`). No completeness or Hausdorff hypothesis is
  needed.
* Membership in a closed absolutely convex hull is tested by the polar
  (`StrongDual.mem_closedAbsConvexHull_iff`).
* For submodules, `Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure`
  expresses the bipolar theorem as a double-annihilator identity in polynormable spaces.
* For an arbitrary, not necessarily separating, pairing `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` on a
  polynormable space `E` whose continuous functionals are the `x ↦ B x y`
  (`LinearMap.IsCompatibleDual`), the bipolar `B.flip.polar (B.polar s)` is the closed absolutely
  convex hull of `insert 0 s`
  (`LinearMap.flip_polar_polar_eq_closedAbsConvexHull_insert_zero_of_polynormableSpace`).
* The weak topology `σ(E, F)` (`LinearMap.IsWeak`) is compatible with the pairing (Mathlib's
  instance `LinearMap.IsWeak.isCompatibleDual`) and polynormable, which gives
  `LinearMap.IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero` for an arbitrary, not
  necessarily separating, pairing with no further topological hypotheses.

The pairing and both polars are Mathlib's `topDualPairing`, `StrongDual.polar`, and
`LinearMap.polar`; no separate bipolar carrier is introduced.

## References

* R. E. Megginson, *An Introduction to Banach Space Theory*, §2.6 (the bipolar theorem).
* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, Ch. IV, 1.5 (the bipolar theorem
  for a dual pair).
* Christopher Hoskin, [Mathlib PR #26345](https://github.com/leanprover-community/mathlib4/pull/26345),
  for the formulation for bilinear pairings with their weak topology.
-/

public section

open Set Topology
open scoped ComplexOrder

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

namespace AbsConvex

/-- **The bipolar theorem:** the bipolar of a nonempty absolutely convex set equals
its closure in the original locally convex topology. -/
theorem bipolar_eq_closure {s : Set E} (hs : AbsConvex 𝕜 s) (hne : s.Nonempty) :
    (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 s) = _root_.closure s := by
  have h := (topDualPairing 𝕜 E).flip.flip_polar_polar hne
  rwa [LinearMap.flip_flip, closedAbsConvexHull_eq_closure_absConvexHull,
    hs.absConvexHull_eq] at h

/-- A point outside the closure of a nonempty absolutely convex set is separated by a
continuous linear functional whose absolute value is at most one on the set and
strictly greater than one at the point. -/
theorem exists_mem_polar_norm_apply_gt_one {s : Set E} (hs : AbsConvex 𝕜 s)
    (hne : s.Nonempty) {x : E} (hx : x ∉ _root_.closure s) :
    ∃ f ∈ StrongDual.polar 𝕜 s, 1 < ‖f x‖ := by
  rw [← hs.bipolar_eq_closure hne] at hx
  simpa [LinearMap.polar_mem_iff, topDualPairing_apply] using hx

end AbsConvex

namespace StrongDual

/-- Membership in a closed absolutely convex hull is tested by continuous linear
functionals bounded by one on the original nonempty set. -/
theorem mem_closedAbsConvexHull_iff {s : Set E} (hne : s.Nonempty) {x : E} :
    x ∈ closedAbsConvexHull 𝕜 s ↔ ∀ f ∈ polar 𝕜 s, ‖f x‖ ≤ 1 := by
  rw [← (topDualPairing 𝕜 E).flip.flip_polar_polar hne, LinearMap.flip_flip,
    LinearMap.polar_mem_iff]
  simp only [topDualPairing_apply, StrongDual.polar]

end StrongDual

namespace Submodule

/-- Over real or complex scalars, the preannihilator of the continuous annihilator of `S`
is its closure in a polynormable space. -/
@[simp]
theorem orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure
    {𝕜 V : Type*} [NormedField 𝕜] [IsRCLikeNormedField 𝕜] [AddCommGroup V]
    [TopologicalSpace V] [Module 𝕜 V] [PolynormableSpace 𝕜 V]
    (S : Submodule 𝕜 V) :
    (S.orthogonalBilin (topDualPairing 𝕜 V).flip).orthogonalBilin (topDualPairing 𝕜 V) =
      @Submodule.topologicalClosure 𝕜 V _ _ _ _ _
        (PolynormableSpace.isTopologicalAddGroup 𝕜 V).toContinuousAdd S := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : Module ℝ V := Module.restrictScalars ℝ 𝕜 V
  let : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  let : IsTopologicalAddGroup V := PolynormableSpace.isTopologicalAddGroup 𝕜 V
  let : LocallyConvexSpace ℝ V := (PolynormableSpace.withSeminorms 𝕜 V).toLocallyConvexSpace
  have habs : AbsConvex 𝕜 (S : Set V) :=
    ⟨fun c _ ↦ Set.smul_set_subset_iff.mpr fun x hx ↦ S.smul_mem c hx, S.convex⟩
  have hp : StrongDual.polar 𝕜 (S : Set V) =
      (S.orthogonalBilin (topDualPairing 𝕜 V).flip : Set (StrongDual 𝕜 V)) := by
    ext f
    simp only [StrongDual.polar, LinearMap.polar_subMulAction, Set.mem_ofPred_eq,
      SetLike.mem_coe, mem_orthogonalBilin]
  have hb := habs.bipolar_eq_closure ⟨0, S.zero_mem⟩
  rw [hp, LinearMap.polar_subMulAction, ← S.topologicalClosure_coe] at hb
  ext x
  simpa only [mem_orthogonalBilin, Set.mem_ofPred_eq, SetLike.mem_coe] using
    Set.ext_iff.mp hb x

end Submodule

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace E]

/-- **The bipolar theorem for a compatible dual system.** Let `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` be a
pairing and let `E` carry a polynormable topology whose continuous linear functionals are exactly
the `x ↦ B x y` (`LinearMap.IsCompatibleDual`). For `s : Set E`, the bipolar
`B.flip.polar (B.polar s)` is the closed absolutely convex hull of `insert 0 s`. The pairing need
not be separating. For the weak topology `σ(E, F)` see
`LinearMap.IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero`. -/
theorem flip_polar_polar_eq_closedAbsConvexHull_insert_zero_of_polynormableSpace
    [PolynormableSpace 𝕜 E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [B.IsCompatibleDual] (s : Set E) :
    B.flip.polar (B.polar s) = closedAbsConvexHull 𝕜 (insert 0 s) := by
  -- A polynormable space is a locally convex space over `ℝ`, so Mathlib's bipolar theorem applies.
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  exact B.flip_polar_polar_eq_closedAbsConvexHull_insert_zero s

/-- **The bipolar theorem for a pairing.** Let `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` be a pairing and let `E`
carry the weak topology `σ(E, F)` of `B` (`LinearMap.IsWeak`). For `s : Set E`, the bipolar
`B.flip.polar (B.polar s)` is the closed absolutely convex hull of `insert 0 s`. The pairing need
not be separating. For an arbitrary pairing `B`, apply this to `WeakBilin.pairing B`. -/
theorem IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [B.IsWeak] (s : Set E) :
    B.flip.polar (B.polar s) = closedAbsConvexHull 𝕜 (insert 0 s) :=
  have := (IsWeak.withSeminorms B).toPolynormableSpace
  LinearMap.flip_polar_polar_eq_closedAbsConvexHull_insert_zero_of_polynormableSpace B s

end LinearMap
