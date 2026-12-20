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

The bipolar of a nonempty absolutely convex set in a real or complex locally convex
space is its closure. Equivalently, continuous linear functionals bounded by one on
the set characterize its closure. No completeness or Hausdorff hypothesis is needed.

For submodules, `Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure`
expresses the bipolar theorem as a double-annihilator identity in polynormable spaces.

For an arbitrary set, the bipolar is the closed absolutely convex hull after adjoining
zero. Adjoining zero matters for the empty set, since Mathlib's absolutely convex hull
of the empty set is empty, whereas a bipolar always contains zero.

The same holds for an arbitrary pairing `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`, with no separation
assumption (`LinearMap.flip_polar_polar_eq_closedAbsConvexHull_insert_zero_of_polynormableSpace`,
from Mathlib's `LinearMap.flip_polar_polar_eq_closedAbsConvexHull_insert_zero`): when `E`
carries a polynormable topology whose continuous functionals are the `x ↦ B x y`
(`LinearMap.IsCompatibleDual`), the bipolar
`B.flip.polar (B.polar s)` is the closed absolutely convex hull of `insert 0 s`. This is the
case of a locally convex space and its dual. The weak topology `σ(E, F)` (`LinearMap.IsWeak`) is
such a topology (Mathlib's instance `LinearMap.IsWeak.isCompatibleDual`), which gives
`LinearMap.IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero`.

The pairing and both polars are Mathlib's `topDualPairing`, `StrongDual.polar`, and
`LinearMap.polar`; no separate bipolar carrier is introduced. The separation argument
uses `RCLike.geometric_hahn_banach_closed_point` and rotates each value of a functional
by `RCLike.exists_norm_eq_mul_self` to pass from real-part bounds to absolute bounds.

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

/-- A point outside the closure of a nonempty absolutely convex set is separated by a
continuous linear functional whose absolute value is at most one on the set and
strictly greater than one at the point. -/
theorem exists_mem_polar_norm_apply_gt_one {s : Set E} (hs : AbsConvex 𝕜 s)
    (hne : s.Nonempty) {x : E} (hx : x ∉ _root_.closure s) :
    ∃ f ∈ StrongDual.polar 𝕜 s, 1 < ‖f x‖ := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  obtain ⟨f, u, hfu, hux⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    (hs.2.lift ℝ).closure isClosed_closure hx
  have hu : 0 < u := by
    simpa using hfu 0 (subset_closure (hs.1.zero_mem hne))
  have hnorm (y : E) (hy : y ∈ s) : ‖f y‖ ≤ u := by
    obtain ⟨c, hc, heq⟩ := RCLike.exists_norm_eq_mul_self (f y)
    have h := hfu (c • y) (subset_closure (hs.1.smul_mem hc.le hy))
    simpa only [map_smul, smul_eq_mul, ← heq, RCLike.ofReal_re] using h.le
  refine ⟨(u⁻¹ : ℝ) • f, ?_, ?_⟩
  · rw [StrongDual.mem_polar_iff]
    intro y hy
    simpa only [smul_apply, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hu, ← div_eq_inv_mul, div_self hu.ne'] using
      (div_le_div_of_nonneg_right (hnorm y hy) hu.le)
  · have hlt : u < ‖f x‖ := hux.trans_le (RCLike.re_le_norm _)
    simpa only [smul_apply, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hu, ← div_eq_inv_mul] using (one_lt_div hu).mpr hlt

/-- **The bipolar theorem:** the bipolar of a nonempty absolutely convex set equals
its closure in the original locally convex topology. -/
theorem bipolar_eq_closure {s : Set E} (hs : AbsConvex 𝕜 s) (hne : s.Nonempty) :
    (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 s) = _root_.closure s := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · by_contra h
    obtain ⟨f, hf, hfx⟩ := hs.exists_mem_polar_norm_apply_gt_one hne h
    exact hfx.not_ge (hx f hf)
  · intro x hx f hf
    exact closure_minimal hf (isClosed_le f.continuous.norm continuous_const) hx

end AbsConvex

namespace StrongDual

variable (𝕜) in
/-- **The bipolar theorem for an arbitrary set.** Its bipolar is the closed absolutely
convex hull of the set together with zero, including when the set is empty. -/
theorem bipolar_eq_closedAbsConvexHull (s : Set E) :
    (topDualPairing 𝕜 E).polar (polar 𝕜 s) = closedAbsConvexHull 𝕜 (insert 0 s) := by
  have hpolar : polar 𝕜 (insert 0 s) = polar 𝕜 s := by
    ext f
    simp [mem_polar_iff]
  have hne : (closedAbsConvexHull 𝕜 (insert 0 s)).Nonempty :=
    ⟨0, subset_closedAbsConvexHull (mem_insert _ _)⟩
  have h := absConvex_convexClosedHull.bipolar_eq_closure (𝕜 := 𝕜) hne
  simpa only [polar_closedAbsConvexHull, hpolar, isClosed_closedAbsConvexHull.closure_eq]
    using h

/-- Membership in a closed absolutely convex hull is tested by continuous linear
functionals bounded by one on the original nonempty set. -/
theorem mem_closedAbsConvexHull_iff {s : Set E} (hne : s.Nonempty) {x : E} :
    x ∈ closedAbsConvexHull 𝕜 s ↔ ∀ f ∈ polar 𝕜 s, ‖f x‖ ≤ 1 := by
  have hzero : (0 : E) ∈ closedAbsConvexHull 𝕜 s :=
    absConvex_convexClosedHull.1.zero_mem (hne.mono subset_closedAbsConvexHull)
  have heq : closedAbsConvexHull 𝕜 (insert 0 s) = closedAbsConvexHull 𝕜 s :=
    (closedAbsConvexHull_min (insert_subset hzero subset_closedAbsConvexHull)
      absConvex_convexClosedHull isClosed_closedAbsConvexHull).antisymm
      ((closedAbsConvexHull 𝕜).monotone (subset_insert _ _))
  rw [← heq, ← bipolar_eq_closedAbsConvexHull 𝕜 s]
  rfl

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
