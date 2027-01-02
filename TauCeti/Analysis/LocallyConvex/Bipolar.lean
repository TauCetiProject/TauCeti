/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.Polar.Basic
public import Mathlib.Analysis.LocallyConvex.Bipolar
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Topology.Algebra.Module.IsWeak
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
  (`StrongDual.mem_closedAbsConvexHull_iff`). Equivalently, a point lies in the closed absolutely
  convex hull of `insert 0 s` exactly when no continuous linear functional is larger in norm at
  the point than its supremum on `s` (`StrongDual.mem_closedAbsConvexHull_insert_zero_iff`).
* For submodules, `Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure`
  expresses the bipolar theorem as a double-annihilator identity in polynormable spaces. So a
  subspace is dense exactly when no nonzero continuous linear functional vanishes on it
  (`Submodule.dense_iff_orthogonalBilin_topDualPairing_flip_eq_bot`).
* For an arbitrary, not necessarily separating, pairing `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` such that `E`
  carries a polynormable topology whose continuous functionals are the `x ↦ B x y`
  (`LinearMap.IsCompatibleDual`), the bipolar `B.flip.polar (B.polar s)` is the closed absolutely
  convex hull of `insert 0 s`
  (`LinearMap.flip_polar_polar_eq_closedAbsConvexHull_insert_zero_of_polynormableSpace`).
* The weak topology `σ(E, F)` (`LinearMap.IsWeak`) is compatible with the pairing (Mathlib's
  instance `LinearMap.IsWeak.isCompatibleDual`) and polynormable, which gives
  `LinearMap.IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero` with no further
  topological hypotheses.
* If `F` carries a topology for which every `B x` is continuous, a linear functional on `E` that is
  bounded by one on the polar of a nonempty compact absolutely convex set `K ⊆ F` is `x ↦ B x y` for
  some `y ∈ K` (`LinearMap.exists_mem_flip_eq_of_isCompact`).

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

/-- Membership in the closed absolutely convex hull of `insert 0 s` is the scalar test: every
continuous linear functional is at most as large at the point as its supremum on `s`. Adjoining
zero makes this hold also for the empty set, where both sides say that the point lies in the
closure of `{0}`, which is `{0}` in a Hausdorff space. -/
theorem mem_closedAbsConvexHull_insert_zero_iff {s : Set E} {x : E} :
    x ∈ closedAbsConvexHull 𝕜 (insert 0 s) ↔ ∀ f : StrongDual 𝕜 E, ‖f x‖ₑ ≤ ⨆ y ∈ s, ‖f y‖ₑ := by
  rw [mem_closedAbsConvexHull_iff (insert_nonempty 0 s)]
  refine ⟨fun h f ↦ le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_, fun h f hf ↦ ?_⟩
  · -- Rescale `f` into the polar by any finite `c` above its supremum on `s`.
    rcases eq_or_ne c ⊤ with rfl | hct
    · exact le_top
    have hr : 0 < c.toReal := ENNReal.toReal_pos (zero_le.trans_lt hc).ne' hct
    have hc0 : ((c.toReal : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hr.ne'
    have hnorm : ‖((c.toReal : ℝ) : 𝕜)‖ = c.toReal := by
      rw [RCLike.norm_ofReal, abs_of_pos hr]
    have hpolar : ((c.toReal : ℝ) : 𝕜)⁻¹ • f ∈ polar 𝕜 (insert 0 s) := by
      rw [polar, LinearMap.polar_insert_zero, LinearMap.inv_smul_mem_polar_iff _ hc0, hnorm]
      intro y hy
      have hy : ‖f y‖ₑ ≤ c := (le_iSup₂ (f := fun y _ ↦ ‖f y‖ₑ) y hy).trans hc.le
      rwa [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hct] at hy
    have hx : ((c.toReal : ℝ) : 𝕜)⁻¹ • f ∈ (topDualPairing 𝕜 E).flip.polar {x} := by
      simpa [LinearMap.polar_mem_iff] using h _ hpolar
    rw [LinearMap.inv_smul_mem_polar_iff _ hc0, hnorm] at hx
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hct]
    simpa using hx
  · -- A functional in the polar has supremum at most one on `s`.
    rw [mem_polar_iff] at hf
    have hs : ⨆ y ∈ s, ‖f y‖ₑ ≤ 1 := iSup₂_le fun y hy ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (hf y (mem_insert_of_mem 0 hy))
    have hx := (h f).trans hs
    rwa [← ofReal_norm, ENNReal.ofReal_le_one] at hx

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

/-- Over real or complex scalars, a subspace of a polynormable space is dense exactly when its
continuous annihilator is zero. -/
theorem dense_iff_orthogonalBilin_topDualPairing_flip_eq_bot
    {𝕜 V : Type*} [NormedField 𝕜] [IsRCLikeNormedField 𝕜] [AddCommGroup V]
    [TopologicalSpace V] [Module 𝕜 V] [PolynormableSpace 𝕜 V] (S : Submodule 𝕜 V) :
    Dense (S : Set V) ↔ S.orthogonalBilin (topDualPairing 𝕜 V).flip = ⊥ := by
  have : IsTopologicalAddGroup V := PolynormableSpace.isTopologicalAddGroup 𝕜 V
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← orthogonalBilin_topologicalClosure_topDualPairing_flip S, h]
    refine eq_bot_iff.2 fun f hf ↦ ContinuousLinearMap.ext fun x ↦ ?_
    simpa only [LinearMap.flip_apply, topDualPairing_apply, zero_apply] using
      mem_orthogonalBilin.1 hf x mem_top
  · rw [← orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure S, h,
      Submodule.orthogonalBilin_bot]

end Submodule

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- **The bipolar theorem for a compatible dual system.** Let `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` be a
pairing and let `E` carry a polynormable topology whose continuous linear functionals are exactly
the `x ↦ B x y` (`LinearMap.IsCompatibleDual`). For `s : Set E`, the bipolar
`B.flip.polar (B.polar s)` is the closed absolutely convex hull of `insert 0 s`. The pairing need
not be separating. For the weak topology `σ(E, F)` see
`LinearMap.IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero`. -/
theorem flip_polar_polar_eq_closedAbsConvexHull_insert_zero_of_polynormableSpace
    [TopologicalSpace E] [PolynormableSpace 𝕜 E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [B.IsCompatibleDual]
    (s : Set E) :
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
    [TopologicalSpace E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [B.IsWeak] (s : Set E) :
    B.flip.polar (B.polar s) = closedAbsConvexHull 𝕜 (insert 0 s) :=
  have := (IsWeak.withSeminorms B).toPolynormableSpace
  LinearMap.flip_polar_polar_eq_closedAbsConvexHull_insert_zero_of_polynormableSpace B s

/-- Let `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` be a pairing and let `F` carry a topology for which every `B x` is
continuous. A linear functional on `E`, not assumed continuous for any topology, that is bounded by
one on the polar of a nonempty compact absolutely convex set `K ⊆ F` is `x ↦ B x y` for some
`y ∈ K`. -/
theorem exists_mem_flip_eq_of_isCompact [TopologicalSpace F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (hB : ∀ x, Continuous (B x)) {K : Set F} (hK : IsCompact K) (hKa : AbsConvex 𝕜 K)
    (hKn : K.Nonempty) {f : E →ₗ[𝕜] 𝕜} (hf : ∀ x ∈ B.flip.polar K, ‖f x‖ ≤ 1) :
    ∃ y ∈ K, B.flip y = f := by
  -- Work in the algebraic dual of `E` with the topology of pointwise convergence.
  let P : (E →ₗ[𝕜] 𝕜) →ₗ[𝕜] E →ₗ[𝕜] 𝕜 := LinearMap.id
  let _ : TopologicalSpace (E →ₗ[𝕜] 𝕜) := weakTopology P
  have : P.IsWeak := isWeak_weakTopology P
  have : T2Space (E →ₗ[𝕜] 𝕜) := (IsWeak.isEmbedding (B := P) Function.injective_id).t2Space
  -- The image of `K` is compact, hence closed, and absolutely convex.
  have hcont : Continuous B.flip := IsWeak.continuous_of_continuous_eval P hB
  have hKa' : AbsConvex 𝕜 (B.flip '' K) := ⟨hKa.1.image B.flip, hKa.2.linear_image B.flip⟩
  have hK' : closedAbsConvexHull 𝕜 (insert 0 (B.flip '' K)) ⊆ B.flip '' K :=
    closedAbsConvexHull_min (insert_subset (hKa'.1.zero_mem (hKn.image _)) subset_rfl) hKa'
      (hK.image hcont).isClosed
  -- By the bipolar theorem for `P`, the image contains `f`.
  have hmem : f ∈ P.flip.polar (P.polar (B.flip '' K)) := by
    simp only [polar_mem_iff, forall_mem_image, flip_apply, P, id_apply] at hf ⊢
    exact hf
  rw [IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero] at hmem
  exact (mem_image _ _ _).1 (hK' hmem)

end LinearMap
