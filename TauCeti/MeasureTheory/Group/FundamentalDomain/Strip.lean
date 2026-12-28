/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Group.FundamentalDomain

/-!
# Strips as fundamental domains of cyclic groups of translations

Let `φ` be an additive homomorphism from a commutative group `G` to an Archimedean ordered group
such as `ℝ`, and let `v` be an element of `G` with `0 < φ v`. Every strip
`{x | φ x ∈ [q, q + φ v)}` is a fundamental domain for the translations of `G` by the multiples of
`v` (`MeasureTheory.isAddFundamentalDomain_preimage_Ico`). For `G = ℝⁿ`, `φ` a coordinate and `v` a
positive multiple of the corresponding unit vector, it is a coordinate strip
(`EuclideanSpace.isAddFundamentalDomain_setOf_apply_mem_Ico`). For `G = ℝ` and `φ` the identity, it
is the interval of Mathlib's `isAddFundamentalDomain_Ioc`, with the other endpoint included.
-/

public section

open Set

namespace MeasureTheory

/-- If `φ` is a measurable additive homomorphism to an Archimedean ordered group and `0 < φ v`, then
the strip `{x | φ x ∈ [q, q + φ v)}` is a fundamental domain for the translations by the multiples
of `v`. -/
theorem isAddFundamentalDomain_preimage_Ico {G R : Type*} [AddCommGroup G] [MeasurableSpace G]
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] [Archimedean R] [TopologicalSpace R]
    [OrderClosedTopology R] [MeasurableSpace R] [OpensMeasurableSpace R] {φ : G →+ R}
    (hφ : Measurable φ) {v : G} (hv : 0 < φ v) (q : R) (μ : Measure G) :
    IsAddFundamentalDomain (AddSubgroup.zmultiples v) (φ ⁻¹' Ico q (q + φ v)) μ :=
  .of_existsUnique_sub (fun n : ℤ ↦ n • v) (fun _ ↦ AddSubgroup.mem_zmultiples_iff)
    (hφ measurableSet_Ico).nullMeasurableSet fun x ↦ by
      simpa only [mem_preimage, map_sub, map_zsmul] using existsUnique_sub_zsmul_mem_Ico hv (φ x) q

/-- For `0 < T`, the strip `{x | x i ∈ [q, q + T)}` in Euclidean space is a fundamental domain for
the translations by the multiples of `T` in the direction of the `i`-th unit vector. -/
theorem _root_.EuclideanSpace.isAddFundamentalDomain_setOf_apply_mem_Ico {ι : Type*}
    [DecidableEq ι] {T : ℝ} (hT : 0 < T) (i : ι) (q : ℝ) (μ : Measure (EuclideanSpace ℝ ι)) :
    IsAddFundamentalDomain (AddSubgroup.zmultiples (EuclideanSpace.single i T))
      {x : EuclideanSpace ℝ ι | x i ∈ Ico q (q + T)} μ := by
  have h : (EuclideanSpace.projₗ (𝕜 := ℝ) i).toAddMonoidHom (EuclideanSpace.single i T) = T := by
    simp
  have hm : Measurable (EuclideanSpace.projₗ (𝕜 := ℝ) i).toAddMonoidHom :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (ι → ℝ))
  have := isAddFundamentalDomain_preimage_Ico hm (hT.trans_eq h.symm) q μ
  rwa [h] at this

end MeasureTheory
