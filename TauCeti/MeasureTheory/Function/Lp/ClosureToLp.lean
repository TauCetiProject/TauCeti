/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Topology.ContinuousMap.Algebra

/-!
# Continuous functions on the compact closure of an open set as `Lᵖ` functions

Let `Ω` be an open set with compact closure and `μ` a measure finite on compact sets. A continuous
function on the closure of `Ω` is bounded, so its restriction to `Ω` belongs to `Lᵖ(Ω)` for every
`p`. This gives a continuous linear map from `C(closure Ω, F)` to `Lᵖ(Ω, F)`, which compares
functions continuous up to the boundary with spaces of classes of functions on `Ω`, such as
Sobolev spaces. The representatives are functions on the ambient space: a continuous function on a
subset is extended by zero.

Compare `ContinuousMap.toLp`, for the continuous functions on a compact space with a finite
measure.

## Main definitions

* `ContinuousMap.zeroExtend`: the extension by zero of a continuous function on a set.
* `ContinuousMap.closureToLp`: the class in `Lᵖ(Ω)` of a continuous function on the closure of `Ω`,
  as a continuous linear map.

## Main results

* `MeasureTheory.isFiniteMeasure_restrict_of_compactSpace_closure`: a set with compact closure has
  finite measure.
* `ContinuousMap.coeFn_closureToLp`: the class of `u` is represented by its extension by zero.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

/-- A set with compact closure has finite measure. -/
instance MeasureTheory.isFiniteMeasure_restrict_of_compactSpace_closure {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (s : Set X) [CompactSpace (closure s)] : IsFiniteMeasure (μ.restrict s) :=
  isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
    (isCompact_iff_compactSpace.2 ‹_›).measure_lt_top.ne (measure_mono subset_closure))

namespace ContinuousMap

variable {X F : Type*} [TopologicalSpace X]

section ZeroExtend

variable {s : Set X} [TopologicalSpace F]

/-- The extension by zero to the whole space of a continuous function on a set. -/
def zeroExtend [Zero F] (u : C(s, F)) : X → F := Function.extend Subtype.val u 0

/-- On the set the extension by zero is the given function. -/
theorem zeroExtend_of_mem [Zero F] (u : C(s, F)) {x : X} (hx : x ∈ s) :
    u.zeroExtend x = u ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply _ _ (⟨x, hx⟩ : s)

/-- On the set the extension by zero is the given function. -/
@[simp]
theorem zeroExtend_coe [Zero F] (u : C(s, F)) (x : s) : u.zeroExtend x = u x :=
  u.zeroExtend_of_mem x.property

/-- Outside the set the extension by zero vanishes. -/
theorem zeroExtend_of_notMem [Zero F] (u : C(s, F)) {x : X} (hx : x ∉ s) : u.zeroExtend x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)

/-- The extension by zero of a sum. -/
@[simp]
theorem zeroExtend_add [AddZeroClass F] [ContinuousAdd F] (u v : C(s, F)) :
    (u + v).zeroExtend = u.zeroExtend + v.zeroExtend := by
  simp [zeroExtend, ← Function.extend_add]

/-- The extension by zero of a scalar multiple. -/
@[simp]
theorem zeroExtend_smul {M : Type*} [Zero F] [SMulZeroClass M F] [ContinuousConstSMul M F] (c : M)
    (u : C(s, F)) : (c • u).zeroExtend = c • u.zeroExtend := by
  simp [zeroExtend, ← Function.extend_smul]

/-- The extension by zero is continuous on the set. -/
theorem continuousOn_zeroExtend [Zero F] (u : C(s, F)) : ContinuousOn u.zeroExtend s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact u.continuous.congr fun x ↦ (u.zeroExtend_coe x).symm

end ZeroExtend

variable {Ω : Opens X} [NormedAddCommGroup F] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace (closure (Ω : Set X))]

/-- The sup norm bounds the extension by zero almost everywhere on `Ω`. -/
theorem ae_norm_zeroExtend_le (μ : Measure X) (u : C(closure (Ω : Set X), F)) :
    ∀ᵐ x ∂μ.restrict (Ω : Set X), ‖u.zeroExtend x‖ ≤ ‖u‖ := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [u.zeroExtend_of_mem (subset_closure hx)]
  exact u.norm_coe_le_norm _

variable [SecondCountableTopologyEither X F] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
  (p : ℝ≥0∞)

/-- A continuous function on the compact closure of `Ω` belongs to every `Lᵖ(Ω)`. -/
theorem memLp_zeroExtend (u : C(closure (Ω : Set X), F)) :
    MemLp u.zeroExtend p (μ.restrict (Ω : Set X)) :=
  .of_bound ((u.continuousOn_zeroExtend.mono subset_closure).aestronglyMeasurable
    Ω.isOpen.measurableSet) ‖u‖ (ae_norm_zeroExtend_le μ u)

variable [NormedSpace ℝ F] [Fact (1 ≤ p)]

/-- The classes in `Lᵖ(Ω)` of the continuous functions on the compact closure of `Ω`, as a
continuous linear map. -/
def closureToLp : C(closure (Ω : Set X), F) →L[ℝ] Lp F p (μ.restrict (Ω : Set X)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_zeroExtend μ p u).toLp _
      map_add' := fun u v ↦ by
        simp only [zeroExtend_add]
        exact MemLp.toLp_add _ _
      map_smul' := fun c u ↦ by
        simp only [zeroExtend_smul, RingHom.id_apply]
        exact MemLp.toLp_const_smul _ _ }
    ((μ.restrict (Ω : Set X)).real univ ^ p.toReal⁻¹) fun u ↦ by
      refine Lp.norm_le_of_ae_bound (norm_nonneg u) ?_
      filter_upwards [(memLp_zeroExtend μ p u).coeFn_toLp, ae_norm_zeroExtend_le μ u] with x h h₁
      exact (congrArg _ h).trans_le h₁

/-- The class of `u` is represented by the extension of `u` by zero. -/
theorem coeFn_closureToLp (u : C(closure (Ω : Set X), F)) :
    closureToLp μ p u =ᵐ[μ.restrict (Ω : Set X)] u.zeroExtend :=
  (memLp_zeroExtend μ p u).coeFn_toLp

/-- Taking `Lᵖ` classes commutes with postcomposition by a continuous linear map. -/
theorem closureToLp_comp_compLeftContinuous {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [SecondCountableTopologyEither X G] (L : F →L[ℝ] G) :
    (closureToLp μ p).comp (L.compLeftContinuous ℝ (closure (Ω : Set X))) =
      (L.compLpL p (μ.restrict (Ω : Set X))).comp (closureToLp μ p) := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [coeFn_closureToLp μ p (L.compLeftContinuous ℝ (closure (Ω : Set X)) u),
    L.coeFn_compLpL (closureToLp μ p u), coeFn_closureToLp μ p u,
    ae_restrict_mem Ω.isOpen.measurableSet] with x h h₁ h₂ hx
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h, h₁, h₂,
    zeroExtend_of_mem _ (subset_closure hx), zeroExtend_of_mem _ (subset_closure hx),
    L.compLeftContinuous_apply_apply]

end ContinuousMap
