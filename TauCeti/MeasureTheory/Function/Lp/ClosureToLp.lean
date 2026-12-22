/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Topology.ContinuousMap.ExtendZero
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Topology.ContinuousMap.Algebra

/-!
# Continuous functions on the compact closure of an open set as `Lᵖ` functions

Let `Ω` be an open set with compact closure and `μ` a measure finite on compact sets. A continuous
function on the closure of `Ω` is bounded, so its restriction to `Ω` belongs to `Lᵖ(Ω)` for every
`p`. This gives a continuous linear map from `C(closure Ω, F)` to `Lᵖ(Ω, F)`, which compares
functions continuous up to the boundary with spaces of classes of functions on `Ω`, such as
Sobolev spaces. The representatives are functions on the ambient space: a continuous function on a
subset is extended by zero (`ContinuousMap.extendZero`).

Compare `ContinuousMap.toLp`, for the continuous functions on a compact space with a finite
measure.

## Main definitions

* `ContinuousMap.closureToLp`: the class in `Lᵖ(Ω)` of a continuous function on the closure of `Ω`,
  as a continuous linear map.
* `ContinuousLinearMap.closureToLpHolderL`: the pointwise pairing of a continuous function on the
  closure of `Ω` with an element of `Lᵖ(Ω)` under a continuous bilinear map, as an element of
  `Lᵖ(Ω)`.

## Main results

* `ContinuousMap.coeFn_closureToLp`: the class of `u` is represented by its extension by zero.
* `ContinuousLinearMap.coeFn_closureToLpHolderL`: the pairing is computed pointwise.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace ContinuousMap

variable {X F : Type*} [TopologicalSpace X]

variable {Ω : Opens X} [NormedAddCommGroup F] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace (closure (Ω : Set X))]

/-- The sup norm bounds the extension by zero almost everywhere on `Ω`. -/
theorem ae_norm_extendZero_le (μ : Measure X) (u : C(closure (Ω : Set X), F)) :
    ∀ᵐ x ∂μ.restrict (Ω : Set X), ‖u.extendZero x‖ ≤ ‖u‖ := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [u.extendZero_of_mem (subset_closure hx)]
  exact u.norm_coe_le_norm _

variable [SecondCountableTopologyEither X F] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
  (p : ℝ≥0∞)

/-- A continuous function on the compact closure of `Ω` belongs to every `Lᵖ(Ω)`. -/
theorem memLp_extendZero (u : C(closure (Ω : Set X), F)) :
    MemLp u.extendZero p (μ.restrict (Ω : Set X)) :=
  .of_bound ((u.continuousOn_extendZero.mono subset_closure).aestronglyMeasurable
    Ω.isOpen.measurableSet) ‖u‖ (ae_norm_extendZero_le μ u)

variable [Fact (1 ≤ p)]

section NormedField

variable (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]

/-- The classes in `Lᵖ(Ω)` of the continuous functions on the compact closure of `Ω`, as a
continuous linear map. -/
def closureToLp : C(closure (Ω : Set X), F) →L[𝕜] Lp F p (μ.restrict (Ω : Set X)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_extendZero μ p u).toLp _
      map_add' := fun u v ↦ by
        simp only [extendZero_add]
        exact MemLp.toLp_add _ _
      map_smul' := fun c u ↦ by
        simp only [extendZero_smul, RingHom.id_apply]
        exact MemLp.toLp_const_smul _ _ }
    ((μ.restrict (Ω : Set X)).real univ ^ p.toReal⁻¹) fun u ↦ by
      refine Lp.norm_le_of_ae_bound (norm_nonneg u) ?_
      filter_upwards [(memLp_extendZero μ p u).coeFn_toLp, ae_norm_extendZero_le μ u] with x h h₁
      exact (congrArg _ h).trans_le h₁

/-- The class of `u` is represented by the extension of `u` by zero. -/
theorem coeFn_closureToLp (u : C(closure (Ω : Set X), F)) :
    closureToLp μ p 𝕜 u =ᵐ[μ.restrict (Ω : Set X)] u.extendZero :=
  (memLp_extendZero μ p u).coeFn_toLp

end NormedField

/-- Taking `Lᵖ` classes commutes with postcomposition by a continuous linear map. -/
theorem closureToLp_comp_compLeftContinuous {𝕜 G : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [SecondCountableTopologyEither X G]
    (L : F →L[𝕜] G) :
    (closureToLp μ p 𝕜).comp (L.compLeftContinuous 𝕜 (closure (Ω : Set X))) =
      (L.compLpL p (μ.restrict (Ω : Set X))).comp (closureToLp μ p 𝕜) := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [coeFn_closureToLp μ p 𝕜 (L.compLeftContinuous 𝕜 (closure (Ω : Set X)) u),
    L.coeFn_compLpL (closureToLp μ p 𝕜 u), coeFn_closureToLp μ p 𝕜 u,
    ae_restrict_mem Ω.isOpen.measurableSet] with x h h₁ h₂ hx
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h, h₁, h₂,
    extendZero_of_mem _ (subset_closure hx), extendZero_of_mem _ (subset_closure hx),
    L.compLeftContinuous_apply_apply]

end ContinuousMap

namespace ContinuousLinearMap

open ContinuousMap (closureToLp coeFn_closureToLp)

variable {X 𝕜 F F' G : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SecondCountableTopologyEither X F] {Ω : Opens X}
  [CompactSpace (closure (Ω : Set X))]

/-- The pointwise pairing `(u, v) ↦ (x ↦ B (u x) (v x))` of the continuous functions on the compact
closure of `Ω` with `Lᵖ(Ω)`, for a continuous bilinear map `B`, as a continuous bilinear map with
values in `Lᵖ(Ω)`. -/
def closureToLpHolderL (B : F →L[𝕜] F' →L[𝕜] G) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : C(closure (Ω : Set X), F) →L[𝕜]
      Lp F' p (μ.restrict (Ω : Set X)) →L[𝕜] Lp G p (μ.restrict (Ω : Set X)) :=
  B.holderL (μ.restrict (Ω : Set X)) ∞ p p ∘L closureToLp μ ∞ 𝕜

/-- The pairing of `u` and `v` is `x ↦ B (u x) (v x)`. -/
theorem coeFn_closureToLpHolderL (B : F →L[𝕜] F' →L[𝕜] G) (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : C(closure (Ω : Set X), F))
    (v : Lp F' p (μ.restrict (Ω : Set X))) :
    B.closureToLpHolderL μ p u v =ᵐ[μ.restrict (Ω : Set X)] fun x ↦ B (u.extendZero x) (v x) := by
  filter_upwards [B.coeFn_holder (r := p) (closureToLp μ ∞ 𝕜 u) v, coeFn_closureToLp μ ∞ 𝕜 u]
    with x hx hu
  exact hx.trans (by rw [hu])

end ContinuousLinearMap
