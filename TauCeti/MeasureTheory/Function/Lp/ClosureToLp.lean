/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Topology.ContinuousMap.ExtendZero
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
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

For the exponent `∞` neither the open set nor the finiteness of the measure is needed: the extension
by zero of a continuous function on a compact null-measurable set is essentially bounded, by the
sup norm, for every measure. So a continuous function on such a set, for example an operator-valued
coefficient, acts on `Lᵖ` of the whole space by pointwise multiplication.

Compare `ContinuousMap.toLp`, for the continuous functions on a compact space with a finite
measure.

## Main definitions

* `ContinuousMap.closureToLp`: the class in `Lᵖ(Ω)` of a continuous function on the closure of `Ω`,
  as a continuous linear map.
* `ContinuousMap.extendZeroToLpTopL`: the class in `L^∞` of the extension by zero of a continuous
  function on a compact null-measurable set, as a continuous linear map.
* `ContinuousLinearMap.extendZeroHolderL`: the pointwise pairing of a continuous function on a
  compact null-measurable set, extended by zero, with an element of `Lᵖ` under a continuous
  bilinear map, as an element of `Lᵖ`, for an arbitrary measure. For the closure of `Ω` and the
  restriction of the measure to `Ω`, it pairs the continuous functions on the closure with `Lᵖ(Ω)`.

## Main results

* `ContinuousMap.memLp_top_extendZero`, `ContinuousMap.eLpNorm_top_extendZero_le`: the extension by
  zero of a continuous function on a compact null-measurable set is essentially bounded, by the sup
  norm.
* `ContinuousMap.coeFn_closureToLp`: the class of `u` is represented by its extension by zero.
* `ContinuousLinearMap.coeFn_extendZeroHolderL`: the pairing is computed pointwise.
* `ContinuousLinearMap.norm_extendZeroHolderL_apply_le`: pairing with `u` under `B` has operator
  norm at most `‖B‖ ‖u‖`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace ContinuousMap

section Top

variable {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {s : Set X} [CompactSpace s] {μ : Measure X}

/-- The extension by zero of a continuous function on a compact null-measurable set is essentially
bounded, for every measure. -/
theorem memLp_top_extendZero [SeminormedAddGroup F] (hs : NullMeasurableSet s μ) (u : C(s, F)) :
    MemLp u.extendZero ∞ μ := by
  obtain ⟨t, hts, ht, hst⟩ := hs.exists_measurable_subset_ae_eq
  have h : s.indicator u.extendZero = u.extendZero :=
    indicator_eq_self.2 fun x hx ↦ by_contra fun hxs ↦ hx (u.extendZero_of_notMem hxs)
  rw [← h, memLp_indicator_iff_restrict hs, Measure.restrict_congr_set hst.symm]
  exact u.continuousOn_extendZero.memLp_top_restrict_of_subset_isCompact
    (isCompact_iff_compactSpace.2 ‹_›) ht hts

/-- The `L^∞` seminorm of the extension by zero of a continuous function on a compact
null-measurable set is at most the sup norm, for every measure. -/
theorem eLpNorm_top_extendZero_le [SeminormedAddCommGroup F] (hs : NullMeasurableSet s μ)
    (u : C(s, F)) : eLpNorm u.extendZero ∞ μ ≤ ‖u‖ₑ := by
  rw [eLpNorm_exponent_top (u.memLp_top_extendZero hs).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound
    (.of_forall fun x ↦ eNorm_le_iff_norm_le.2 (u.norm_extendZero_le x))

private theorem norm_toLp_extendZero_le [NormedAddCommGroup F] (hs : NullMeasurableSet s μ)
    (u : C(s, F)) : ‖(u.memLp_top_extendZero hs).toLp _‖ ≤ ‖u‖ := by
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg u)
    ((u.eLpNorm_top_extendZero_le hs).trans_eq (ofReal_norm u).symm)

/-- The extension by zero of the continuous functions on a compact null-measurable set, as a
continuous linear map to `L^∞`, for every measure. -/
def extendZeroToLpTopL (𝕜 : Type*) [NormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hs : NullMeasurableSet s μ) : C(s, F) →L[𝕜] Lp F ∞ μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u.memLp_top_extendZero hs).toLp _
      map_add' := fun u v ↦ by
        simp only [extendZero_add]
        exact MemLp.toLp_add _ _
      map_smul' := fun c u ↦ by
        simp only [extendZero_smul, RingHom.id_apply]
        exact MemLp.toLp_const_smul _ _ }
    1 fun u ↦ (norm_toLp_extendZero_le hs u).trans_eq (one_mul _).symm

/-- The value of `ContinuousMap.extendZeroToLpTopL` at `u` is the class in `L^∞` of the extension of
`u` by zero. -/
theorem extendZeroToLpTopL_apply (𝕜 : Type*) [NormedField 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (hs : NullMeasurableSet s μ) (u : C(s, F)) :
    extendZeroToLpTopL 𝕜 hs u = (u.memLp_top_extendZero hs).toLp _ :=
  (rfl)

/-- The class of `u` in `L^∞` is represented by the extension of `u` by zero. -/
theorem coeFn_extendZeroToLpTopL (𝕜 : Type*) [NormedField 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (hs : NullMeasurableSet s μ) (u : C(s, F)) :
    extendZeroToLpTopL 𝕜 hs u =ᵐ[μ] u.extendZero :=
  (u.memLp_top_extendZero hs).coeFn_toLp

/-- Taking the class in `L^∞` of the extension by zero does not increase the norm. -/
theorem norm_extendZeroToLpTopL_apply_le (𝕜 : Type*) [NormedField 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (hs : NullMeasurableSet s μ) (u : C(s, F)) :
    ‖extendZeroToLpTopL 𝕜 hs u‖ ≤ ‖u‖ := by
  rw [extendZeroToLpTopL_apply]
  exact norm_toLp_extendZero_le hs u

end Top

variable {X F : Type*} [TopologicalSpace X] {Ω : Opens X} [NormedAddCommGroup F]
  [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace (closure (Ω : Set X))]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞)

/-- A continuous function on the compact closure of `Ω` belongs to every `Lᵖ(Ω)`. -/
theorem memLp_extendZero (u : C(closure (Ω : Set X), F)) :
    MemLp u.extendZero p (μ.restrict (Ω : Set X)) :=
  (u.memLp_top_extendZero measurableSet_closure.nullMeasurableSet).mono_exponent le_top

variable [Fact (1 ≤ p)]

section NormedField

variable (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]

/-- The classes in `Lᵖ(Ω)` of the continuous functions on the compact closure of `Ω`, as a
continuous linear map. -/
def closureToLp : C(closure (Ω : Set X), F) →L[𝕜] Lp F p (μ.restrict (Ω : Set X)) :=
  Lp.ofExponentLEL 𝕜 F le_top ∘L extendZeroToLpTopL 𝕜 measurableSet_closure.nullMeasurableSet

/-- The class of `u` is represented by the extension of `u` by zero. -/
theorem coeFn_closureToLp (u : C(closure (Ω : Set X), F)) :
    closureToLp μ p 𝕜 u =ᵐ[μ.restrict (Ω : Set X)] u.extendZero := by
  rw [closureToLp, ContinuousLinearMap.comp_apply, Lp.coeFn_ofExponentLEL]
  exact coeFn_extendZeroToLpTopL 𝕜 _ u

end NormedField

/-- Taking `Lᵖ` classes commutes with postcomposition by a continuous linear map. -/
theorem closureToLp_comp_compLeftContinuous {𝕜 G : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] (L : F →L[𝕜] G) :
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

variable {X 𝕜 F F' G : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {s : Set X} [CompactSpace s] {μ : Measure X}

/-- The pointwise pairing `(u, v) ↦ (x ↦ B (u x) (v x))` of the continuous functions on a compact
null-measurable set `s`, extended by zero, with `Lᵖ`, for a continuous bilinear map `B` and an
arbitrary measure, as a continuous bilinear map with values in `Lᵖ`. -/
def extendZeroHolderL (B : F →L[𝕜] F' →L[𝕜] G) (hs : NullMeasurableSet s μ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : C(s, F) →L[𝕜] Lp F' p μ →L[𝕜] Lp G p μ :=
  B.holderL μ ∞ p p ∘L ContinuousMap.extendZeroToLpTopL 𝕜 hs

/-- The pairing of `u` and `v` is `x ↦ B (u x) (v x)`, for the extension of `u` by zero. -/
theorem coeFn_extendZeroHolderL (B : F →L[𝕜] F' →L[𝕜] G) (hs : NullMeasurableSet s μ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (u : C(s, F)) (v : Lp F' p μ) :
    B.extendZeroHolderL hs p u v =ᵐ[μ] fun x ↦ B (u.extendZero x) (v x) := by
  filter_upwards [B.coeFn_holder (r := p) (ContinuousMap.extendZeroToLpTopL 𝕜 hs u) v,
    ContinuousMap.coeFn_extendZeroToLpTopL 𝕜 hs u] with x hx hu
  exact hx.trans (by rw [hu])

/-- Pairing with `u` under `B` has operator norm at most `‖B‖ ‖u‖` on `Lᵖ`. -/
theorem norm_extendZeroHolderL_apply_le (B : F →L[𝕜] F' →L[𝕜] G) (hs : NullMeasurableSet s μ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : C(s, F)) : ‖B.extendZeroHolderL hs p u‖ ≤ ‖B‖ * ‖u‖ := by
  rw [extendZeroHolderL, comp_apply]
  exact (B.holderL μ ∞ p p).le_of_opNorm_le_of_le B.norm_holderL_le
    (ContinuousMap.norm_extendZeroToLpTopL_apply_le 𝕜 hs u)

end ContinuousLinearMap
