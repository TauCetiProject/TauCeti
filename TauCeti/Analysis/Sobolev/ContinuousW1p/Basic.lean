/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Geometry.Manifold.ContMDiff.Submodule

/-!
# The Banach space of continuous `W^{1,p}` functions on a bounded open set

Let `Ω` be an open subset with compact closure of a finite-dimensional real normed space `E`, let
`F` be a real Banach space and `1 ≤ p ≤ ∞`. This file defines the space

`W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`

(`TauCeti.ContinuousW1p`) of the continuous functions `u` on the closure of `Ω` with a weak
derivative `Du ∈ Lᵖ(Ω)`, with the maximum of the sup norm of `u` and the `Lᵖ` norm of `Du`. It is a
Banach space, being a closed subspace of the product of the two spaces, for every `p` and without
regularity of the boundary of `Ω`.

For `p` larger than the dimension of `E`, Morrey's theorem gives the elements of `W^{1,p}`
continuous representatives, on the closure of `Ω` if `Ω` has a bounded extension operator. This is
the range of exponents used for spaces of `W^{1,p}` maps between manifolds, where nonlinear changes
of coordinates in the target act on continuous maps. The comparison of the two norms is not proved
here.

## Main definitions

* `TauCeti.closureExtend`: the extension by zero of a continuous function on the closure of `Ω`.
* `TauCeti.closureToLp`: the class in `Lᵖ(Ω)` of a continuous function on the closure of `Ω`.
* `TauCeti.ContinuousW1p`: the space `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`.
* `TauCeti.ContinuousW1p.valueL`, `TauCeti.ContinuousW1p.weakFDerivL`: the continuous function and
  the weak derivative of an element, as continuous linear maps.
* `TauCeti.ContinuousW1p.mk`: the element given by a function and its weak derivative.

## Main results

* `TauCeti.ContinuousW1p.instCompleteSpace`: completeness.
* `TauCeti.ContinuousW1p.valueL_injective`: an element is determined by its continuous function.
* `TauCeti.ContinuousW1p.contDiffAt_iff`: a map into the space is smooth exactly when its value and
  its weak derivative are.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace TauCeti

section Extend

variable {E F : Type*} [TopologicalSpace E] {Ω : Opens E} [NormedAddCommGroup F]

/-- The extension by zero to `E` of a continuous function on the closure of `Ω`. -/
def closureExtend (u : C(closure (Ω : Set E), F)) : E → F :=
  Function.extend Subtype.val u 0

/-- On the closure of `Ω` the extension by zero is the given function. -/
theorem closureExtend_of_mem (u : C(closure (Ω : Set E), F)) {x : E}
    (hx : x ∈ closure (Ω : Set E)) : closureExtend u x = u ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply _ _ (⟨x, hx⟩ : closure (Ω : Set E))

/-- The extension by zero is continuous on the closure of `Ω`. -/
theorem continuousOn_closureExtend (u : C(closure (Ω : Set E), F)) :
    ContinuousOn (closureExtend u) (closure (Ω : Set E)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact u.continuous.congr fun x ↦ (closureExtend_of_mem u x.property).symm

variable [MeasurableSpace E] [CompactSpace (closure (Ω : Set E))]

/-- An open set with compact closure has finite measure. -/
theorem isFiniteMeasure_restrict_of_compactSpace_closure (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] (Ω : Opens E) [CompactSpace (closure (Ω : Set E))] :
    IsFiniteMeasure (μ.restrict (Ω : Set E)) :=
  isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
    (isCompact_iff_compactSpace.2 ‹_›).measure_lt_top.ne (measure_mono subset_closure))

variable [OpensMeasurableSpace E]

/-- The sup norm bounds the extension by zero almost everywhere on `Ω`. -/
theorem ae_norm_closureExtend_le (μ : Measure E) (u : C(closure (Ω : Set E), F)) :
    ∀ᵐ x ∂μ.restrict (Ω : Set E), ‖closureExtend u x‖ ≤ ‖u‖ := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [closureExtend_of_mem u (subset_closure hx)]
  exact u.norm_coe_le_norm _

variable [SecondCountableTopology E]

/-- A continuous function on the compact closure of `Ω` belongs to every `Lᵖ(Ω)`. -/
theorem memLp_closureExtend (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞)
    (u : C(closure (Ω : Set E), F)) : MemLp (closureExtend u) p (μ.restrict (Ω : Set E)) :=
  have := isFiniteMeasure_restrict_of_compactSpace_closure μ Ω
  .of_bound (((continuousOn_closureExtend u).mono subset_closure).aestronglyMeasurable
    Ω.isOpen.measurableSet) ‖u‖ (ae_norm_closureExtend_le μ u)

variable [NormedSpace ℝ F] (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞)

/-- The classes in `Lᵖ(Ω)` of the continuous functions on the compact closure of `Ω`, as a
continuous linear map. -/
def closureToLp [Fact (1 ≤ p)] :
    C(closure (Ω : Set E), F) →L[ℝ] Lp F p (μ.restrict (Ω : Set E)) :=
  have := isFiniteMeasure_restrict_of_compactSpace_closure μ Ω
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_closureExtend μ p u).toLp _
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_closureExtend μ p (u + v)).coeFn_toLp,
          (memLp_closureExtend μ p u).coeFn_toLp, (memLp_closureExtend μ p v).coeFn_toLp,
          Lp.coeFn_add ((memLp_closureExtend μ p u).toLp _) ((memLp_closureExtend μ p v).toLp _),
          ae_restrict_mem Ω.isOpen.measurableSet] with x h h₁ h₂ h₃ hx
        rw [h, h₃, Pi.add_apply, h₁, h₂]
        simp only [closureExtend_of_mem _ (subset_closure hx), add_apply]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_closureExtend μ p (c • u)).coeFn_toLp,
          (memLp_closureExtend μ p u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_closureExtend μ p u).toLp _),
          ae_restrict_mem Ω.isOpen.measurableSet] with x h h₁ h₃ hx
        rw [h, RingHom.id_apply, h₃, Pi.smul_apply, h₁]
        simp only [closureExtend_of_mem _ (subset_closure hx), smul_apply] }
    ((μ.restrict (Ω : Set E)).real univ ^ p.toReal⁻¹) fun u ↦ by
      refine Lp.norm_le_of_ae_bound (norm_nonneg u) ?_
      filter_upwards [(memLp_closureExtend μ p u).coeFn_toLp, ae_norm_closureExtend_le μ u]
        with x h h₁
      exact (congrArg _ h).trans_le h₁

/-- The class of `u` is represented by the extension of `u` by zero. -/
theorem coeFn_closureToLp [Fact (1 ≤ p)] (u : C(closure (Ω : Set E), F)) :
    closureToLp μ p u =ᵐ[μ.restrict (Ω : Set E)] closureExtend u :=
  (memLp_closureExtend μ p u).coeFn_toLp

end Extend

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
  [CompactSpace (closure (Ω : Set E))] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The pairs `(u, D)` of a continuous function `u` on the closure of `Ω` and a field `D ∈ Lᵖ(Ω)`
that is a weak derivative of `u` on `Ω`, as a closed subspace of the product Banach space. -/
def continuousW1pSubmodule :
    ClosedSubmodule ℝ (C(closure (Ω : Set E), F) × Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E))) :=
  (weakDerivStepSubmodule μ Ω p (closureToLp μ p)).comap
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap

variable {μ Ω p F}

/-- A pair belongs to `TauCeti.continuousW1pSubmodule` exactly when its second component is a weak
derivative of its first. -/
theorem mem_continuousW1pSubmodule
    {J : C(closure (Ω : Set E), F) × Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E))} :
    J ∈ continuousW1pSubmodule μ Ω p F ↔ HasWeakFDerivOn μ Ω (closureExtend J.1) J.2 := by
  have := isFiniteMeasure_restrict_of_compactSpace_closure μ Ω
  rw [continuousW1pSubmodule, ClosedSubmodule.mem_comap]
  refine (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn _ _).trans ?_
  exact ⟨fun h ↦ h.congr_ae (coeFn_closureToLp μ p J.1),
    fun h ↦ h.congr_ae (coeFn_closureToLp μ p J.1).symm⟩

variable (μ Ω p F) in
/-- **The Banach space `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`**, for an open set `Ω` with compact
closure. Its elements are pairs of a continuous function on the closure of `Ω` and its weak
derivative in `Lᵖ(Ω)`, with the maximum of the sup norm and the `Lᵖ` norm. -/
def ContinuousW1p : Type _ := (continuousW1pSubmodule μ Ω p F).toSubmodule

namespace ContinuousW1p

/-- The normed group structure of the closed subspace `TauCeti.continuousW1pSubmodule`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ContinuousW1p μ Ω p F) :=
  inferInstanceAs (NormedAddCommGroup (continuousW1pSubmodule μ Ω p F).toSubmodule)

/-- The normed space structure of the closed subspace `TauCeti.continuousW1pSubmodule`. -/
instance instNormedSpace : NormedSpace ℝ (ContinuousW1p μ Ω p F) :=
  inferInstanceAs (NormedSpace ℝ (continuousW1pSubmodule μ Ω p F).toSubmodule)

/-- The space `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)` is complete. -/
instance instCompleteSpace : CompleteSpace (ContinuousW1p μ Ω p F) :=
  (continuousW1pSubmodule μ Ω p F).isClosed.completeSpace_coe

variable (μ Ω p F) in
/-- The continuous function underlying an element of `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`, as a
continuous linear map. -/
def valueL : ContinuousW1p μ Ω p F →L[ℝ] C(closure (Ω : Set E), F) :=
  ContinuousLinearMap.fst ℝ _ _ ∘L (continuousW1pSubmodule μ Ω p F).toSubmodule.subtypeL

variable (μ Ω p F) in
/-- The weak derivative of an element of `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`, as a continuous linear
map. -/
def weakFDerivL : ContinuousW1p μ Ω p F →L[ℝ] Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E)) :=
  ContinuousLinearMap.snd ℝ _ _ ∘L (continuousW1pSubmodule μ Ω p F).toSubmodule.subtypeL

/-- The second component of an element is a weak derivative of the first. -/
theorem hasWeakFDerivOn (u : ContinuousW1p μ Ω p F) :
    HasWeakFDerivOn μ Ω (closureExtend (valueL μ Ω p F u)) (weakFDerivL μ Ω p F u) :=
  mem_continuousW1pSubmodule.1 (Subtype.property u)

/-- **An element is determined by its continuous function**: the weak derivative is unique. -/
theorem valueL_injective : Function.Injective (valueL μ Ω p F) := fun u v h ↦ by
  refine Subtype.ext (Prod.ext h (Lp.ext ?_))
  exact u.hasWeakFDerivOn.ae_eq (h ▸ v.hasWeakFDerivOn)

/-- Two elements with the same continuous function are equal. -/
@[ext]
theorem ext {u v : ContinuousW1p μ Ω p F}
    (h : ∀ x, valueL μ Ω p F u x = valueL μ Ω p F v x) : u = v :=
  valueL_injective (ContinuousMap.ext h)

/-- The norm is the maximum of the sup norm of the value and the `Lᵖ` norm of the weak
derivative. -/
theorem norm_eq_max (u : ContinuousW1p μ Ω p F) :
    ‖u‖ = max ‖valueL μ Ω p F u‖ ‖weakFDerivL μ Ω p F u‖ := (rfl)

/-- **Smoothness into `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`** is smoothness of the value and of the
weak derivative. -/
theorem contDiffAt_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞}
    {g : X → ContinuousW1p μ Ω p F} {x : X} :
    ContDiffAt ℝ n g x ↔ ContDiffAt ℝ n (fun y ↦ valueL μ Ω p F (g y)) x ∧
      ContDiffAt ℝ n (fun y ↦ weakFDerivL μ Ω p F (g y)) x := by
  refine ⟨fun h ↦ ⟨(valueL μ Ω p F).contDiff.contDiffAt.comp x h,
    (weakFDerivL μ Ω p F).contDiff.contDiffAt.comp x h⟩, fun h ↦ ?_⟩
  refine (ContMDiffAt.of_subtypeVal_comp (I := 𝓘(ℝ, X))
    (continuousW1pSubmodule μ Ω p F).isClosed ?_).contDiffAt
  exact (h.1.prodMk h.2).contMDiffAt

/-- The element given by a continuous function with a weak derivative in `Lᵖ(Ω)`. -/
def mk (u : C(closure (Ω : Set E), F)) (D : E → E →L[ℝ] F)
    (hD : HasWeakFDerivOn μ Ω (closureExtend u) D) (hDp : MemLp D p (μ.restrict (Ω : Set E))) :
    ContinuousW1p μ Ω p F :=
  ⟨(u, hDp.toLp D), mem_continuousW1pSubmodule.2 (hD.congr_ae_deriv hDp.coeFn_toLp.symm)⟩

/-- The value of `TauCeti.ContinuousW1p.mk`. -/
@[simp]
theorem valueL_mk (u : C(closure (Ω : Set E), F)) (D : E → E →L[ℝ] F)
    (hD : HasWeakFDerivOn μ Ω (closureExtend u) D) (hDp : MemLp D p (μ.restrict (Ω : Set E))) :
    valueL μ Ω p F (mk u D hD hDp) = u := (rfl)

/-- The weak derivative of `TauCeti.ContinuousW1p.mk`. -/
@[simp]
theorem weakFDerivL_mk (u : C(closure (Ω : Set E), F)) (D : E → E →L[ℝ] F)
    (hD : HasWeakFDerivOn μ Ω (closureExtend u) D) (hDp : MemLp D p (μ.restrict (Ω : Set E))) :
    weakFDerivL μ Ω p F (mk u D hD hDp) = hDp.toLp D := (rfl)

end ContinuousW1p

end TauCeti
