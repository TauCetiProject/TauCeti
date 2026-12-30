/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.ScalarProjection
public import TauCeti.MeasureTheory.Function.Lp.ClosureToLp
import TauCeti.Analysis.Sobolev.GraphStep.Map
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Topology.ContinuousMap.Algebra

/-!
# The Banach space of continuous `W^{1,p}` functions on a bounded open set

Let `Ω` be an open subset with compact closure of a real normed space `E`, let `F` be a real Banach
space and `1 ≤ p ≤ ∞`. The space

`W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`

(`TauCeti.ContinuousW1p`) consists of the continuous functions `u` on the closure of `Ω` with a weak
derivative `Du ∈ Lᵖ(Ω)`. It is the weak-derivative graph space `TauCeti.WeakDerivStep` over the map
`ContinuousMap.closureToLp` from `C(closure Ω, F)` to `Lᵖ(Ω, F)`, so it is a Banach space for a norm
equivalent to the maximum of the sup norm of `u` and the `Lᵖ` norm of `Du`, for every `p` and
without regularity of the boundary of `Ω`. The function and the weak derivative of an element are
`TauCeti.WeakDerivStep.prev` and `TauCeti.WeakDerivStep.weakFDeriv`.

For `p` larger than the dimension of `E`, Morrey's theorem gives the elements of `W^{1,p}`
continuous representatives, on the closure of `Ω` if `Ω` has a bounded extension operator. This is
the range of exponents used for spaces of `W^{1,p}` maps between manifolds, where nonlinear changes
of coordinates in the target act on continuous maps. The comparison of the two norms is not proved
here.

## Main definitions

* `TauCeti.ContinuousW1p`: the space `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`.
* `TauCeti.ContinuousW1p.mk`: the element given by a continuous function and a weak derivative.
* `TauCeti.ContinuousW1p.mapsToSet`: the elements with values in a set.
* `TauCeti.ContinuousW1p.restrictL`: the restriction to a smaller open set.
* `TauCeti.ContinuousW1p.postcompL`: postcomposition with a continuous linear map.

## Main results

* `TauCeti.ContinuousW1p.hasWeakFDerivOn`: the weak derivative of an element is a weak derivative of
  its continuous function.
* `TauCeti.ContinuousW1p.isOpen_mapsToSet`: the elements with values in an open set form an open
  set.
* `TauCeti.ContinuousW1p.coeFn_value_toW1pL`: the scalar Sobolev function
  `TauCeti.WeakDerivStep.toW1pL` defined by a continuous linear functional `ℓ` and an element `u` is
  `ℓ ∘ u`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **The Banach space `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`**, for an open set `Ω` with compact
closure: the weak-derivative graph space over the map from the continuous functions on the closure
of `Ω` to `Lᵖ(Ω, F)`. Its elements are pairs of a continuous function on the closure of `Ω` and its
weak derivative in `Lᵖ(Ω)`. -/
abbrev ContinuousW1p (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (Ω : Opens E)
    [CompactSpace (closure (Ω : Set E))] (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :=
  WeakDerivStep (X := C(closure (Ω : Set E), F)) (F := F) μ Ω p (ContinuousMap.closureToLp μ p ℝ)

namespace ContinuousW1p

open WeakDerivStep
open ContinuousMap (closureToLp)

variable {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E}
  [CompactSpace (closure (Ω : Set E))] {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The weak derivative of an element is a weak derivative of its continuous function. -/
theorem hasWeakFDerivOn (u : ContinuousW1p μ Ω p F) :
    HasWeakFDerivOn μ Ω (WeakDerivStep.prev _ u).extendZero (WeakDerivStep.weakFDeriv _ u) :=
  (WeakDerivStep.hasWeakFDerivOn_base_prev _ u).congr_ae (ContinuousMap.coeFn_closureToLp μ p ℝ _)

/-- The element of `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)` given by a continuous function on the closure
of `Ω` and a weak derivative of it in `Lᵖ(Ω)`. -/
def mk (u : C(closure (Ω : Set E), F)) (D : Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E)))
    (h : HasWeakFDerivOn μ Ω u.extendZero D) : ContinuousW1p μ Ω p F :=
  WeakDerivStep.mk _ u D (h.congr_ae (ContinuousMap.coeFn_closureToLp μ p ℝ u).symm)

/-- The continuous function of the element given by `u` and `D` is `u`. -/
@[simp]
theorem prev_mk (u : C(closure (Ω : Set E), F))
    (D : Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E))) (h : HasWeakFDerivOn μ Ω u.extendZero D) :
    prev _ (mk u D h) = u :=
  WeakDerivStep.prev_mk _ _ _ _

/-- The weak derivative of the element given by `u` and `D` is `D`. -/
@[simp]
theorem weakFDeriv_mk (u : C(closure (Ω : Set E), F))
    (D : Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E))) (h : HasWeakFDerivOn μ Ω u.extendZero D) :
    weakFDeriv _ (mk u D h) = D :=
  WeakDerivStep.weakFDeriv_mk _ _ _ _

/-! ### Elements with values in a set -/

/-- The elements of `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)` with values in `W` on the closure of `Ω`. -/
def mapsToSet (W : Set F) : Set (ContinuousW1p μ Ω p F) := {u | ∀ x, prev _ u x ∈ W}

/-- Membership in `TauCeti.ContinuousW1p.mapsToSet`. -/
@[simp]
theorem mem_mapsToSet {W : Set F} {u : ContinuousW1p μ Ω p F} :
    u ∈ mapsToSet W ↔ ∀ x, prev _ u x ∈ W := Iff.rfl

/-- The elements with values in an open set form an open set. -/
theorem isOpen_mapsToSet {W : Set F} (hW : IsOpen W) :
    IsOpen (mapsToSet W : Set (ContinuousW1p μ Ω p F)) := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := closure (Ω : Set E)) isCompact_univ
    hW).preimage (prevL (closureToLp μ p ℝ (Ω := Ω) (F := F))).continuous
  simpa [mapsToSet, MapsTo, preimage] using h

/-! ### Postcomposition with a continuous linear map -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

variable (μ Ω p) in
/-- Postcomposition with a continuous linear map, as a continuous linear map between the spaces
`W^{1,p} ∩ C⁰`. -/
def postcompL (L : F →L[ℝ] G) : ContinuousW1p μ Ω p F →L[ℝ] ContinuousW1p μ Ω p G :=
  mapL _ _ (L.compLeftContinuous ℝ (closure (Ω : Set E))) L
    (ContinuousMap.closureToLp_comp_compLeftContinuous μ p L)

/-- Postcomposition with a continuous linear map is computed pointwise. -/
@[simp]
theorem prev_postcompL_apply (L : F →L[ℝ] G) (u : ContinuousW1p μ Ω p F)
    (x : closure (Ω : Set E)) : prev _ (postcompL μ Ω p L u) x = L (prev _ u x) := by
  rw [postcompL, prev_mapL, L.compLeftContinuous_apply_apply]

/-- The weak derivative of the postcomposition with `L` is that of `u` followed by `L`. -/
@[simp]
theorem weakFDeriv_postcompL (L : F →L[ℝ] G) (u : ContinuousW1p μ Ω p F) :
    weakFDeriv _ (postcompL μ Ω p L u) =
      (ContinuousLinearMap.compL ℝ E F G L).compLpL p (μ.restrict (Ω : Set E))
        (weakFDeriv _ u) := by
  simp [postcompL]

/-! ### Restriction to a smaller open set -/

private theorem hasWeakFDerivOn_restrict {O : Opens E} (hO : O ≤ Ω)
    (u : ContinuousW1p μ Ω p F) :
    HasWeakFDerivOn μ O
      (ContinuousMap.compCLM ℝ F (ContinuousMap.inclusion (closure_mono hO)) (prev _ u)).extendZero
      (Lp.restrictOfSubsetL (SetLike.coe_subset_coe.2 hO) (weakFDeriv _ u)) := by
  refine (((hasWeakFDerivOn u).mono hO).congr_ae ?_).congr_ae_deriv
    (Lp.coeFn_restrictOfSubsetL (SetLike.coe_subset_coe.2 hO) _).symm
  filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with x hx
  rw [ContinuousMap.extendZero_of_mem _ (subset_closure hx),
    ContinuousMap.extendZero_of_mem _ (subset_closure (hO hx))]
  rfl

/-- **Restriction to a smaller open set**, as a continuous linear map between the spaces
`W^{1,p} ∩ C⁰`. -/
def restrictL {O : Opens E} [CompactSpace (closure (O : Set E))] (hO : O ≤ Ω) :
    ContinuousW1p μ Ω p F →L[ℝ] ContinuousW1p μ O p F :=
  ContinuousLinearMap.codRestrict
    (((ContinuousMap.compCLM ℝ F (ContinuousMap.inclusion (closure_mono hO))).withLpProdMap 2
        (Lp.restrictOfSubsetL (SetLike.coe_subset_coe.2 hO))).comp
      (ContinuousW1p μ Ω p F).subtypeL)
    _ fun u ↦ (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn _ _).mpr <| by
      have hu := (hasWeakFDerivOn_restrict hO u).congr_ae
        (ContinuousMap.coeFn_closureToLp μ p ℝ _).symm
      rw [prev_coe, weakFDeriv_coe] at hu
      simpa using hu

/-- The restriction to a smaller open set has the same values. -/
@[simp]
theorem prev_restrictL_apply {O : Opens E} [CompactSpace (closure (O : Set E))] (hO : O ≤ Ω)
    (u : ContinuousW1p μ Ω p F) (x : closure (O : Set E)) :
    prev _ (restrictL hO u) x = prev _ u (inclusion (closure_mono hO) x) := by
  simp [prev_coe, restrictL, ContinuousMap.inclusion]

/-- The weak derivative of the restriction to a smaller open set is the restriction of the weak
derivative. -/
theorem coeFn_weakFDeriv_restrictL {O : Opens E} [CompactSpace (closure (O : Set E))] (hO : O ≤ Ω)
    (u : ContinuousW1p μ Ω p F) :
    weakFDeriv _ (restrictL hO u) =ᵐ[μ.restrict (O : Set E)] weakFDeriv _ u := by
  have h : weakFDeriv _ (restrictL hO u) =
      Lp.restrictOfSubsetL (SetLike.coe_subset_coe.2 hO) (weakFDeriv _ u) := by
    simp [weakFDeriv_coe, restrictL]
  rw [h]
  exact Lp.coeFn_restrictOfSubsetL _ _

/-! ### Scalar projections -/

/-- The scalar Sobolev function obtained by applying a continuous linear functional `ℓ` to an
element `u` of `W^{1,p} ∩ C⁰` is `ℓ ∘ u` almost everywhere. -/
theorem coeFn_value_toW1pL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} [CompactSpace (closure (Ω : Set E))] (ℓ : F →L[ℝ] ℝ)
    (u : ContinuousW1p μ Ω p F) :
    W1p.value (toW1pL _ ℓ u) =ᵐ[μ.restrict Ω] fun y ↦ ℓ ((prev _ u).extendZero y) := by
  rw [value_toW1pL]
  filter_upwards [ℓ.coeFn_compLpL (closureToLp μ p ℝ (prev _ u)),
    ContinuousMap.coeFn_closureToLp μ p ℝ (prev _ u)] with y h₁ h₂
  rw [h₁, h₂]

end ContinuousW1p

end TauCeti
