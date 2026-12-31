/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.ScalarProjection
public import TauCeti.MeasureTheory.Function.Lp.ClosureToLp
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Analysis.Sobolev.GraphStep.Map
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
* `TauCeti.ContinuousW1p.prodMkL`: the pairing `(u, v) ↦ (x ↦ (u x, v x))`.
* `TauCeti.ContinuousW1p.evalL`: the evaluation at a point of the closure of `Ω`.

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

/-! ### Pairs -/

variable (μ Ω p F G) in
/-- **Pairing**: the element `x ↦ (u x, v x)` of `W^{1,p}(Ω, F × G) ∩ C⁰(closure Ω, F × G)`, as a
continuous linear function of the pair `(u, v)`. -/
def prodMkL :
    ContinuousW1p μ Ω p F × ContinuousW1p μ Ω p G →L[ℝ] ContinuousW1p μ Ω p (F × G) :=
  (postcompL μ Ω p (.inl ℝ F G)).coprod (postcompL μ Ω p (.inr ℝ F G))

/-- The value of the pair of `u` and `v` at `x` is `(u x, v x)`. -/
@[simp]
theorem prev_prodMkL_apply (u : ContinuousW1p μ Ω p F) (v : ContinuousW1p μ Ω p G)
    (x : closure (Ω : Set E)) : prev _ (prodMkL μ Ω p F G (u, v)) x = (prev _ u x, prev _ v x) := by
  simp [prodMkL]

/-- The extension by zero of a pair is the pair of the extensions by zero. -/
@[simp]
theorem extendZero_prev_prodMkL (u : ContinuousW1p μ Ω p F) (v : ContinuousW1p μ Ω p G) (x : E) :
    (prev _ (prodMkL μ Ω p F G (u, v))).extendZero x =
      ((prev _ u).extendZero x, (prev _ v).extendZero x) := by
  by_cases hx : x ∈ closure (Ω : Set E)
  · simp [ContinuousMap.extendZero_of_mem _ hx]
  · simp only [ContinuousMap.extendZero_of_notMem _ hx, Prod.mk_zero_zero]

/-- The weak derivative of a pair is the pair of the weak derivatives. -/
theorem coeFn_weakFDeriv_prodMkL (u : ContinuousW1p μ Ω p F) (v : ContinuousW1p μ Ω p G) :
    weakFDeriv _ (prodMkL μ Ω p F G (u, v)) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      (weakFDeriv _ u x).prod (weakFDeriv _ v x) := by
  rw [prodMkL, ContinuousLinearMap.coprod_apply, ← weakFDerivL_apply, map_add, weakFDerivL_apply,
    weakFDerivL_apply, weakFDeriv_postcompL, weakFDeriv_postcompL]
  filter_upwards [Lp.coeFn_add
      ((ContinuousLinearMap.compL ℝ E F (F × G) (.inl ℝ F G)).compLpL p _ (weakFDeriv _ u))
      ((ContinuousLinearMap.compL ℝ E G (F × G) (.inr ℝ F G)).compLpL p _ (weakFDeriv _ v)),
    (ContinuousLinearMap.compL ℝ E F (F × G) (.inl ℝ F G)).coeFn_compLpL (weakFDeriv _ u),
    (ContinuousLinearMap.compL ℝ E G (F × G) (.inr ℝ F G)).coeFn_compLpL (weakFDeriv _ v)]
    with x h h₁ h₂
  rw [h, Pi.add_apply, h₁, h₂]
  ext v <;> simp

/-- The first component of the pair of `u` and `v` is `u`. -/
@[simp]
theorem postcompL_fst_prodMkL (u : ContinuousW1p μ Ω p F) (v : ContinuousW1p μ Ω p G) :
    postcompL μ Ω p (.fst ℝ F G) (prodMkL μ Ω p F G (u, v)) = u := by
  refine ext_prev_weakFDeriv (by ext; simp) (Lp.ext ?_)
  rw [weakFDeriv_postcompL]
  filter_upwards [(ContinuousLinearMap.compL ℝ E (F × G) F (.fst ℝ F G)).coeFn_compLpL
    (weakFDeriv _ (prodMkL μ Ω p F G (u, v))), coeFn_weakFDeriv_prodMkL u v] with x h₁ h₂
  rw [h₁, h₂]
  ext y
  simp

/-- The second component of the pair of `u` and `v` is `v`. -/
@[simp]
theorem postcompL_snd_prodMkL (u : ContinuousW1p μ Ω p F) (v : ContinuousW1p μ Ω p G) :
    postcompL μ Ω p (.snd ℝ F G) (prodMkL μ Ω p F G (u, v)) = v := by
  refine ext_prev_weakFDeriv (by ext; simp) (Lp.ext ?_)
  rw [weakFDeriv_postcompL]
  filter_upwards [(ContinuousLinearMap.compL ℝ E (F × G) G (.snd ℝ F G)).coeFn_compLpL
    (weakFDeriv _ (prodMkL μ Ω p F G (u, v))), coeFn_weakFDeriv_prodMkL u v] with x h₁ h₂
  rw [h₁, h₂]
  ext y
  simp

/-- An element with values in a product is the pair of its two components. -/
@[simp]
theorem prodMkL_postcompL_fst_postcompL_snd (w : ContinuousW1p μ Ω p (F × G)) :
    prodMkL μ Ω p F G (postcompL μ Ω p (.fst ℝ F G) w, postcompL μ Ω p (.snd ℝ F G) w) = w := by
  refine ext_prev_weakFDeriv (by ext <;> simp) (Lp.ext ?_)
  filter_upwards [coeFn_weakFDeriv_prodMkL (postcompL μ Ω p (.fst ℝ F G) w)
      (postcompL μ Ω p (.snd ℝ F G) w),
    (ContinuousLinearMap.compL ℝ E (F × G) F (.fst ℝ F G)).coeFn_compLpL (weakFDeriv _ w),
    (ContinuousLinearMap.compL ℝ E (F × G) G (.snd ℝ F G)).coeFn_compLpL (weakFDeriv _ w)]
    with x h h₁ h₂
  rw [h, weakFDeriv_postcompL, weakFDeriv_postcompL, h₁, h₂]
  ext y <;> simp

/-! ### Evaluation at a point -/

variable (μ p F) in
/-- **Evaluation at a point** of the closure of `Ω`, as a continuous linear map on
`W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`. -/
def evalL (x : closure (Ω : Set E)) : ContinuousW1p μ Ω p F →L[ℝ] F :=
  ContinuousMap.evalCLM ℝ x ∘L prevL (closureToLp μ p ℝ (Ω := Ω) (F := F))

/-- The evaluation at `x` is the value at `x`. -/
@[simp]
theorem evalL_apply (x : closure (Ω : Set E)) (u : ContinuousW1p μ Ω p F) :
    evalL μ p F x u = prev _ u x := by
  simp [evalL]

/-- The values at a point of two elements are at most as far apart as the elements. -/
theorem dist_extendZero_prev_le (u v : ContinuousW1p μ Ω p F) (x : E) :
    dist ((prev _ u).extendZero x) ((prev _ v).extendZero x) ≤ dist u v := by
  by_cases hx : x ∈ closure (Ω : Set E)
  · rw [ContinuousMap.extendZero_of_mem _ hx, ContinuousMap.extendZero_of_mem _ hx]
    refine (ContinuousMap.dist_apply_le_dist _).trans ?_
    rw [dist_eq_norm, dist_eq_norm, ← prev_sub]
    exact norm_prev_le _ _
  · simp [ContinuousMap.extendZero_of_notMem _ hx]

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
  simp [ContinuousMap.inclusion]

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
@[simp]
theorem weakFDeriv_restrictL {O : Opens E} [CompactSpace (closure (O : Set E))] (hO : O ≤ Ω)
    (u : ContinuousW1p μ Ω p F) :
    weakFDeriv _ (restrictL hO u) =
      Lp.restrictOfSubsetL (SetLike.coe_subset_coe.2 hO) (weakFDeriv _ u) := by
  simp [weakFDeriv_coe, restrictL]

/-- The weak derivative of the restriction to a smaller open set agrees almost everywhere there with
the weak derivative. -/
theorem coeFn_weakFDeriv_restrictL {O : Opens E} [CompactSpace (closure (O : Set E))] (hO : O ≤ Ω)
    (u : ContinuousW1p μ Ω p F) :
    weakFDeriv _ (restrictL hO u) =ᵐ[μ.restrict (O : Set E)] weakFDeriv _ u := by
  rw [weakFDeriv_restrictL]
  exact Lp.coeFn_restrictOfSubsetL _ _

/-- The restriction to the same open set is the identity. -/
@[simp]
theorem restrictL_self (u : ContinuousW1p μ Ω p F) : restrictL le_rfl u = u :=
  ext_prev_weakFDeriv (by ext; simp) (Lp.ext (coeFn_weakFDeriv_restrictL le_rfl u))

/-- Restricting to `O` and then to `O' ≤ O` is restricting to `O'`. -/
@[simp]
theorem restrictL_restrictL {O O' : Opens E} [CompactSpace (closure (O : Set E))]
    [CompactSpace (closure (O' : Set E))] (hO : O ≤ Ω) (hO' : O' ≤ O)
    (u : ContinuousW1p μ Ω p F) :
    restrictL hO' (restrictL hO u) = restrictL (hO'.trans hO) u := by
  refine ext_prev_weakFDeriv (by ext; simp) (Lp.ext ?_)
  filter_upwards [coeFn_weakFDeriv_restrictL hO' (restrictL hO u),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hO')
      (coeFn_weakFDeriv_restrictL hO u),
    coeFn_weakFDeriv_restrictL (hO'.trans hO) u] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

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
