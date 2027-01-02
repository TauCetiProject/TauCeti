/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.Normed.Order.PositiveLinearMap
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
public import TauCeti.MeasureTheory.Integral.AddContent
public import TauCeti.MeasureTheory.Measure.AddContent.Completion
public import TauCeti.MeasureTheory.SetAlgebra
import TauCeti.Algebra.Order.Group.Lattice
import TauCeti.MeasureTheory.Measure.AddContent.Basic

/-!
# Functionals on `L∞` and finitely additive set functions on measurable sets

Let `μ` be a measure on a measurable space `α`. Evaluating a linear functional `M` on `L∞(α, μ)`
at the classes `[1_s]` of indicator functions of measurable sets gives a finitely additive real
set function `s ↦ M [1_s]` on the measurable sets (`LinearMap.toAddContentLpTop`). It vanishes on
`μ`-null sets, since their indicators vanish in `L∞`, and it is nonnegative when `M` is positive.

Conversely, every nonnegative real content `ν` on the measurable sets that vanishes on `μ`-null
sets arises in this way from exactly one positive linear functional on `L∞(α, μ)`
(`PositiveLinearMap.ofAddContentLpTop`). A real simple function `f` is integrated by the finite
sum `∑ c, c * ν {x | f x = c}` (`MeasureTheory.AddContent.integralSimple`). Null annihilation
makes this sum depend only on the class of `f` in `L∞`, and bounds it by `ν univ` times the
essential supremum of `|f|`. Simple functions are uniformly dense among essentially bounded
functions (`MeasureTheory.SimpleFunc.denseRange_toLpTop`), so the integral extends uniquely by
continuity, and the extension is positive because its norm is at most its value `ν univ` at the
constant one. The values of a content on nonmeasurable sets
play no role: the inverse laws hold on measurable sets.

For a left-invariant measure on a group, left translation of a class in `L∞` translates the
indicators, and a positive functional is invariant under left translation exactly when its
content is invariant under translation of measurable sets
(`PositiveLinearMap.forall_apply_leftTranslation_eq_iff`). Thus left-invariant means on Haar
`L∞` are the same as left-invariant finitely additive probabilities on the Borel sets vanishing on
Haar-null sets
(`MeasureTheory.exists_invariant_positiveLinearMap_lpTop_iff_exists_invariantContent`, with
`ℝ≥0∞`-valued probabilities as in the discrete `TauCeti.amenable_iff_exists_invariantContent`).

A content on the measurable sets vanishing on `μ`-null sets extends uniquely to the
`μ`-null-measurable sets (`MeasureTheory.AddContent.completion`). So positive functionals on
`L∞(α, μ)` correspond equally to nonnegative contents on the measurable sets of the completion of
`μ` vanishing on null sets (`PositiveLinearMap.addContentLpTopCompletionEquiv`), and invariance
under left translation again matches invariance of the content.

The construction follows the discrete case in
`TauCeti/Topology/ContinuousMap/Bounded/AddContent.lean`, and shares its finite sums
`MeasureTheory.AddContent.integralSimple`; the extension is `LinearMap.extendOfNorm`. The classes
`TauCeti.linftyIndicator μ ℝ s hs` of indicators and `MeasureTheory.SimpleFunc.toLpTop μ 𝕜` of
simple functions in `L∞` come from `TauCeti/MeasureTheory/Function/Lp/Indicator.lean` and
`TauCeti/MeasureTheory/Function/SimpleFunc/Dense.lean`.

## Main definitions

* `LinearMap.toAddContentLpTop`: the content `s ↦ M [1_s]` of a linear functional on `L∞`.
* `PositiveLinearMap.ofAddContentLpTop`: integration against a nonnegative content vanishing on
  null sets, as a positive linear functional on `L∞`.
* `PositiveLinearMap.addContentLpTopEquiv`: the two constructions as an equivalence onto the
  contents that also vanish on nonmeasurable sets.
* `PositiveLinearMap.addContentLpTopCompletionEquiv`: the same correspondence with contents on
  the null-measurable sets.

## Main results

* `PositiveLinearMap.ofAddContentLpTop_linftyIndicator` and
  `PositiveLinearMap.ofAddContentLpTop_toAddContentLpTop`: the two constructions are inverse.
* `PositiveLinearMap.ofAddContentLpTop_congr`: contents agreeing on measurable sets give the same
  functional.
* `PositiveLinearMap.le_iff_addContentLpTopEquiv_le`: `addContentLpTopEquiv` matches the order of
  functionals on the nonnegative cone with the pointwise order of contents.
* `PositiveLinearMap.addContentLpTopEquiv_add_apply` and
  `PositiveLinearMap.addContentLpTopCompletionEquiv_add_apply`: both correspondences send sums of
  functionals to pointwise sums of contents.
* `PositiveLinearMap.addContentLpTopCompletionEquiv_apply`: the completed content of a
  null-measurable set is the value of the functional on its indicator class.
* `PositiveLinearMap.forall_apply_leftTranslation_eq_iff`: invariance of a functional under left
  translation is invariance of its content.
* `MeasureTheory.exists_invariant_positiveLinearMap_lpTop_iff_exists_invariantContent`: `L∞` of
  a left-invariant measure carries a left-invariant positive functional taking the value one at
  one exactly when the measurable sets carry a left-invariant finitely additive probability
  vanishing on null sets.

* `PositiveLinearMap.forall_apply_leftTranslation_eq_iff` and
  `PositiveLinearMap.forall_apply_leftTranslation_eq_iff_completion`: invariance of a functional
  under left translation is invariance of its content, on the measurable or on the
  null-measurable sets.

## References

* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Appendix G, Theorem G.3.1, for
  the correspondence between means on `L∞` and finitely additive probabilities.
* N. Dunford, J. T. Schwartz, *Linear Operators, Part I*, §IV.8, Theorem 16, for the dual of
  `L∞` as the space of bounded finitely additive set functions vanishing on null sets.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ENNReal Pointwise

namespace LinearMap

open MeasureTheory TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

open Classical in
/-- The real content `s ↦ m [1_s]` of a linear functional `m` on `L∞(μ)`, on the measurable sets.
Its value at a nonmeasurable set is zero. -/
def toAddContentLpTop (m : Lp ℝ ∞ μ →ₗ[ℝ] ℝ) : AddContent ℝ {s : Set α | MeasurableSet s} :=
  isSetRing_measurableSet.addContent_of_union
    (fun s => if hs : MeasurableSet s then m (linftyIndicator μ ℝ s hs) else 0)
    (by simp) fun {s t} hs ht hst => by
      rw [mem_ofPred_eq] at hs ht
      simp only [dite_eq_left (hs.union ht), dite_eq_left hs, dite_eq_left ht,
        linftyIndicator_union hs ht hst, map_add]

/-- On a measurable set `s`, the content of `m` is its value at the indicator of `s`. -/
@[simp 900] -- Prefer normalization at the whole space to expanding the content.
theorem toAddContentLpTop_apply (m : Lp ℝ ∞ μ →ₗ[ℝ] ℝ) {s : Set α} (hs : MeasurableSet s) :
    m.toAddContentLpTop s = m (linftyIndicator μ ℝ s hs) := by
  unfold toAddContentLpTop
  exact dite_eq_left hs

/-- The content of a functional on `L∞` is zero at nonmeasurable sets, by convention. -/
theorem toAddContentLpTop_of_not_measurableSet (m : Lp ℝ ∞ μ →ₗ[ℝ] ℝ) {s : Set α}
    (hs : ¬MeasurableSet s) : m.toAddContentLpTop s = 0 := by
  unfold toAddContentLpTop
  exact dite_eq_right hs

/-- The total mass of the content of `m` is its value at the constant one. -/
@[simp]
theorem toAddContentLpTop_univ (m : Lp ℝ ∞ μ →ₗ[ℝ] ℝ) : m.toAddContentLpTop univ = m 1 := by
  rw [toAddContentLpTop_apply m MeasurableSet.univ, linftyIndicator_univ]

/-- The content of a functional on `L∞(μ)` vanishes on `μ`-null sets. -/
theorem toAddContentLpTop_of_measure_eq_zero (m : Lp ℝ ∞ μ →ₗ[ℝ] ℝ) {s : Set α}
    (hs : MeasurableSet s) (h : μ s = 0) : m.toAddContentLpTop s = 0 := by
  rw [toAddContentLpTop_apply m hs, linftyIndicator_of_measure_eq_zero hs h, map_zero]

/-- Composing a functional on `L∞` of a left-invariant measure with left translation by `g`
translates its content by `g`. -/
theorem toAddContentLpTop_comp_leftTranslation {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {ν : Measure G} [ν.IsMulLeftInvariant] (m : Lp ℝ ∞ ν →ₗ[ℝ] ℝ) (g : G)
    {s : Set G} (hs : MeasurableSet s) :
    (m ∘ₗ (Lp.leftTranslation ν ∞ ℝ g).toLinearEquiv.toLinearMap).toAddContentLpTop s =
      m.toAddContentLpTop (g • s) := by
  simp [toAddContentLpTop_apply _ hs, toAddContentLpTop_apply _ (hs.const_smul g),
    Lp.leftTranslation_linftyIndicator]

end LinearMap

namespace PositiveLinearMap

open MeasureTheory TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The content of a positive functional is nonnegative. -/
theorem toAddContentLpTop_nonneg (M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ) (s : Set α) :
    0 ≤ M.toLinearMap.toAddContentLpTop s := by
  by_cases hs : MeasurableSet s
  · rw [LinearMap.toAddContentLpTop_apply _ hs]
    exact M.map_nonneg (linftyIndicator_nonneg hs)
  · exact (M.toLinearMap.toAddContentLpTop_of_not_measurableSet hs).ge

section ofAddContent

/-! ### Integration against a nonnegative content

A nonnegative real content `ν` on the measurable sets is integrated first on simple functions,
by `∑ c, c * ν {x | f x = c}` (`AddContent.integralSimple`), and then on all of `L∞` by uniform
approximation. Null annihilation makes the finite sums depend only on the `L∞` class. -/

variable (ν : AddContent ℝ {s : Set α | MeasurableSet s})

variable (μ) in
/-- The integral of essentially bounded functions against `ν`, extending
`AddContent.integralSimple` by continuity. It is meaningful when `ν` is nonnegative and vanishes
on `μ`-null sets. -/
private def integral : Lp ℝ ∞ μ →L[ℝ] ℝ :=
  (ν.integralSimple isSetRing_measurableSet fun _ hs => hs).extendOfNorm (SimpleFunc.toLpTop μ ℝ)

variable {ν}

variable (hν₀ : ∀ s, MeasurableSet s → 0 ≤ ν s) (hνμ : ∀ s, MeasurableSet s → μ s = 0 → ν s = 0)
include hν₀ hνμ

private theorem norm_integralSimple_le (g : SimpleFunc α ℝ) :
    ‖ν.integralSimple isSetRing_measurableSet (fun _ hs => hs) g‖ ≤
      ν univ * ‖SimpleFunc.toLpTop μ ℝ g‖ := by
  set C := ‖SimpleFunc.toLpTop μ ℝ g‖
  -- Truncating `g` at its essential supremum changes it only on a null set.
  set g' := g.map fun y => max (-C) (min C y)
  have hgg' : g =ᵐ[μ] g' := Lp.ae_eq_max_min_norm_top (SimpleFunc.coeFn_toLpTop g)
  have h x : |g' x| ≤ C := (TauCeti.abs_neg_sup_inf_le C (g x)).trans_eq (abs_norm _)
  rw [AddContent.integralSimple_congr_ae _ _ hνμ hgg', Real.norm_eq_abs, mul_comm]
  exact AddContent.abs_integralSimple_le _ _ hν₀ h

private theorem integral_toLpTop (g : SimpleFunc α ℝ) :
    integral μ ν (SimpleFunc.toLpTop μ ℝ g) =
      ν.integralSimple isSetRing_measurableSet (fun _ hs => hs) g :=
  -- Naming `f` fixes the scalar ring before the density of simple functions is checked.
  LinearMap.extendOfNorm_eq (f := ν.integralSimple isSetRing_measurableSet fun _ hs => hs)
    SimpleFunc.denseRange_toLpTop ⟨_, norm_integralSimple_le hν₀ hνμ⟩ g

private theorem norm_integral_apply_le (φ : Lp ℝ ∞ μ) : ‖integral μ ν φ‖ ≤ ν univ * ‖φ‖ :=
  LinearMap.norm_extendOfNorm_apply_le
    (f := ν.integralSimple isSetRing_measurableSet fun _ hs => hs) SimpleFunc.denseRange_toLpTop _
    (norm_integralSimple_le hν₀ hνμ) φ

private theorem integral_linftyIndicator {s : Set α} (hs : MeasurableSet s) :
    integral μ ν (linftyIndicator μ ℝ s hs) = ν s := by
  have := integral_toLpTop hν₀ hνμ
    (SimpleFunc.piecewise s hs (SimpleFunc.const α 1) (SimpleFunc.const α 0))
  rwa [AddContent.integralSimple_piecewise, one_mul, SimpleFunc.const_zero,
    SimpleFunc.toLpTop_piecewise_const_zero, one_smul] at this

/-- The integral against a nonnegative content vanishing on null sets is positive. -/
private theorem integral_nonneg {φ : Lp ℝ ∞ μ} (hφ : 0 ≤ φ) : 0 ≤ integral μ ν φ := by
  have h₁ : integral μ ν 1 = ν univ := by
    simpa using integral_linftyIndicator hν₀ hνμ MeasurableSet.univ
  refine LinearMapClass.apply_nonneg_of_abs_apply_le_mul_norm (integral μ ν) (fun ψ => ?_)
    (Lp.norm_norm_smul_one_sub_le_of_nonneg hφ)
  rw [h₁, ← Real.norm_eq_abs]
  exact norm_integral_apply_le hν₀ hνμ ψ

variable (ν) in
/-- Integration against a nonnegative real content `ν` on the measurable sets which vanishes on
`μ`-null sets, as a positive linear functional on `L∞(μ)`. It takes the value `ν s` at the class
of the indicator of a measurable set `s`. -/
def ofAddContentLpTop : Lp ℝ ∞ μ →ₚ[ℝ] ℝ :=
  mk₀ (integral μ ν).toLinearMap fun _ hφ => integral_nonneg hν₀ hνμ hφ

/-- The functional associated to a content takes the value `ν s` at the indicator of `s`. -/
@[simp]
theorem ofAddContentLpTop_linftyIndicator {s : Set α} (hs : MeasurableSet s) :
    ofAddContentLpTop ν hν₀ hνμ (linftyIndicator μ ℝ s hs) = ν s :=
  integral_linftyIndicator hν₀ hνμ hs

/-- The functional associated to a content takes its total mass at the constant one. -/
@[simp]
theorem ofAddContentLpTop_one : ofAddContentLpTop ν hν₀ hνμ 1 = ν univ := by
  simpa using ofAddContentLpTop_linftyIndicator hν₀ hνμ MeasurableSet.univ

/-- The content of the functional associated to `ν` is `ν`, on measurable sets. -/
@[simp]
theorem toAddContentLpTop_ofAddContentLpTop_apply {s : Set α} (hs : MeasurableSet s) :
    (ofAddContentLpTop ν hν₀ hνμ).toLinearMap.toAddContentLpTop s = ν s :=
  (LinearMap.toAddContentLpTop_apply _ hs).trans (ofAddContentLpTop_linftyIndicator hν₀ hνμ hs)

end ofAddContent

/-- A positive functional on `L∞(μ)` is the integral against its content. -/
@[simp]
theorem ofAddContentLpTop_toAddContentLpTop (M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ) :
    ofAddContentLpTop M.toLinearMap.toAddContentLpTop (fun s _ => M.toAddContentLpTop_nonneg s)
      (fun _ hs h => M.toLinearMap.toAddContentLpTop_of_measure_eq_zero hs h) = M :=
  ext_linftyIndicator fun s hs => by
    rw [ofAddContentLpTop_linftyIndicator, LinearMap.toAddContentLpTop_apply _ hs, coe_toLinearMap]

/-- Contents agreeing on measurable sets give the same functional on `L∞`: values of a content on
nonmeasurable sets play no role. -/
theorem ofAddContentLpTop_congr {ν ν' : AddContent ℝ {s : Set α | MeasurableSet s}}
    (hν₀ : ∀ s, MeasurableSet s → 0 ≤ ν s) (hνμ : ∀ s, MeasurableSet s → μ s = 0 → ν s = 0)
    (hν₀' : ∀ s, MeasurableSet s → 0 ≤ ν' s) (hνμ' : ∀ s, MeasurableSet s → μ s = 0 → ν' s = 0)
    (h : ∀ s, MeasurableSet s → ν s = ν' s) :
    ofAddContentLpTop ν hν₀ hνμ = ofAddContentLpTop ν' hν₀' hνμ' :=
  ext_linftyIndicator fun s hs => by
    rw [ofAddContentLpTop_linftyIndicator, ofAddContentLpTop_linftyIndicator, h s hs]

variable (μ) in
/-- Positive linear functionals on `L∞(μ)` correspond to nonnegative real contents on the
measurable sets that vanish on `μ`-null sets and, by the convention of
`LinearMap.toAddContentLpTop`, on nonmeasurable sets. The forward map evaluates at indicators;
the inverse is `PositiveLinearMap.ofAddContentLpTop`. -/
def addContentLpTopEquiv :
    (Lp ℝ ∞ μ →ₚ[ℝ] ℝ) ≃ {ν : AddContent ℝ {s : Set α | MeasurableSet s} //
      (∀ s, 0 ≤ ν s) ∧ (∀ s, MeasurableSet s → μ s = 0 → ν s = 0) ∧
        ∀ s, ¬MeasurableSet s → ν s = 0} where
  toFun M := ⟨M.toLinearMap.toAddContentLpTop, M.toAddContentLpTop_nonneg,
    fun _ hs h => M.toLinearMap.toAddContentLpTop_of_measure_eq_zero hs h,
    fun _ hs => M.toLinearMap.toAddContentLpTop_of_not_measurableSet hs⟩
  invFun ν := ofAddContentLpTop ν.val (fun s _ => ν.property.1 s) ν.property.2.1
  left_inv := ofAddContentLpTop_toAddContentLpTop
  right_inv ν := by
    ext s
    by_cases hs : MeasurableSet s
    · exact toAddContentLpTop_ofAddContentLpTop_apply _ _ hs
    · rw [LinearMap.toAddContentLpTop_of_not_measurableSet _ hs, ν.property.2.2 s hs]

/-- The content of `M` under `addContentLpTopEquiv` is `M.toLinearMap.toAddContentLpTop`. -/
@[simp]
theorem coe_addContentLpTopEquiv_apply (M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ) :
    (addContentLpTopEquiv μ M : AddContent ℝ {s : Set α | MeasurableSet s}) =
      M.toLinearMap.toAddContentLpTop :=
  (rfl)

/-- The content of a sum of positive functionals on `L∞(μ)` is their pointwise content sum. -/
@[simp↓] -- Distribute before rewriting the underlying content.
theorem addContentLpTopEquiv_add_apply (M N : Lp ℝ ∞ μ →ₚ[ℝ] ℝ) (s : Set α) :
    (addContentLpTopEquiv μ (M + N)).val s =
      (addContentLpTopEquiv μ M).val s + (addContentLpTopEquiv μ N).val s := by
  by_cases hs : MeasurableSet s
  · simp only [coe_addContentLpTopEquiv_apply, LinearMap.toAddContentLpTop_apply _ hs,
      coe_toLinearMap, _root_.add_apply]
  · simp only [coe_addContentLpTopEquiv_apply,
      LinearMap.toAddContentLpTop_of_not_measurableSet _ hs, add_zero]

/-- The functional of a content under `addContentLpTopEquiv` is `ofAddContentLpTop`. -/
@[simp]
theorem addContentLpTopEquiv_symm_apply
    (ν : {ν : AddContent ℝ {s : Set α | MeasurableSet s} //
      (∀ s, 0 ≤ ν s) ∧ (∀ s, MeasurableSet s → μ s = 0 → ν s = 0) ∧
        ∀ s, ¬MeasurableSet s → ν s = 0}) :
    (addContentLpTopEquiv μ).symm ν = ofAddContentLpTop ν.val
        (fun s _ => ν.property.1 s) ν.property.2.1 :=
  (rfl)

/-- `addContentLpTopEquiv` is an order isomorphism: one positive functional lies below another
on the nonnegative cone of `L∞(μ)` exactly when its content lies below the other content on
every set. -/
theorem le_iff_addContentLpTopEquiv_le (M M' : Lp ℝ ∞ μ →ₚ[ℝ] ℝ) :
    (∀ φ : Lp ℝ ∞ μ, 0 ≤ φ → M φ ≤ M' φ) ↔
      ∀ s, (addContentLpTopEquiv μ M).val s ≤ (addContentLpTopEquiv μ M').val s := by
  simp only [coe_addContentLpTopEquiv_apply]
  refine ⟨fun h s => ?_, fun h φ hφ => ?_⟩
  · by_cases hs : MeasurableSet s
    · simpa [LinearMap.toAddContentLpTop_apply _ hs] using h _ (linftyIndicator_nonneg hs)
    · simp [LinearMap.toAddContentLpTop_of_not_measurableSet _ hs]
  · -- The difference `M' - M` is integration against its content, which is nonnegative.
    set D := M'.toLinearMap - M.toLinearMap
    have hD s (hs : MeasurableSet s) :
        D.toAddContentLpTop s = M'.toLinearMap.toAddContentLpTop s -
          M.toLinearMap.toAddContentLpTop s := by
      simp [D, LinearMap.toAddContentLpTop_apply _ hs]
    have hD₀ s (hs : MeasurableSet s) : 0 ≤ D.toAddContentLpTop s := by
      rw [hD s hs, sub_nonneg]
      exact h s
    have hDμ s (hs : MeasurableSet s) (h0 : μ s = 0) : D.toAddContentLpTop s = 0 :=
      D.toAddContentLpTop_of_measure_eq_zero hs h0
    have hP : (ofAddContentLpTop D.toAddContentLpTop hD₀ hDμ).toLinearMap = D :=
      LinearMap.ext_linftyIndicator (PositiveLinearMap.continuous_lpTop _)
        (M'.continuous_lpTop.sub M.continuous_lpTop) fun s hs => by
          rw [coe_toLinearMap, ofAddContentLpTop_linftyIndicator,
            LinearMap.toAddContentLpTop_apply _ hs]
    have := (ofAddContentLpTop D.toAddContentLpTop hD₀ hDμ).map_nonneg hφ
    rw [← coe_toLinearMap, hP] at this
    simpa [D, sub_nonneg] using this

/-! ### Contents on the null-measurable sets

A content on the measurable sets vanishing on `μ`-null sets extends uniquely to the
`μ`-null-measurable sets (`MeasureTheory.AddContent.completion`), so the correspondence holds
equally for the measurable sets of the completion of `μ`. -/

variable (μ) in
/-- Positive linear functionals on `L∞(μ)` correspond to nonnegative real contents on the
`μ`-null-measurable sets that vanish on `μ`-null sets and, by convention, on sets that are not
null-measurable. The forward map extends the content `LinearMap.toAddContentLpTop` of a functional
to the null-measurable sets; the inverse integrates against the restriction of a content to the
measurable sets. -/
def addContentLpTopCompletionEquiv :
    (Lp ℝ ∞ μ →ₚ[ℝ] ℝ) ≃ {ν : AddContent ℝ {s : Set α | NullMeasurableSet s μ} //
      (∀ s, 0 ≤ ν s) ∧ (∀ s, μ s = 0 → ν s = 0) ∧ ∀ s, ¬NullMeasurableSet s μ → ν s = 0} where
  toFun M := ⟨M.toLinearMap.toAddContentLpTop.completion μ
      (fun _ hs h => M.toLinearMap.toAddContentLpTop_of_measure_eq_zero hs h),
    AddContent.completion_nonneg _ (fun s _ => M.toAddContentLpTop_nonneg s),
    fun _ => AddContent.completion_of_measure_eq_zero _,
    fun _ => AddContent.completion_of_not_nullMeasurableSet _⟩
  invFun ν := ofAddContentLpTop (ν.val.map id fun _ hu => MeasurableSet.nullMeasurableSet hu)
    (fun s _ => by simpa using ν.property.1 s) fun s _ h => by simpa using ν.property.2.1 s h
  left_inv M := ext_linftyIndicator fun s hs => by simp [hs]
  right_inv ν := Subtype.ext <| AddContent.completion_eq _ ν.property.2.1 (fun u hu => by
    rw [toAddContentLpTop_ofAddContentLpTop_apply _ _ hu, AddContent.map_apply, preimage_id])
    ν.property.2.2

/-- The content of `M` under `addContentLpTopCompletionEquiv` extends its content on the
measurable sets. -/
@[simp]
theorem coe_addContentLpTopCompletionEquiv_apply (M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ) :
    (addContentLpTopCompletionEquiv μ M : AddContent ℝ {s : Set α | NullMeasurableSet s μ}) =
      M.toLinearMap.toAddContentLpTop.completion μ
        (fun _ hs h => M.toLinearMap.toAddContentLpTop_of_measure_eq_zero hs h) :=
  (rfl)

/-- If `φ` represents the indicator of `s` in `L∞(μ)`, the completed content of `s` is `M φ`.
The existence of this class implies that `s` is null-measurable. -/
theorem addContentLpTopCompletionEquiv_apply_of_ae_eq_indicator (M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ)
    {s : Set α} {φ : Lp ℝ ∞ μ} (hφ : φ =ᵐ[μ] s.indicator (1 : α → ℝ)) :
    (addContentLpTopCompletionEquiv μ M).val s = M φ := by
  have hs : NullMeasurableSet s μ :=
    (aemeasurable_indicator_const_iff (1 : ℝ)).1 ((Lp.memLp φ).aemeasurable.congr hφ)
  have ht : MeasurableSet (toMeasurable μ s) := measurableSet_toMeasurable μ s
  have hind : (toMeasurable μ s).indicator (1 : α → ℝ) =ᵐ[μ] s.indicator (1 : α → ℝ) :=
    (Filter.indicator_const_eventuallyEq one_ne_zero).2 hs.toMeasurable_ae_eq
  have hclass : linftyIndicator μ ℝ (toMeasurable μ s) ht = φ :=
    Lp.ext ((coeFn_linftyIndicator ht).trans (hind.trans hφ.symm))
  rw [coe_addContentLpTopCompletionEquiv_apply,
    AddContent.completion_apply_of_nullMeasurableSet _ hs, LinearMap.toAddContentLpTop_apply _ ht,
    coe_toLinearMap, hclass]

/-- On a null-measurable set, the completed content of `M` is its value on the class of the
set's indicator function. -/
-- Not a simp lemma: expanding to `MemLp.toLp` would obscure the simpler evaluation rules on
-- measurable sets and on null sets.
theorem addContentLpTopCompletionEquiv_apply (M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ)
    {s : Set α} (hs : NullMeasurableSet s μ) :
    (addContentLpTopCompletionEquiv μ M).val s =
      M (((memLp_top_const (1 : ℝ)).indicator hs).toLp (s.indicator (1 : α → ℝ))) := by
  exact M.addContentLpTopCompletionEquiv_apply_of_ae_eq_indicator
    ((memLp_top_const (1 : ℝ)).indicator hs).coeFn_toLp

/-- The completed content of a sum of positive functionals on `L∞(μ)` is their pointwise
completed content sum. -/
@[simp↓] -- Distribute before rewriting the underlying content.
theorem addContentLpTopCompletionEquiv_add_apply (M N : Lp ℝ ∞ μ →ₚ[ℝ] ℝ) (s : Set α) :
    (addContentLpTopCompletionEquiv μ (M + N)).val s =
      (addContentLpTopCompletionEquiv μ M).val s +
        (addContentLpTopCompletionEquiv μ N).val s := by
  by_cases hs : NullMeasurableSet s μ
  · simp only [addContentLpTopCompletionEquiv_apply _ hs, _root_.add_apply]
  · simp only [coe_addContentLpTopCompletionEquiv_apply,
      AddContent.completion_of_not_nullMeasurableSet _ hs, add_zero]

/-- The functional of a content under `addContentLpTopCompletionEquiv` integrates against its
restriction to the measurable sets. -/
@[simp]
theorem addContentLpTopCompletionEquiv_symm_apply
    (ν : {ν : AddContent ℝ {s : Set α | NullMeasurableSet s μ} //
      (∀ s, 0 ≤ ν s) ∧ (∀ s, μ s = 0 → ν s = 0) ∧ ∀ s, ¬NullMeasurableSet s μ → ν s = 0}) :
    (addContentLpTopCompletionEquiv μ).symm ν =
      ofAddContentLpTop (ν.val.map id fun _ hu => MeasurableSet.nullMeasurableSet hu)
        (fun s _ => by simpa using ν.property.1 s) fun s _ h => by simpa using ν.property.2.1 s h :=
  (rfl)

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {ν : Measure G}
  [ν.IsMulLeftInvariant]

/-- A positive functional on `L∞` of a left-invariant measure is invariant under left translation
exactly when its content is invariant under left translation of measurable sets. -/
theorem forall_apply_leftTranslation_eq_iff (M : Lp ℝ ∞ ν →ₚ[ℝ] ℝ) :
    (∀ (g : G) φ, M (Lp.leftTranslation ν ∞ ℝ g φ) = M φ) ↔
      ∀ (g : G) s, MeasurableSet s →
        M.toLinearMap.toAddContentLpTop (g • s) = M.toLinearMap.toAddContentLpTop s := by
  refine ⟨fun h g s hs => ?_, fun h g => ?_⟩
  · have hM : M.toLinearMap ∘ₗ (Lp.leftTranslation ν ∞ ℝ g).toLinearEquiv.toLinearMap =
        M.toLinearMap := LinearMap.ext fun φ => by simpa using h g φ
    rw [← LinearMap.toAddContentLpTop_comp_leftTranslation _ g hs, hM]
  · -- Both `M ∘ L_g` and `M` are continuous and have the same content.
    have := LinearMap.ext_linftyIndicator
      (f := M.toLinearMap ∘ₗ (Lp.leftTranslation ν ∞ ℝ g).toLinearEquiv.toLinearMap)
      (g := M.toLinearMap)
      (M.continuous_lpTop.comp (Lp.leftTranslation ν ∞ ℝ g).continuous) M.continuous_lpTop
      fun s hs => by
        rw [← LinearMap.toAddContentLpTop_apply _ hs, ← LinearMap.toAddContentLpTop_apply _ hs,
          LinearMap.toAddContentLpTop_comp_leftTranslation _ g hs, h g s hs]
    exact fun φ => LinearMap.congr_fun this φ

/-- A positive functional on `L∞` of a left-invariant measure is invariant under left translation
exactly when its content on the null-measurable sets is invariant under left translation. -/
theorem forall_apply_leftTranslation_eq_iff_completion (M : Lp ℝ ∞ ν →ₚ[ℝ] ℝ) :
    (∀ (g : G) φ, M (Lp.leftTranslation ν ∞ ℝ g φ) = M φ) ↔
      ∀ (g : G) s, (addContentLpTopCompletionEquiv ν M).val (g • s) =
        (addContentLpTopCompletionEquiv ν M).val s := by
  simp only [coe_addContentLpTopCompletionEquiv_apply, AddContent.forall_completion_smul_eq_iff,
    forall_apply_leftTranslation_eq_iff]

end Group

end PositiveLinearMap

namespace MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
  [μ.IsMulLeftInvariant]

/-- **Invariant means on `L∞` and invariant finitely additive probabilities.** For a
left-invariant measure `μ` on a group, `L∞(μ)` carries a positive linear functional taking the
value one at one and invariant under left translation exactly when the measurable sets carry a
finitely additive probability which vanishes on `μ`-null sets and is invariant under left
translation. -/
theorem exists_invariant_positiveLinearMap_lpTop_iff_exists_invariantContent :
    (∃ M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ, M 1 = 1 ∧
      ∀ g φ, M (Lp.leftTranslation μ ∞ ℝ g φ) = M φ) ↔
    ∃ ν : AddContent ℝ≥0∞ {s : Set G | MeasurableSet s}, ν univ = 1 ∧
      (∀ s, MeasurableSet s → μ s = 0 → ν s = 0) ∧
      ∀ (g : G) (s : Set G), MeasurableSet s → ν (g • s) = ν s := by
  constructor
  · rintro ⟨M, h1, hM⟩
    refine ⟨M.toLinearMap.toAddContentLpTop.ofReal fun s _ => M.toAddContentLpTop_nonneg s,
      by simp [h1], fun s hs hμs => ?_, fun g s hs => ?_⟩
    · simp [LinearMap.toAddContentLpTop_of_measure_eq_zero _ hs hμs]
    · rw [AddContent.ofReal_apply, AddContent.ofReal_apply,
        (PositiveLinearMap.forall_apply_leftTranslation_eq_iff M).1 hM g s hs]
  · rintro ⟨ν, h1, hnull, hν⟩
    -- `ν` is finite on measurable sets, so it is the extension of a real content.
    have hfin : ∀ s ∈ {s : Set G | MeasurableSet s}, ν s ≠ ∞ := fun s hs =>
      ne_top_of_le_ne_top (h1 ▸ ENNReal.one_ne_top) (addContent_mono
        isSetRing_measurableSet.isSetSemiring hs MeasurableSet.univ (subset_univ s))
    set ν' := ν.toReal hfin
    have hν₀ : ∀ s, MeasurableSet s → 0 ≤ ν' s := fun s _ => AddContent.toReal_nonneg _ _ s
    have hνμ : ∀ s, MeasurableSet s → μ s = 0 → ν' s = 0 := fun s hs hμs => by
      simp [ν', AddContent.toReal_apply, hnull s hs hμs]
    refine ⟨PositiveLinearMap.ofAddContentLpTop ν' hν₀ hνμ,
      by simp [ν', AddContent.toReal_apply, h1], ?_⟩
    refine (PositiveLinearMap.forall_apply_leftTranslation_eq_iff _).2 fun g s hs => ?_
    simp [hs, hs.const_smul g, ν', AddContent.toReal_apply, hν g s hs]

end MeasureTheory
