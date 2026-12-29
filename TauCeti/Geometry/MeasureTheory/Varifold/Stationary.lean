/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Convergence
public import TauCeti.Geometry.MeasureTheory.Varifold.Euclidean
public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Algebra.Order.Module.Field
import TauCeti.Analysis.Distribution.TestFunction.SmoothDensity
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Stationary varifolds and the total first variation in a Euclidean space

Let `E` be a finite-dimensional real inner product space, `W ⊆ E` open and `V` a `k`-varifold on
`W`, a Radon measure on `W × G(E, k)`, with first variation `δV` (`Euclidean.firstVariation`).

* `V` is **stationary** in `W` when `δV(X) = 0` for every `C¹` vector field `X` with compact
  support in `W` (`Euclidean.IsStationary`).
* `V` has **locally bounded first variation** in `W` when for each compact `K ⊆ W` there is `C`
  with `|δV(X)| ≤ C` for every such `X` supported in `K` with `|X| ≤ 1`
  (`Euclidean.HasLocallyBoundedFirstVariation`).
* The **total first variation** of a set `U` is
  `‖δV‖(U) = sup {δV(X) : X of class C¹ with compact support in U ∩ W, |X| ≤ 1} ∈ [0, ∞]`
  (`Euclidean.firstVariationMass`). It is defined for every varifold.

The definitions accept any measure `V`. When `V` is not finite on compact sets, `δV` is `0` by
convention, so `V` is then trivially stationary.

These are Simon, *Lectures on Geometric Measure Theory*, 39.3, in Euclidean space. The
identification of `‖δV‖` with the total variation measure of the extension of `δV` to continuous
vector fields, through the Riesz representation for vector fields, is in
`TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure`.

## Main results

* `Euclidean.abs_firstVariation_le_mul_firstVariationMass`: `|δV(X)| ≤ c ‖δV‖(U)` when
  `‖δV‖(U) < ∞` and `X` is supported in `U` with `|X| ≤ c`.
* `Euclidean.isStationary_iff_firstVariationMass_eq_zero`: `V` is stationary in `W` if and only if
  `‖δV‖(W) = 0`.
* `Euclidean.hasLocallyBoundedFirstVariation_iff`: `V` has locally bounded first variation if and
  only if `‖δV‖(U) < ∞` for every open `U` with compact closure in `W`.
* `Euclidean.firstVariationMass_add_le`, `Euclidean.firstVariationMass_smul`:
  `‖δ(V + V')‖ ≤ ‖δV‖ + ‖δV'‖` and `‖δ(cV)‖ = c ‖δV‖`.
* `Euclidean.firstVariationMass_le_liminf`: lower semicontinuity of `‖δV‖(U)` under varifold
  convergence (Simon, 40.7(1)), and its consequences
  `Euclidean.hasLocallyBoundedFirstVariation_of_varifoldTendsto` and
  `Euclidean.IsStationary.of_varifoldTendsto`: limits of stationary varifolds are stationary.
* `Euclidean.weight_le_liminf_of_varifoldTendsto`: lower semicontinuity of `‖V‖(U)` on open sets
  under varifold convergence.
* `Euclidean.limsup_weight_le_of_varifoldTendsto`: upper semicontinuity of `‖V‖(K)` on compact
  sets `K ⊆ W` under varifold convergence, and its consequence
  `Euclidean.firstVariationMass_ball_le_of_varifoldTendsto`: a bound `‖δV_j‖ ≤ Λ ‖V_j‖` on the
  balls inside a ball `B ⊆ W` gives `‖δV‖(B) ≤ Λ ‖V‖(B)` for the limit.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Section 4.
* L. Simon, *Lectures on Geometric Measure Theory*, §39 and §40.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions Topology NNReal ENNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E}
  {V V₁ V₂ : Measure (W × grassmannian ℝ E k)} {U U' : Set E}

/-- A varifold `V` on an open set `W` of a Euclidean space is **stationary** in `W` when its first
variation `δV(X)` vanishes for every `C¹` vector field `X` with compact support in `W` (Simon,
*Lectures on Geometric Measure Theory*, 39.3). If `V` is not finite on compact sets, then `δV` is
`0` by convention, so `V` is trivially stationary (`isStationary_of_not_isFiniteMeasureOnCompacts`).
-/
def IsStationary (V : Measure (W × grassmannian ℝ E k)) : Prop :=
  firstVariation V = 0

/-- A varifold `V` on an open set `W` of a Euclidean space has **locally bounded first variation**
in `W` when for each compact `K ⊆ W` there is `C` with `|δV(X)| ≤ C` for every `C¹` vector field
`X` supported in `K` with `|X| ≤ 1` pointwise (Simon, *Lectures on Geometric Measure Theory*,
39.3). If `V` is not finite on compact sets, then `δV` is `0` by convention, so this holds
trivially. -/
def HasLocallyBoundedFirstVariation (V : Measure (W × grassmannian ℝ E k)) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ W → ∃ C : ℝ, ∀ X : 𝓓^{1}(W, E), tsupport X ⊆ K →
    (∀ x, ‖X x‖ ≤ 1) → |firstVariation V X| ≤ C

/-- The **total first variation** `‖δV‖(U) = sup {δV(X) : X ∈ C¹_c(U ∩ W), |X| ≤ 1}` of a set `U`,
in `[0, ∞]`. It is defined for every varifold. By Simon 39.3 it agrees on open sets with the
total variation measure of `δV` when `V` has locally bounded first variation
(`Euclidean.firstVariationMeasure_preimage_coe`). -/
def firstVariationMass (V : Measure (W × grassmannian ℝ E k)) (U : Set E) : ℝ≥0∞ :=
  ⨆ (X : 𝓓^{1}(W, E)) (_ : tsupport X ⊆ U) (_ : ∀ x, ‖X x‖ ≤ 1),
    ENNReal.ofReal (firstVariation V X)

/-- Unfolding lemma for `Euclidean.IsStationary`. -/
theorem isStationary_iff : IsStationary V ↔ ∀ X : 𝓓^{1}(W, E), firstVariation V X = 0 :=
  (ContinuousLinearMap.ext_iff)

/-- Stationarity is equivalent to vanishing of the first variation on smooth compactly supported
test fields. The inclusion `monoCLM` regards each smooth field as a `C¹` field. -/
theorem isStationary_iff_forall_smooth_test :
    IsStationary V ↔ ∀ X : 𝓓(W, E), firstVariation V (TestFunction.monoCLM ℝ X) = 0 := by
  rw [isStationary_iff]
  refine ⟨fun h X ↦ h _, fun h X ↦ ?_⟩
  have hzero := Distribution.eq_zero_of_forall_monoCLM_apply_eq_zero (firstVariation V) le_top h
  rw [hzero, zero_apply]

/-- Unfolding lemma for `Euclidean.firstVariationMass`. -/
theorem firstVariationMass_def (V : Measure (W × grassmannian ℝ E k)) (U : Set E) :
    firstVariationMass V U = ⨆ (X : 𝓓^{1}(W, E)) (_ : tsupport X ⊆ U) (_ : ∀ x, ‖X x‖ ≤ 1),
      ENNReal.ofReal (firstVariation V X) :=
  (rfl)

/-- Unfolding lemma for `Euclidean.HasLocallyBoundedFirstVariation`. -/
theorem hasLocallyBoundedFirstVariation_def :
    HasLocallyBoundedFirstVariation V ↔ ∀ K : Set E, IsCompact K → K ⊆ W → ∃ C : ℝ,
      ∀ X : 𝓓^{1}(W, E), tsupport X ⊆ K → (∀ x, ‖X x‖ ≤ 1) → |firstVariation V X| ≤ C :=
  Iff.rfl

/-- Every admissible vector field bounds the total first variation from below. -/
theorem ofReal_firstVariation_le_firstVariationMass {X : 𝓓^{1}(W, E)} (hXU : tsupport X ⊆ U)
    (hX : ∀ x, ‖X x‖ ≤ 1) : ENNReal.ofReal (firstVariation V X) ≤ firstVariationMass V U :=
  le_iSup₂_of_le X hXU (le_iSup_of_le hX le_rfl)

/-- The total first variation is bounded by `a` if and only if every admissible vector field `X`
has `δV(X) ≤ a`. -/
theorem firstVariationMass_le_iff {a : ℝ≥0∞} :
    firstVariationMass V U ≤ a ↔ ∀ X : 𝓓^{1}(W, E), tsupport X ⊆ U → (∀ x, ‖X x‖ ≤ 1) →
      ENNReal.ofReal (firstVariation V X) ≤ a := by
  simp only [firstVariationMass_def, iSup_le_iff]

/-- The total first variation is monotone in the set. -/
@[gcongr]
theorem firstVariationMass_mono (h : U ⊆ U') : firstVariationMass V U ≤ firstVariationMass V U' :=
  firstVariationMass_le_iff.2 fun _ hXU hX ↦
    ofReal_firstVariation_le_firstVariationMass (hXU.trans h) hX

/-- The total first variation of a set `U` only sees `U ∩ W`. -/
theorem firstVariationMass_inter_opens (V : Measure (W × grassmannian ℝ E k)) (U : Set E) :
    firstVariationMass V (U ∩ W) = firstVariationMass V U :=
  le_antisymm (firstVariationMass_mono inter_subset_left) <|
    firstVariationMass_le_iff.2 fun X hXU hX ↦
      ofReal_firstVariation_le_firstVariationMass (subset_inter hXU X.tsupport_subset) hX

/-- The total first variation of the empty set is `0`. -/
@[simp]
theorem firstVariationMass_empty (V : Measure (W × grassmannian ℝ E k)) :
    firstVariationMass V ∅ = 0 := by
  refine nonpos_iff_eq_zero.1 (firstVariationMass_le_iff.2 fun X hX _ ↦ ?_)
  have hX0 : X = 0 := by
    ext x
    exact image_eq_zero_of_notMem_tsupport fun hx ↦ hX hx
  simp [hX0]

/-- **The bound by the total first variation.** If `‖δV‖(U) < ∞`, `X` is supported in `U` and
`|X| ≤ c`, then `|δV(X)| ≤ c ‖δV‖(U)`. -/
theorem abs_firstVariation_le_mul_firstVariationMass (hU : firstVariationMass V U ≠ ∞)
    {X : 𝓓^{1}(W, E)} (hXU : tsupport X ⊆ U) {c : ℝ} (hX : ∀ x, ‖X x‖ ≤ c) :
    |firstVariation V X| ≤ c * (firstVariationMass V U).toReal := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hX 0)
  rcases hc.eq_or_lt with rfl | hc
  · have hX0 : X = 0 := by
      ext x
      exact norm_le_zero_iff.1 (hX x)
    simp [hX0]
  -- Test with the two multiples `± c⁻¹ X`, of norm at most one.
  rw [mul_comm]
  refine (firstVariation V : 𝓓^{1}(W, E) →ₗ[ℝ] ℝ).abs_apply_le_mul_of_forall_smul_le hc
    fun s hs ↦ (ENNReal.ofReal_le_iff_le_toReal hU).1
      (ofReal_firstVariation_le_firstVariationMass ?_ fun x ↦ ?_)
  · rw [FunLike.coe_smul]
    exact (tsupport_smul_subset_right _ _).trans hXU
  · rw [smul_apply, norm_smul, Real.norm_eq_abs, hs]
    exact (inv_mul_le_one₀ hc).2 (hX x)

/-- If `‖δV‖(U) = 0`, then `δV(X) = 0` for every `X` supported in `U`: `V` is stationary in `U`. -/
theorem firstVariation_eq_zero_of_firstVariationMass_eq_zero (hU : firstVariationMass V U = 0)
    {X : 𝓓^{1}(W, E)} (hXU : tsupport X ⊆ U) : firstVariation V X = 0 := by
  obtain ⟨c, hc⟩ := (map_continuous X).bounded_above_of_compact_support X.hasCompactSupport
  have := abs_firstVariation_le_mul_firstVariationMass (hU ▸ ENNReal.zero_ne_top) hXU hc
  rw [hU, ENNReal.toReal_zero, mul_zero] at this
  exact abs_nonpos_iff.1 this

/-- **Stationarity is the vanishing of the total first variation.** -/
theorem isStationary_iff_firstVariationMass_eq_zero :
    IsStationary V ↔ firstVariationMass V W = 0 := by
  refine ⟨fun h ↦ nonpos_iff_eq_zero.1 (firstVariationMass_le_iff.2 fun X _ _ ↦ ?_), fun h ↦ ?_⟩
  · simp [isStationary_iff.1 h X]
  exact isStationary_iff.2 fun X ↦
    firstVariation_eq_zero_of_firstVariationMass_eq_zero h X.tsupport_subset

/-- A stationary varifold has total first variation `0` on every set. -/
theorem IsStationary.firstVariationMass_eq_zero (h : IsStationary V) (U : Set E) :
    firstVariationMass V U = 0 :=
  nonpos_iff_eq_zero.1 <| (firstVariationMass_inter_opens V U).symm.trans_le
    (firstVariationMass_mono inter_subset_right) |>.trans_eq
      (isStationary_iff_firstVariationMass_eq_zero.1 h)

/-- **Local boundedness through the total first variation.** A varifold has locally bounded first
variation in `W` if and only if `‖δV‖(U) < ∞` for every open `U` with compact closure in `W`. -/
theorem hasLocallyBoundedFirstVariation_iff :
    HasLocallyBoundedFirstVariation V ↔ ∀ U : Set E, IsOpen U → IsCompact (closure U) →
      closure U ⊆ W → firstVariationMass V U ≠ ∞ := by
  refine ⟨fun h U _ hUc hUW ↦ ?_, fun h K hK hKW ↦ ?_⟩
  · obtain ⟨C, hC⟩ := h _ hUc hUW
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
      (firstVariationMass_le_iff.2 fun X hXU hX ↦ ENNReal.ofReal_le_ofReal ?_)
    exact (le_abs_self _).trans (hC X (hXU.trans subset_closure) hX)
  · obtain ⟨U, hU, hKU, hUW, hUc⟩ :=
      exists_open_between_and_isCompact_closure hK W.isOpen hKW
    exact ⟨(firstVariationMass V U).toReal, fun X hXK hX ↦ by
      simpa using abs_firstVariation_le_mul_firstVariationMass (h U hU hUc hUW)
        (hXK.trans hKU) hX⟩

/-- A stationary varifold has locally bounded first variation. -/
theorem IsStationary.hasLocallyBoundedFirstVariation (h : IsStationary V) :
    HasLocallyBoundedFirstVariation V :=
  fun _ _ _ ↦ ⟨0, fun X _ _ ↦ by simp [isStationary_iff.1 h X]⟩

/-- A measure that is not finite on compact sets has first variation `0` by convention, so it is
stationary. -/
theorem isStationary_of_not_isFiniteMeasureOnCompacts (hV : ¬IsFiniteMeasureOnCompacts V) :
    IsStationary V :=
  firstVariation_of_not_isFiniteMeasureOnCompacts hV

/-- **Subadditivity in the varifold.** `‖δ(V₁ + V₂)‖(U) ≤ ‖δV₁‖(U) + ‖δV₂‖(U)`. -/
theorem firstVariationMass_add_le (U : Set E) :
    firstVariationMass (V₁ + V₂) U ≤ firstVariationMass V₁ U + firstVariationMass V₂ U := by
  by_cases h : IsFiniteMeasureOnCompacts (V₁ + V₂)
  · obtain ⟨_, _⟩ := isFiniteMeasureOnCompacts_add_iff.1 h
    refine firstVariationMass_le_iff.2 fun X hXU hX ↦ ?_
    rw [firstVariation_add_measure, add_apply]
    exact ENNReal.ofReal_add_le.trans (add_le_add
      (ofReal_firstVariation_le_firstVariationMass hXU hX)
      (ofReal_firstVariation_le_firstVariationMass hXU hX))
  · simp [(isStationary_of_not_isFiniteMeasureOnCompacts h).firstVariationMass_eq_zero U]

/-- **Homogeneity in the varifold.** `‖δ(cV)‖(U) = c ‖δV‖(U)` for `c ≥ 0`. -/
theorem firstVariationMass_smul (c : ℝ≥0) (V : Measure (W × grassmannian ℝ E k)) (U : Set E) :
    firstVariationMass (c • V) U = c * firstVariationMass V U := by
  simp only [firstVariationMass_def, firstVariation_smul_measure, smul_apply,
    smul_eq_mul, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.mul_iSup]

/-- For `c ≠ 0`, `cV` has locally bounded first variation if and only if `V` does. -/
theorem hasLocallyBoundedFirstVariation_smul_iff {c : ℝ≥0} (hc : c ≠ 0) :
    HasLocallyBoundedFirstVariation (c • V) ↔ HasLocallyBoundedFirstVariation V := by
  simp only [hasLocallyBoundedFirstVariation_iff, firstVariationMass_smul, ne_eq,
    ENNReal.mul_eq_top, ENNReal.coe_ne_top, false_and, ENNReal.coe_eq_zero, hc, not_false_eq_true,
    true_and, or_false]

/-- The first variation of a field supported in a set of zero weight is `0`. -/
theorem firstVariation_eq_zero_of_weight_eq_zero {X : 𝓓^{1}(W, E)} (hXU : tsupport X ⊆ U)
    (h : weight V U = 0) : firstVariation V X = 0 := by
  by_cases hV : IsFiniteMeasureOnCompacts V
  swap
  · simp [firstVariation_of_not_isFiniteMeasureOnCompacts hV]
  rw [firstVariation_apply]
  refine integral_eq_zero_of_ae ?_
  rw [← measure_toMeasurable, weight_apply (measurableSet_toMeasurable _ _)] at h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with p hp
  exact tangentialDivergence_eq_zero_of_notMem_tsupport
    (fun hx ↦ hp (subset_toMeasurable _ _ (hXU hx))) _

/-- The total first variation of a set of zero weight is `0`. -/
theorem firstVariationMass_eq_zero_of_weight_eq_zero (h : weight V U = 0) :
    firstVariationMass V U = 0 :=
  nonpos_iff_eq_zero.1 <| firstVariationMass_le_iff.2 fun X hXU _ ↦ by
    rw [firstVariation_eq_zero_of_weight_eq_zero hXU h, ENNReal.ofReal_zero]

/-- **Lower semicontinuity of the total first variation** (Simon, *Lectures on Geometric Measure
Theory*, 40.7(1)). If `V_j → V` as varifolds, then `‖δV‖(U) ≤ lim inf_j ‖δV_j‖(U)` for every
set `U`. -/
theorem firstVariationMass_le_liminf {V : ℕ → Measure (W × grassmannian ℝ E k)}
    {V₀ : Measure (W × grassmannian ℝ E k)} [∀ j, IsFiniteMeasureOnCompacts (V j)]
    (h : TauCeti.VarifoldTendsto V V₀) (U : Set E) :
    firstVariationMass V₀ U ≤ liminf (fun j ↦ firstVariationMass (V j) U) atTop := by
  by_cases hV₀ : IsFiniteMeasureOnCompacts V₀
  swap
  · simp [(isStationary_of_not_isFiniteMeasureOnCompacts hV₀).firstVariationMass_eq_zero U]
  refine firstVariationMass_le_iff.2 fun X hXU hX ↦ ?_
  have hlim : Tendsto (fun j ↦ ENNReal.ofReal (firstVariation (V j) X)) atTop
      (𝓝 (ENNReal.ofReal (firstVariation V₀ X))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_firstVariation (TauCeti.varifoldTendsto_iff.1 h) X)
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun j ↦
    ofReal_firstVariation_le_firstVariationMass hXU hX)

/-- **Local bounds pass to varifold limits.** If `V_j → V` and `lim inf_j ‖δV_j‖(U) < ∞` for every
open `U` with compact closure in `W`, then `V` has locally bounded first variation in `W`. -/
theorem hasLocallyBoundedFirstVariation_of_varifoldTendsto
    {V : ℕ → Measure (W × grassmannian ℝ E k)} {V₀ : Measure (W × grassmannian ℝ E k)}
    [∀ j, IsFiniteMeasureOnCompacts (V j)] (h : TauCeti.VarifoldTendsto V V₀)
    (hV : ∀ U : Set E, IsOpen U → IsCompact (closure U) → closure U ⊆ W →
      liminf (fun j ↦ firstVariationMass (V j) U) atTop ≠ ∞) :
    HasLocallyBoundedFirstVariation V₀ :=
  hasLocallyBoundedFirstVariation_iff.2 fun U hU hUc hUW ↦
    ne_top_of_le_ne_top (hV U hU hUc hUW) (firstVariationMass_le_liminf h U)

/-- **Limits of stationary varifolds are stationary.** -/
theorem IsStationary.of_varifoldTendsto {V : ℕ → Measure (W × grassmannian ℝ E k)}
    {V₀ : Measure (W × grassmannian ℝ E k)} [∀ j, IsFiniteMeasureOnCompacts (V j)]
    (h : TauCeti.VarifoldTendsto V V₀) (hV : ∀ j, IsStationary (V j)) : IsStationary V₀ := by
  by_cases hV₀ : IsFiniteMeasureOnCompacts V₀
  swap
  · exact isStationary_of_not_isFiniteMeasureOnCompacts hV₀
  exact isStationary_iff.2 fun X ↦ tendsto_nhds_unique
    (tendsto_firstVariation (TauCeti.varifoldTendsto_iff.1 h) X)
    (by simp [isStationary_iff.1 (hV _) X])

/-- **Upper semicontinuity of the weight on compact sets.** If `V_j → V` as varifolds, then
`lim sup_j ‖V_j‖(K) ≤ ‖V‖(K)` for every compact `K ⊆ W`. -/
theorem limsup_weight_le_of_varifoldTendsto {V : ℕ → Measure (W × grassmannian ℝ E k)}
    {V₀ : Measure (W × grassmannian ℝ E k)} [∀ j, IsFiniteMeasureOnCompacts (V j)]
    [IsFiniteMeasureOnCompacts V₀] (h : TauCeti.VarifoldTendsto V V₀) {K : Set E}
    (hK : IsCompact K) (hKW : K ⊆ W) :
    limsup (fun j ↦ weight (V j) K) atTop ≤ weight V₀ K := by
  simp only [weight_apply hK.measurableSet]
  exact h.limsup_measure_le (isCompact_setOf_coe_fst_mem hK hKW)

/-- **Lower semicontinuity of the weight on open sets.** If `V_j → V` as varifolds, then
`‖V‖(U) ≤ lim inf_j ‖V_j‖(U)` for every open `U`. -/
theorem weight_le_liminf_of_varifoldTendsto {V : ℕ → Measure (W × grassmannian ℝ E k)}
    {V₀ : Measure (W × grassmannian ℝ E k)} [IsFiniteMeasureOnCompacts V₀]
    (h : TauCeti.VarifoldTendsto V V₀) {U : Set E} (hU : IsOpen U) :
    weight V₀ U ≤ liminf (fun j ↦ weight (V j) U) atTop := by
  simp only [weight_apply hU.measurableSet]
  exact h.le_liminf_measure (hU.preimage (continuous_subtypeVal.comp continuous_fst))

/-- **The bound `‖δV‖ ≤ Λ ‖V‖` on balls passes to varifold limits.** Let `V_j → V` and
`B_t(y) ⊆ W`. If `‖δV_j‖(B_s(y)) ≤ Λ ‖V_j‖(B_s(y))` for every `j` and every `0 < s < t`, then
`‖δV‖(B_t(y)) ≤ Λ ‖V‖(B_t(y))`. -/
theorem firstVariationMass_ball_le_of_varifoldTendsto {V : ℕ → Measure (W × grassmannian ℝ E k)}
    {V₀ : Measure (W × grassmannian ℝ E k)} [∀ j, IsFiniteMeasureOnCompacts (V j)]
    (h : TauCeti.VarifoldTendsto V V₀) {Λ : ℝ≥0} {y : E} {t : ℝ} (hW : Metric.ball y t ⊆ W)
    (hδ : ∀ j, ∀ s ∈ Ioo 0 t,
      firstVariationMass (V j) (Metric.ball y s) ≤ Λ * weight (V j) (Metric.ball y s)) :
    firstVariationMass V₀ (Metric.ball y t) ≤ Λ * weight V₀ (Metric.ball y t) := by
  by_cases hV₀ : IsFiniteMeasureOnCompacts V₀
  swap
  · simp [(isStationary_of_not_isFiniteMeasureOnCompacts hV₀).firstVariationMass_eq_zero]
  rcases le_or_gt t 0 with ht | ht
  · simp [Metric.ball_eq_empty.2 ht]
  refine firstVariationMass_le_iff.2 fun X hXt hX ↦ ?_
  -- The support of `X` lies in a smaller ball `B_u(y)`, whose closure is a compact subset of `W`.
  obtain ⟨u, hu, hXu⟩ := exists_pos_lt_subset_ball ht (isClosed_tsupport X) hXt
  have hK : Metric.closedBall y u ⊆ Metric.ball y t := Metric.closedBall_subset_ball hu.2
  calc ENNReal.ofReal (firstVariation V₀ X)
      ≤ firstVariationMass V₀ (Metric.ball y u) :=
        ofReal_firstVariation_le_firstVariationMass hXu hX
    _ ≤ liminf (fun j ↦ firstVariationMass (V j) (Metric.ball y u)) atTop :=
        firstVariationMass_le_liminf h _
    _ ≤ liminf (fun j ↦ (Λ : ℝ≥0∞) * weight (V j) (Metric.closedBall y u)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun j ↦
          (hδ j u hu).trans (by gcongr; exact Metric.ball_subset_closedBall))
    _ ≤ limsup (fun j ↦ (Λ : ℝ≥0∞) * weight (V j) (Metric.closedBall y u)) atTop :=
        liminf_le_limsup
    _ = Λ * limsup (fun j ↦ weight (V j) (Metric.closedBall y u)) atTop :=
        ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top
    _ ≤ Λ * weight V₀ (Metric.ball y t) := by
        gcongr
        exact (limsup_weight_le_of_varifoldTendsto h (isCompact_closedBall y u)
          (hK.trans hW)).trans (measure_mono hK)

/-- A varifold of `0`-planes is stationary. -/
@[simp]
theorem isStationary_zero_dim (V : Measure (W × grassmannian ℝ E 0)) : IsStationary V :=
  firstVariation_zero_dim V

/-- The zero varifold is stationary. -/
@[simp]
theorem isStationary_zero : IsStationary (0 : Measure (W × grassmannian ℝ E k)) :=
  firstVariation_zero_measure

/-- The zero varifold has total first variation `0` on every set. -/
@[simp]
theorem firstVariationMass_zero (U : Set E) :
    firstVariationMass (0 : Measure (W × grassmannian ℝ E k)) U = 0 :=
  isStationary_zero.firstVariationMass_eq_zero U

/-- Sums of stationary varifolds are stationary. -/
theorem IsStationary.add (h₁ : IsStationary V₁) (h₂ : IsStationary V₂) :
    IsStationary (V₁ + V₂) := by
  by_cases h : IsFiniteMeasureOnCompacts (V₁ + V₂)
  · obtain ⟨_, _⟩ := isFiniteMeasureOnCompacts_add_iff.1 h
    rw [IsStationary, firstVariation_add_measure, h₁, h₂, add_zero]
  · exact isStationary_of_not_isFiniteMeasureOnCompacts h

/-- Nonnegative multiples of stationary varifolds are stationary. -/
theorem IsStationary.smul (h : IsStationary V) (c : ℝ≥0) : IsStationary (c • V) := by
  rw [IsStationary, firstVariation_smul_measure, h, smul_zero]

end Euclidean
