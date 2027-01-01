/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Concentration

/-!
# Infinitesimal triangular arrays

A triangular array `X n j`, `j < m n`, in a seminormed group on measure spaces `(Ω n, μ n)`
is *infinitesimal* (a *null array*) if `max_j μ n {‖X n j‖ > ε} → 0` for every `ε > 0`
(`TauCeti.IsInfinitesimalArray`). For almost everywhere measurable variables in a finite-dimensional
real inner product space on probability spaces, this holds iff the characteristic functions
`φ_{n j}` of the laws of `X n j` satisfy `max_j |1 - φ_{n j}(t)| → 0` for every `t`
(`TauCeti.isInfinitesimalArray_iff_charFun`, Kallenberg, Lemma 6.6).

Both directions are the law-level results of
`TauCeti.MeasureTheory.Measure.CharacteristicFunction.Concentration`, applied to the laws of the
`X n j`: `tendsto_iSup_norm_one_sub_charFun_of_tendsto_iSup_measure_norm_gt`, through the modulus
of continuity `MeasureTheory.Measure.norm_charFun_sub_charFun_le` at the frequencies `0` and `t`,
and `tendsto_iSup_measure_norm_gt_of_tendsto_iSup_norm_one_sub_charFun` through Mathlib's
tail bound `measureReal_abs_inner_gt_le_integral_charFun` and dominated convergence. A row may be
empty, and then both maxima are `0`.

The truncation `x 1{|x| ≤ 1}` used with infinitesimal arrays is `Real.truncate 1`, in
`TauCeti.Data.Real.Truncation`.

## Main definitions

* `TauCeti.IsInfinitesimalArray μ X`: the array `X` is infinitesimal.

## Main results

* `TauCeti.IsInfinitesimalArray.eventually_measureReal_map_norm_gt_le`: uniform tail bounds for the
  laws of an infinitesimal array in a seminormed group.
* `TauCeti.isInfinitesimalArray_iff_charFun`: the characteristic-function form of
  infinitesimality for arrays of almost everywhere measurable variables.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Chapter IV, §1, (1.2),
  p. 63.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, null arrays and
  Lemma 6.6, p. 130.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TauCeti

/-! ### Infinitesimal arrays -/

variable {E : Type*} [SeminormedAddCommGroup E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}

/-- A triangular array `X n j`, `j < m n`, in a seminormed group on `(Ω n, μ n)` is
**infinitesimal** (a null array) if `max_j μ n {‖X n j‖ > ε} → 0` for every `ε > 0`.
An empty row has maximum `0`. -/
def IsInfinitesimalArray (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Fin (m n) → Ω n → E) : Prop :=
  ∀ ε > 0, Tendsto (fun n ↦ ⨆ j, μ n {ω | ε < ‖X n j ω‖}) atTop (𝓝 0)

/-- The defining property of `IsInfinitesimalArray`. -/
theorem isInfinitesimalArray_iff {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Fin (m n) → Ω n → E} :
    IsInfinitesimalArray μ X ↔
      ∀ ε > 0, Tendsto (fun n ↦ ⨆ j, μ n {ω | ε < ‖X n j ω‖}) atTop (𝓝 0) :=
  Iff.rfl

/-- For an infinitesimal array of almost everywhere measurable random variables in a seminormed
group with measurable open sets, and for `ε > 0` and `η > 0`, eventually every law in the row
assigns real-valued mass at most `η` to the tail `ε < ‖x‖`. -/
theorem IsInfinitesimalArray.eventually_measureReal_map_norm_gt_le
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Fin (m n) → Ω n → E}
    (hinf : IsInfinitesimalArray μ X)
    (hX : ∀ n j, AEMeasurable (X n j) (μ n)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ j, ((μ n).map (X n j)).real {x | ε < ‖x‖} ≤ η := by
  have ht := (isInfinitesimalArray_iff.1 hinf) ε hε
  have hev := ht.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hη))
  filter_upwards [hev] with n hn j
  have hle : ((μ n).map (X n j)) {x | ε < ‖x‖} ≤ ⨆ k, μ n {ω | ε < ‖X n k ω‖} := by
    rw [Measure.map_apply_of_aemeasurable (hX n j)
      (measurableSet_lt measurable_const continuous_norm.measurable)]
    exact le_iSup (fun k ↦ μ n {ω | ε < ‖X n k ω‖}) j
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans hn.le)
  rw [ENNReal.toReal_ofReal hη.le] at this
  exact this

/-- **The characteristic-function form of infinitesimality** (Kallenberg, Lemma 6.6): an array of
almost everywhere measurable variables in a finite-dimensional real inner product space on
probability spaces is infinitesimal iff `max_j |1 - φ_{n j}(t)| → 0` for every `t`, where
`φ_{n j}` is the characteristic function of the law of `X n j`. -/
theorem isInfinitesimalArray_iff_charFun [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Fin (m n) → Ω n → E} (hX : ∀ n j, AEMeasurable (X n j) (μ n)) :
    IsInfinitesimalArray μ X ↔
      ∀ t, Tendsto (fun n ↦ ⨆ j, ‖1 - charFun ((μ n).map (X n j)) t‖) atTop (𝓝 0) := by
  -- `μ n {‖X n j‖ > ε}` is the mass of `{‖x‖ > ε}` under the law of `X n j`
  have hm ε n j : (μ n).map (X n j) {x | ε < ‖x‖} = μ n {ω | ε < ‖X n j ω‖} :=
    Measure.map_apply_of_aemeasurable (hX n j)
      (measurableSet_lt measurable_const continuous_norm.measurable)
  simp only [IsInfinitesimalArray, ← hm]
  exact ⟨tendsto_iSup_norm_one_sub_charFun_of_tendsto_iSup_measure_norm_gt,
    fun h ε hε ↦ tendsto_iSup_measure_norm_gt_of_tendsto_iSup_norm_one_sub_charFun h hε⟩

end TauCeti
