/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Markov
public import TauCeti.Probability.PointProcess.Finite.Stability
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The area-interaction process

The *area-interaction function* with activity `β`, interaction parameter `γ` and range `R`,
relative to a measure `μ`, is

`h x = β ^ n(x) * γ ^ (-μ(U_x))`, `U_x = ⋃_{ξ ∈ x} B(ξ, R)`,

on the finite subsets `x` of a pseudometric space, where `n(x)` is the number of points of `x`
and `B(ξ, R)` is the closed ball; here `β, γ ≥ 0`, and `μ(U_x)` enters through `ENNReal.toReal`,
so that the formulas below assume that closed balls of radius `R` have finite measure. For
`γ > 1` the process is attractive, for `γ < 1` repulsive, and `γ = 1` gives the Poisson function
`β ^ n(x)`.

Adding a point `ξ ∉ x` multiplies the function by `β * γ ^ (-μ(B(ξ, R) \ U_x))`, the measure of
the part of the new ball not yet covered. Since this part depends only on the points of `x`
within `2R` of `ξ`, the function is a Markov function for the relation `dist ξ η ≤ 2R`.

## Main definitions

* `TauCeti.Probability.areaInteractionDensity μ β γ R`: the area-interaction function.

## Main results

* `TauCeti.Probability.areaInteractionDensity_insert`: the insertion formula.
* `TauCeti.Probability.papangelou_areaInteractionDensity`: for `γ ≠ 0` the Papangelou intensity
  at `ξ ∉ x` is `β * γ ^ (-μ(B(ξ, R) \ U_x))`.
* `TauCeti.Probability.isHereditary_areaInteractionDensity`,
  `TauCeti.Probability.isMarkovFunction_areaInteractionDensity`: the function is hereditary and
  a Markov function for the relation `dist ξ η ≤ 2R`, for all `β` and `γ`.
* `TauCeti.Probability.areaInteraction_papangelou`: the Papangelou intensity and the Markov
  property together, for `γ > 0`.
* `TauCeti.Probability.areaInteraction_isLocallyStable`: for `γ ≥ 1` the function is locally
  stable with bound `β`, and for `0 < γ ≤ 1` with bound `β * γ ^ (-b)` when every closed ball of
  radius `R` has measure at most `b`.

## References

* J. Møller, R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Example 6.5 and (6.27).
* M. N. M. van Lieshout, *Markov Point Processes and Their Applications*, Imperial College
  Press, 2000, Theorem 4.3, pp. 124–125, and p. 128.
* A. J. Baddeley, M. N. M. van Lieshout, *Area-interaction point processes*, Ann. Inst. Statist.
  Math. 47 (1995), 601–619.
-/

public section

open Finset Metric MeasureTheory
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] {μ : Measure S} {β γ : ℝ≥0}
  {R : ℝ} {x : Finset S} {ξ : S}

/-- The area-interaction function `β ^ n(x) * γ ^ (-μ(⋃_{ξ ∈ x} B(ξ, R)))` relative to the
measure `μ`, with closed balls `B(ξ, R)`. The measure of the union enters through
`ENNReal.toReal`, so it counts as `0` when it is infinite. -/
noncomputable def areaInteractionDensity (μ : Measure S) (β γ : ℝ≥0) (R : ℝ) (x : Finset S) :
    ℝ≥0 :=
  β ^ #x * γ ^ (-(μ (⋃ ξ ∈ x, closedBall ξ R)).toReal)

theorem areaInteractionDensity_def (μ : Measure S) (β γ : ℝ≥0) (R : ℝ) (x : Finset S) :
    areaInteractionDensity μ β γ R x =
      β ^ #x * γ ^ (-(μ (⋃ ξ ∈ x, closedBall ξ R)).toReal) :=
  (rfl)

@[simp]
theorem areaInteractionDensity_empty (μ : Measure S) (β γ : ℝ≥0) (R : ℝ) :
    areaInteractionDensity μ β γ R ∅ = 1 := by
  simp [areaInteractionDensity_def]

@[simp]
theorem areaInteractionDensity_singleton (μ : Measure S) (β γ : ℝ≥0) (R : ℝ) (ξ : S) :
    areaInteractionDensity μ β γ R {ξ} = β * γ ^ (-(μ (closedBall ξ R)).toReal) := by
  simp [areaInteractionDensity_def]

/-- Without interaction, `γ = 1`, the area-interaction function is the Poisson function
`β ^ n(x)`. -/
@[simp]
theorem areaInteractionDensity_one_right (μ : Measure S) (β : ℝ≥0) (R : ℝ) (x : Finset S) :
    areaInteractionDensity μ β 1 R x = β ^ #x := by
  rw [areaInteractionDensity_def, NNReal.one_rpow, mul_one]

/-- If closed balls of radius `R` have finite measure, so has the union of the balls about the
points of a configuration. -/
private theorem measure_biUnion_closedBall_ne_top (hR : ∀ ξ, μ (closedBall ξ R) ≠ ∞)
    (x : Finset S) : μ (⋃ ξ ∈ x, closedBall ξ R) ≠ ∞ :=
  measure_biUnion_ne_top x.finite_toSet fun η _ ↦ hR η

/-- If closed balls of radius `R` have finite measure, the area-interaction function is nonzero
exactly when `β ≠ 0` or the configuration is empty, and `γ ≠ 0` or the union of the balls is
null. -/
theorem areaInteractionDensity_ne_zero_iff (hR : ∀ ξ, μ (closedBall ξ R) ≠ ∞) :
    areaInteractionDensity μ β γ R x ≠ 0 ↔
      (β ≠ 0 ∨ x = ∅) ∧ (γ ≠ 0 ∨ μ (⋃ ξ ∈ x, closedBall ξ R) = 0) := by
  simp only [areaInteractionDensity_def, ne_eq, mul_eq_zero, pow_eq_zero_iff', card_eq_zero,
    NNReal.rpow_eq_zero_iff, neg_eq_zero, ENNReal.toReal_eq_zero_iff,
    measure_biUnion_closedBall_ne_top hR x, or_false]
  tauto

/-- If closed balls of radius `R` have finite measure, the area-interaction function is
hereditary. -/
theorem isHereditary_areaInteractionDensity (hR : ∀ ξ, μ (closedBall ξ R) ≠ ∞) :
    IsHereditary (areaInteractionDensity μ β γ R) := by
  refine isHereditary_def.2 fun x y hyx hx ↦ ?_
  rw [areaInteractionDensity_ne_zero_iff hR] at hx ⊢
  refine ⟨hx.1.imp_right fun (h : x = ∅) ↦ subset_empty.1 (h ▸ hyx), hx.2.imp_right fun h ↦ ?_⟩
  exact measure_mono_null (Set.biUnion_subset_biUnion_left fun _ h ↦ hyx h) h

section Insert

variable [OpensMeasurableSpace S] [DecidableEq S]

/-- If closed balls of radius `R` have finite measure, adding a point `ξ ∉ x` multiplies the
area-interaction function by `β * γ ^ (-μ(B(ξ, R) \ U_x))`, with `U_x` the union of the closed
balls of radius `R` about the points of `x`. -/
theorem areaInteractionDensity_insert (hR : ∀ ξ, μ (closedBall ξ R) ≠ ∞) (hξ : ξ ∉ x) :
    areaInteractionDensity μ β γ R (insert ξ x) =
      β * γ ^ (-(μ (closedBall ξ R \ ⋃ η ∈ x, closedBall η R)).toReal) *
        areaInteractionDensity μ β γ R x := by
  have hx : MeasurableSet (⋃ η ∈ x, closedBall η R) :=
    x.measurableSet_biUnion fun _ _ ↦ measurableSet_closedBall
  rw [areaInteractionDensity_def, areaInteractionDensity_def, card_insert_of_notMem hξ,
    Finset.set_biUnion_insert, Set.union_comm, ← measure_add_sdiff hx.nullMeasurableSet,
    ENNReal.toReal_add (measure_biUnion_closedBall_ne_top hR x)
      (measure_ne_top_of_subset Set.sdiff_subset (hR ξ)),
    NNReal.rpow_neg, NNReal.rpow_neg, NNReal.rpow_neg,
    NNReal.rpow_add_of_nonneg _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg, mul_inv, pow_succ]
  ring

/-- If closed balls of radius `R` have finite measure and `γ ≠ 0`, the Papangelou intensity of
the area-interaction function at a point `ξ ∉ x` is `β * γ ^ (-μ(B(ξ, R) \ U_x))`. -/
theorem papangelou_areaInteractionDensity (hR : ∀ ξ, μ (closedBall ξ R) ≠ ∞) (hγ : γ ≠ 0)
    (hξ : ξ ∉ x) :
    papangelou (areaInteractionDensity μ β γ R) x ξ =
      β * γ ^ (-(μ (closedBall ξ R \ ⋃ η ∈ x, closedBall η R)).toReal) := by
  by_cases hx : areaInteractionDensity μ β γ R x = 0
  · -- a zero value forces `β = 0`, since `γ ≠ 0`
    have hβ : β = 0 := by
      by_contra hβ
      exact (areaInteractionDensity_ne_zero_iff hR).2 ⟨.inl hβ, .inl hγ⟩ hx
    rw [papangelou_of_eq_zero hx, hβ, zero_mul]
  · rw [papangelou_def, areaInteractionDensity_insert hR hξ, mul_div_cancel_right₀ _ hx]

/-- If closed balls of radius `R` have finite measure, the area-interaction function is a Markov
function for the relation `dist ξ η ≤ 2R`: it is hereditary and, where it is nonzero, its
Papangelou intensity at `ξ ∉ x` depends on `x` only through the points within `2R` of `ξ`. -/
theorem isMarkovFunction_areaInteractionDensity (hR : ∀ ξ, μ (closedBall ξ R) ≠ ∞) :
    IsMarkovFunction (fun ξ η : S ↦ dist ξ η ≤ 2 * R) (areaInteractionDensity μ β γ R) := by
  have hh := isHereditary_areaInteractionDensity (β := β) (γ := γ) hR
  refine isMarkovFunction_def.2 ⟨hh, fun x ξ hx hξ ↦ ?_⟩
  have hξ' : ξ ∉ x.filter fun η ↦ dist ξ η ≤ 2 * R := fun h ↦ hξ (filter_subset _ _ h)
  have hU : closedBall ξ R \ ⋃ η ∈ x, closedBall η R =
      closedBall ξ R \ ⋃ η ∈ x.filter fun η ↦ dist ξ η ≤ 2 * R, closedBall η R := by
    simpa [two_mul] using closedBall_sdiff_biUnion_closedBall_sep ξ R R (x : Set S)
  rw [areaInteractionDensity_insert hR hξ, areaInteractionDensity_insert hR hξ',
    mul_div_cancel_right₀ _ hx, mul_div_cancel_right₀ _ (hh.ne_zero (filter_subset _ x) hx), hU]

/-- **The area-interaction process**: for `γ > 0`, and closed balls of radius `R` of finite
measure, the Papangelou intensity of the area-interaction function at `ξ ∉ x` is
`β * γ ^ (-μ(B(ξ, R) \ U_x))`, and the function is a Markov function for the relation
`dist ξ η ≤ 2R`. -/
theorem areaInteraction_papangelou (μ : Measure S) (R : ℝ) (hR : ∀ ξ, μ (closedBall ξ R) ≠ ∞)
    (hγ : 0 < γ) :
    (∀ x ξ, ξ ∉ x → papangelou (areaInteractionDensity μ β γ R) x ξ =
        β * γ ^ (-(μ (closedBall ξ R \ ⋃ η ∈ x, closedBall η R)).toReal)) ∧
      IsMarkovFunction (fun ξ η : S ↦ dist ξ η ≤ 2 * R) (areaInteractionDensity μ β γ R) :=
  ⟨fun _ _ hξ ↦ papangelou_areaInteractionDensity hR hγ.ne' hξ,
    isMarkovFunction_areaInteractionDensity hR⟩

end Insert

section Stability

variable [DecidableEq S]

/-- Adding a point `ξ ∉ x` multiplies `β ^ n(x)` by `β` and replaces the union `U_x` of the
balls by `B(ξ, R) ∪ U_x`. -/
private theorem areaInteractionDensity_insert_eq (hξ : ξ ∉ x) :
    areaInteractionDensity μ β γ R (insert ξ x) =
      β * (β ^ #x * γ ^ (-(μ (closedBall ξ R ∪ ⋃ η ∈ x, closedBall η R)).toReal)) := by
  rw [areaInteractionDensity_def, card_insert_of_notMem hξ, Finset.set_biUnion_insert, pow_succ',
    mul_assoc]

/-- **Local stability of the area-interaction function**, on every window `W`: for `γ ≥ 1`, when
closed balls of radius `R` have finite measure, with bound `β`; and for `0 < γ ≤ 1` with bound
`β * γ ^ (-b)` when every closed ball of radius `R` has measure at most `b`. -/
theorem areaInteraction_isLocallyStable (μ : Measure S) {W : Set S} (R : ℝ) (hγ : 0 < γ) :
    (1 ≤ γ → (∀ ξ, μ (closedBall ξ R) ≠ ∞) →
        IsLocallyStable W (fun _ ↦ β) (areaInteractionDensity μ β γ R)) ∧
      (γ ≤ 1 → ∀ b : ℝ≥0, (∀ ξ, μ (closedBall ξ R) ≤ b) →
        IsLocallyStable W (fun _ ↦ β * γ ^ (-(b : ℝ))) (areaInteractionDensity μ β γ R)) := by
  refine ⟨fun h1 hR ↦ isLocallyStable_def.2 fun x _ ξ _ hξ ↦ ?_,
    fun h1 b hb ↦ isLocallyStable_def.2 fun x _ ξ _ hξ ↦ ?_⟩
  · -- the union of the balls grows, and `γ ≥ 1`
    rw [areaInteractionDensity_insert_eq hξ, areaInteractionDensity_def]
    gcongr β * (_ * ?_)
    refine NNReal.rpow_le_rpow_of_exponent_le h1 (neg_le_neg (ENNReal.toReal_mono
      (measure_union_ne_top (hR ξ) (measure_biUnion_closedBall_ne_top hR x))
      (measure_mono Set.subset_union_right)))
  · -- the union of the balls grows by at most `b`, and `γ ≤ 1`
    have hR (η : S) : μ (closedBall η R) ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hb η)
    have hU := measure_biUnion_closedBall_ne_top hR x
    have hle : (μ (closedBall ξ R ∪ ⋃ η ∈ x, closedBall η R)).toReal ≤
        b + (μ (⋃ η ∈ x, closedBall η R)).toReal := by
      refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hR ξ, hU⟩)
        (measure_union_le _ _)).trans ?_
      rw [ENNReal.toReal_add (hR ξ) hU]
      exact add_le_add_left (by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hb ξ)) _
    calc areaInteractionDensity μ β γ R (insert ξ x)
        ≤ β * (β ^ #x * (γ ^ (-(b : ℝ)) * γ ^ (-(μ (⋃ η ∈ x, closedBall η R)).toReal))) := by
          rw [areaInteractionDensity_insert_eq hξ, ← NNReal.rpow_add hγ.ne']
          gcongr β * (_ * ?_)
          exact NNReal.rpow_le_rpow_of_exponent_ge hγ h1 (by linarith)
      _ = β * γ ^ (-(b : ℝ)) * areaInteractionDensity μ β γ R x := by
          rw [areaInteractionDensity_def]
          ring

end Stability

end TauCeti.Probability
