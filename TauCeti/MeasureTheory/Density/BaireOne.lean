/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.MeasureTheory.Density.ApproximateContinuity
public import TauCeti.Topology.Baire.BaireOne
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.Analysis.Calculus.Deriv.BaireOne
import TauCeti.MeasureTheory.Density.Measurability

/-!
# Approximately continuous functions are of the first Baire class

A function `f : ℝ → ℝ` that is approximately continuous (for Lebesgue measure) at every point is
of the first Baire class: it is a pointwise limit of continuous functions.

## Main results

* `TauCeti.isBaireOne_arctan_comp_iff`: a real function on a topological space is of the first
  Baire class exactly when its composite with `Real.arctan` is.
* `TauCeti.isBaireOne_of_approximatelyContinuousAt`: an everywhere approximately continuous real
  function is of the first Baire class.

## Proof

The composite `g = arctan ∘ f` is approximately continuous everywhere and bounded. By Denjoy's
criterion (`TauCeti.aemeasurable_iff_ae_approximatelyContinuousAt`) it is measurable, so by
`TauCeti.hasDerivAt_integral_of_approximatelyContinuousAt` it is the derivative of its indefinite
integral at every point, and derivatives are of the first Baire class
(`Differentiable.isBaireOne_deriv`). To return from `g` to `f = tan ∘ g`, the continuous
approximants of `g` are clamped into closed subintervals of `(-π/2, π/2)` that grow to the whole
interval, where `tan` is continuous.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, Lecture Notes in Mathematics 659,
  Springer, 1978, Chapter II, Theorem 5.5, p. 21.
-/

public section

open Filter MeasureTheory Set Topology Real

namespace TauCeti

/-- A real function `f` on a topological space is of the first Baire class exactly when
`Real.arctan ∘ f` is. -/
theorem isBaireOne_arctan_comp_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} :
    IsBaireOne (arctan ∘ f) ↔ IsBaireOne f := by
  refine ⟨fun h ↦ ?_, continuous_arctan.comp_isBaireOne⟩
  obtain ⟨g, hg, hlim⟩ := isBaireOne_iff.1 h
  -- Clamp `g n` into `[-a n, a n]` with `a n = π / 2 - 1 / (n + 1)`, on which `tan` is continuous.
  set a : ℕ → ℝ := fun n ↦ π / 2 - 1 / ((n : ℝ) + 1) with ha_def
  have han (n : ℕ) : a n = π / 2 - 1 / ((n : ℝ) + 1) := by simp only [ha_def]
  have ha : Tendsto a atTop (𝓝 (π / 2)) := by
    have := (tendsto_const_nhds (x := π / 2)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at this
    exact this.congr fun n ↦ (han n).symm
  have hmem (n : ℕ) (y : ℝ) : max (-a n) (min (a n) y) ∈ Ioo (-(π / 2)) (π / 2) := by
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [han]
    exact ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith [two_le_pi])
      (min_lt_of_left_lt (by linarith))⟩
  refine isBaireOne_iff.2 ⟨fun n x ↦ tan (max (-a n) (min (a n) (g n x))), fun n ↦ ?_, fun x ↦ ?_⟩
  · exact continuousOn_tan_Ioo.comp_continuous
      (continuous_const.max (continuous_const.min (hg n))) fun x ↦ hmem n _
  have hclamp : Tendsto (fun n ↦ max (-a n) (min (a n) (g n x))) atTop (𝓝 (arctan (f x))) := by
    have := ha.neg.max (ha.min (hlim x))
    rwa [Function.comp_apply, min_eq_right (arctan_lt_pi_div_two _).le,
      max_eq_right (neg_pi_div_two_lt_arctan _).le] at this
  have htan : ContinuousAt tan (arctan (f x)) :=
    continuousOn_tan_Ioo.continuousAt (isOpen_Ioo.mem_nhds (arctan_mem_Ioo _))
  rw [← tan_arctan (f x)]
  exact htan.tendsto.comp hclamp

/-- **Approximately continuous functions are of the first Baire class** (Bruckner, Chapter II,
Theorem 5.5(b)): a function `f : ℝ → ℝ` that is approximately continuous with respect to Lebesgue
measure at every point is a pointwise limit of continuous functions. -/
theorem isBaireOne_of_approximatelyContinuousAt {f : ℝ → ℝ}
    (hf : ∀ x, ApproximatelyContinuousAt volume f x) : IsBaireOne f := by
  rw [← isBaireOne_arctan_comp_iff]
  set g := arctan ∘ f
  have hg (x : ℝ) : ApproximatelyContinuousAt volume g x :=
    continuous_arctan.continuousAt.comp_approximatelyContinuousAt (hf x)
  have hbound (y : ℝ) : ‖g y‖ ≤ π / 2 := by
    rw [norm_eq_abs, abs_le]
    exact ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩
  -- By Denjoy's criterion `g` is almost everywhere strongly measurable.
  have hmeas : AEStronglyMeasurable g volume :=
    (aemeasurable_iff_ae_approximatelyContinuousAt.2 (ae_of_all _ hg)).aestronglyMeasurable
  -- So `g` is the derivative of its indefinite integral at every point.
  have hderiv (x : ℝ) : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, g t) (g x) x := by
    refine hasDerivAt_integral_of_approximatelyContinuousAt ?_ hmeas.stronglyMeasurableAtFilter
      (Eventually.of_forall hbound) (hg x)
    refine (intervalIntegrable_const (c := π / 2)).mono_fun hmeas.restrict (ae_of_all _ fun y ↦ ?_)
    simpa only [norm_div, norm_ofNat, norm_eq_abs, abs_of_pos pi_pos] using hbound y
  have h := Differentiable.isBaireOne_deriv fun x ↦ (hderiv x).differentiableAt
  rwa [funext fun x ↦ (hderiv x).deriv] at h

end TauCeti
