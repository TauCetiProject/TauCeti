/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.InfinitePi
import TauCeti.InformationTheory.RenyiDivergence.Gaussian
import TauCeti.InformationTheory.RenyiDivergence.InfinitePi

/-!
# Worked example: divergences of infinite products of unit Gaussian laws

These examples check `TauCeti.renyiDiv_infinitePi` and `TauCeti.klDiv_infinitePi` on the infinite
products `⊗ᵢ N(0, 1)` and `⊗ᵢ N(cᵢ, 1)`, for an arbitrary index type.

* Their Rényi divergence of order `α > 0`, `α ≠ 1`, is `∑ᵢ (α / 2) cᵢ²`, and their relative entropy
  is the value `∑ᵢ cᵢ² / 2` of this formula at `α = 1`.
* The divergence is finite exactly when `∑ᵢ cᵢ² < ∞`, for every order.
* The products are mutually singular exactly when `∑ᵢ cᵢ² = ∞`, as in Kakutani's dichotomy. This is
  read off from the order `1 / 2`, since at orders `0 < α < 1` the divergence is infinite exactly
  for mutually singular measures.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal

namespace TauCeti.GaussianInfiniteProductExamples

variable {ι : Type*} (c : ι → ℝ)

/-- The Rényi divergence from `⊗ᵢ N(0, 1)` to `⊗ᵢ N(cᵢ, 1)` is `∑ᵢ (α / 2) cᵢ²`. -/
theorem renyiDiv_infinitePi_gaussianReal_one {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    renyiDiv α (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1)
        (Measure.infinitePi fun i ↦ gaussianReal (c i) 1) =
      ∑' i, ENNReal.ofReal (α / 2 * c i ^ 2) := by
  rw [renyiDiv_infinitePi _ _ hα]
  refine tsum_congr fun i ↦ ?_
  rw [renyiDiv_gaussianReal hα1 _ _ one_ne_zero]
  congr 1
  simp
  ring

/-- The relative entropy of `⊗ᵢ N(0, 1)` with respect to `⊗ᵢ N(cᵢ, 1)` is `∑ᵢ cᵢ² / 2`. -/
theorem klDiv_infinitePi_gaussianReal_one :
    klDiv (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1)
        (Measure.infinitePi fun i ↦ gaussianReal (c i) 1) =
      ∑' i, ENNReal.ofReal (1 / 2 * c i ^ 2) := by
  rw [klDiv_infinitePi]
  refine tsum_congr fun i ↦ ?_
  rw [Real.klDiv_gaussianReal _ _ one_ne_zero]
  congr 1
  simp
  ring

/-- For a constant `a > 0`, the sum `∑ᵢ a cᵢ²` is finite exactly when `∑ᵢ cᵢ²` converges. -/
private lemma tsum_ofReal_mul_sq_ne_top_iff {a : ℝ} (ha : 0 < a) :
    ∑' i, ENNReal.ofReal (a * c i ^ 2) ≠ ∞ ↔ Summable fun i ↦ c i ^ 2 := by
  rw [← summable_mul_left_iff ha.ne']
  refine ⟨fun h ↦ ?_, fun h ↦ h.tsum_ofReal_ne_top⟩
  refine (ENNReal.summable_toReal h).congr fun i ↦ ENNReal.toReal_ofReal (by positivity)

/-- The Rényi divergence of order `α` of the two products is finite exactly when `∑ᵢ cᵢ²`
converges. -/
theorem renyiDiv_infinitePi_gaussianReal_one_ne_top_iff {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    renyiDiv α (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1)
        (Measure.infinitePi fun i ↦ gaussianReal (c i) 1) ≠ ∞ ↔ Summable fun i ↦ c i ^ 2 := by
  rw [renyiDiv_infinitePi_gaussianReal_one c hα hα1,
    tsum_ofReal_mul_sq_ne_top_iff c (half_pos hα)]

/-- The relative entropy of the two products is finite exactly when `∑ᵢ cᵢ²` converges. -/
example : klDiv (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1)
    (Measure.infinitePi fun i ↦ gaussianReal (c i) 1) ≠ ∞ ↔ Summable fun i ↦ c i ^ 2 := by
  rw [klDiv_infinitePi_gaussianReal_one, tsum_ofReal_mul_sq_ne_top_iff c one_half_pos]

/-- The two products are mutually singular exactly when `∑ᵢ cᵢ²` diverges, in agreement with
Kakutani's dichotomy. -/
example : (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) ⟂ₘ
    (Measure.infinitePi fun i ↦ gaussianReal (c i) 1) ↔ ¬ Summable fun i ↦ c i ^ 2 := by
  rw [← renyiDiv_eq_top_iff_mutuallySingular one_half_pos one_half_lt_one,
    ← renyiDiv_infinitePi_gaussianReal_one_ne_top_iff c one_half_pos one_half_lt_one.ne, not_not]

end TauCeti.GaussianInfiniteProductExamples
