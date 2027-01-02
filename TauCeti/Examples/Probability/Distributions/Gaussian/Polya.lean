/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Cauchy.Affine
import TauCeti.Probability.Distributions.Cauchy.CharFun
import TauCeti.Probability.Distributions.Gaussian.Polya

/-!
# Checks for Pólya's characterization of the normal law

Let `X` and `Y` be independent with the same law. By Pólya's theorem, if `(X + Y) / √2` has the law
of `X`, then `X` is centered normal.

* The constant `√2` is the one for the normal law. If `X` and `Y` have a nondegenerate centered
  Cauchy law, then `(X + Y) / c` has the law of `X` exactly when `|c| = 2`. So another constant
  admits other laws, and the Cauchy law does not satisfy the hypothesis of the theorem.
* The mean must vanish. If `X` and `Y` have the law `N(m, v)`, then `(X + Y) / √2` has the law of
  `X` exactly when `m = 0`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.Polya

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

/-- For independent `X` and `Y` with the centered Cauchy law of scale `γ ≠ 0`, the normalized sum
`(X + Y) / c` has the law of `X` exactly when `|c| = 2`. -/
theorem identDistrib_add_div_iff_of_hasLaw_cauchyMeasure {γ : ℝ≥0} (hγ : γ ≠ 0) (hXY : X ⟂ᵢ[P] Y)
    (hX : HasLaw X (cauchyMeasure 0 γ) P) (hY : HasLaw Y (cauchyMeasure 0 γ) P) (c : ℝ) :
    IdentDistrib (fun ω ↦ (X ω + Y ω) / c) X P P ↔ |c| = 2 := by
  have hS : HasLaw (fun ω ↦ (X ω + Y ω) / c) (cauchyMeasure 0 (‖c⁻¹‖₊ * (γ + γ))) P := by
    simpa [div_eq_inv_mul] using
      hasLaw_affine_cauchyMeasure (a := 0) (b := c⁻¹) (hXY.hasLaw_add_cauchyMeasure hX hY)
  have hγ' : (0 : ℝ) < γ := by positivity
  -- The scale of a centered Cauchy law can be read off the modulus of its characteristic function.
  have hscale : IdentDistrib (fun ω ↦ (X ω + Y ω) / c) X P P ↔ |c|⁻¹ * (γ + γ) = γ := by
    refine ⟨fun h ↦ ?_, fun h ↦ hS.identDistrib ?_⟩
    · have h1 := congrArg (fun μ ↦ ‖charFun μ 1‖)
        (hS.map_eq.symm.trans (h.map_eq.trans hX.map_eq))
      simp only [norm_charFun_cauchyMeasure, Real.exp_eq_exp] at h1
      simpa using h1
    · have : ‖c⁻¹‖₊ * (γ + γ) = γ := NNReal.eq (by simpa using h)
      rwa [this]
  rw [hscale]
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using hγ'.ne
  · have hc' : 0 < |c| := abs_pos.2 hc
    rw [inv_mul_eq_iff_eq_mul₀ hc'.ne', ← two_mul, mul_right_cancel_iff_of_pos hγ', eq_comm]

/-- For independent standard Cauchy variables `X` and `Y`, the mean `(X + Y) / 2` has the law of
`X`, and `(X + Y) / √2` does not. -/
example (hXY : X ⟂ᵢ[P] Y) (hX : HasLaw X (cauchyMeasure 0 1) P)
    (hY : HasLaw Y (cauchyMeasure 0 1) P) :
    IdentDistrib (fun ω ↦ (X ω + Y ω) / 2) X P P ∧
      ¬ IdentDistrib (fun ω ↦ (X ω + Y ω) / √2) X P P := by
  simp only [identDistrib_add_div_iff_of_hasLaw_cauchyMeasure one_ne_zero hXY hX hY]
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have := Real.sq_sqrt (zero_le_two (α := ℝ))
  rw [abs_of_nonneg (Real.sqrt_nonneg 2)] at h
  norm_num [h] at this

/-- For independent `X` and `Y` with the law `N(m, v)`, the normalized sum `(X + Y) / √2` has the
law of `X` exactly when `m = 0`. In particular it does not for `N(1, 1)`. -/
example {m : ℝ} {v : ℝ≥0} (hXY : X ⟂ᵢ[P] Y) (hX : HasLaw X (gaussianReal m v) P)
    (hY : HasLaw Y (gaussianReal m v) P) :
    IdentDistrib (fun ω ↦ (X ω + Y ω) / √2) X P P ↔ m = 0 := by
  have := hX.isProbabilityMeasure
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hlaw := hXY.hasLaw_gaussianReal_of_identDistrib_add_div_sqrt_two (hX.identDistrib hY) h
    exact (gaussianReal_ext_iff.1 (hX.map_eq.symm.trans hlaw.map_eq)).1
  · rintro rfl
    have hS : HasLaw (fun ω ↦ X ω + Y ω) (gaussianReal (0 + 0) (v + v)) P :=
      ⟨hX.aemeasurable.add hY.aemeasurable, gaussianReal_add_gaussianReal_of_indepFun hXY hX hY⟩
    have hv : (v + v) / .mk (√2 ^ 2) (sq_nonneg _) = v := NNReal.eq (by simp)
    have h := gaussianReal_div_const hS √2
    rw [hv, add_zero, zero_div] at h
    exact h.identDistrib hX

end TauCeti.Examples.Polya
