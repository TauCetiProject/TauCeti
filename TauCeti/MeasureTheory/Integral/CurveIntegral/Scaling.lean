/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import TauCeti.MeasureTheory.Integral.CurveIntegral.ArcLength

/-!
# Scaling of variation and arc length under complex affine maps

This file proves that variation and arc length of a plane curve scale by the norm under a complex
scaling, and are invariant under translations. Consequently arc length under an affine map
`z ↦ c * z + d` scales by `‖c‖`.

## Main results

* `TauCeti.eVariationOn_const_mul`: `eVariationOn (c * γ) s = ofReal ‖c‖ * eVariationOn γ s`.
* `TauCeti.arcLength_const_mul`: `arcLength (c * γ) a b = ofReal ‖c‖ * arcLength γ a b`.
* `TauCeti.arcLength_add_const`: translation invariance of arc length.
* `TauCeti.arcLength_affine`: `arcLength (c * γ + d) a b = ofReal ‖c‖ * arcLength γ a b`.
-/

public section

noncomputable section

open Set
open scoped ENNReal

namespace TauCeti

/-- Variation of a curve multiplied by zero is zero. -/
private lemma eVariationOn_zero_mul (γ : ℝ → ℂ) (s : Set ℝ) :
    eVariationOn (fun t : ℝ => (0 : ℂ) * γ t) s = 0 := by
  have h : (fun t : ℝ => (0 : ℂ) * γ t) = fun _ => (0 : ℂ) := by
    funext t
    simp
  rw [h]
  refine eVariationOn.constant_on ?_
  rintro _ ⟨a, _ha, rfl⟩ _ ⟨b, _hb, rfl⟩
  rfl

/-- Multiplication by a complex constant is Lipschitz with constant `‖c‖₊`. -/
private lemma lipschitzWith_const_mul (c : ℂ) :
    LipschitzWith ‖c‖₊ (fun z : ℂ => c * z) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : c * x - c * y = c * (x - y) := by ring
  rw [hsub, norm_mul]
  simp

/-- Upper bound for variation under a complex scaling. -/
private lemma eVariationOn_const_mul_le (c : ℂ) (γ : ℝ → ℂ) (s : Set ℝ) :
    eVariationOn (fun t => c * γ t) s ≤ (‖c‖₊ : ℝ≥0∞) * eVariationOn γ s := by
  have hL := lipschitzWith_const_mul c
  have h := hL.lipschitzOnWith.comp_eVariationOn_le
    (s := s) (g := γ) (t := Set.univ) (by intro x _hx; trivial)
  have hcomp_fun : ((fun z : ℂ => c * z) ∘ γ) = (fun t => c * γ t) := rfl
  rw [hcomp_fun] at h
  exact h

/-- Lower bound for variation under a nonzero complex scaling. -/
private lemma eVariationOn_const_mul_ge {c : ℂ} (hc : c ≠ 0) (γ : ℝ → ℂ) (s : Set ℝ) :
    (‖c‖₊ : ℝ≥0∞) * eVariationOn γ s ≤ eVariationOn (fun t => c * γ t) s := by
  have hLinv := lipschitzWith_const_mul c⁻¹
  have hcomp : (fun z : ℂ => c⁻¹ * z) ∘ (fun t => c * γ t) = γ := by
    funext t
    simp [← mul_assoc, inv_mul_cancel₀ hc]
  have hcoecinv : (‖c⁻¹‖₊ : ℝ≥0∞) = (‖c‖₊ : ℝ≥0∞)⁻¹ := by
    rw [show ‖c⁻¹‖₊ = ‖c‖₊⁻¹ by simp]
    exact ENNReal.coe_inv (by simpa [norm_ne_zero_iff] using hc)
  have hle2 : eVariationOn γ s ≤
      (‖c‖₊ : ℝ≥0∞)⁻¹ * eVariationOn (fun t => c * γ t) s := by
    have h := hLinv.lipschitzOnWith.comp_eVariationOn_le
      (s := s) (g := fun t => c * γ t) (t := Set.univ) (by intro x _hx; trivial)
    rw [hcomp, hcoecinv] at h
    exact h
  have hmul : (‖c‖₊ : ℝ≥0∞) *
      ((‖c‖₊ : ℝ≥0∞)⁻¹ * eVariationOn (fun t => c * γ t) s) =
      eVariationOn (fun t => c * γ t) s := by
    rw [← mul_assoc]
    rw [ENNReal.mul_inv_cancel (by simpa [norm_ne_zero_iff] using hc) ENNReal.coe_ne_top,
      one_mul]
  calc (‖c‖₊ : ℝ≥0∞) * eVariationOn γ s
      ≤ (‖c‖₊ : ℝ≥0∞) *
          ((‖c‖₊ : ℝ≥0∞)⁻¹ * eVariationOn (fun t => c * γ t) s) := by
        gcongr
    _ = eVariationOn (fun t => c * γ t) s := hmul

/-- **Variation under a complex scaling**:
`eVariationOn (fun t ↦ c * γ t) s = ofReal ‖c‖ * eVariationOn γ s`. -/
theorem eVariationOn_const_mul (c : ℂ) (γ : ℝ → ℂ) (s : Set ℝ) :
    eVariationOn (fun t => c * γ t) s = ENNReal.ofReal ‖c‖ * eVariationOn γ s := by
  by_cases hc : c = 0
  · subst hc
    have hzero : eVariationOn (fun t : ℝ => (0 : ℂ) * γ t) s = 0 := eVariationOn_zero_mul γ s
    rw [hzero]
    simp
  · have hcoec : (‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖c‖ := by
      simpa using ENNReal.coe_nnreal_eq (‖c‖₊)
    refine le_antisymm ?_ ?_
    · simpa [hcoec] using eVariationOn_const_mul_le c γ s
    · simpa [hcoec] using eVariationOn_const_mul_ge hc γ s

/-- **Arc length under a complex scaling**:
`arcLength (fun t ↦ c * γ t) a b = ofReal ‖c‖ * arcLength γ a b`. -/
theorem arcLength_const_mul (c : ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    arcLength (fun t => c * γ t) a b = ENNReal.ofReal ‖c‖ * arcLength γ a b := by
  simpa [arcLength] using eVariationOn_const_mul c γ (Icc a b)

/-- Arc length is invariant under translation. -/
theorem arcLength_add_const (d : ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    arcLength (fun t => d + γ t) a b = arcLength γ a b := by
  have hdist : ∀ (e : ℂ) (x y : ℂ), dist (e + x) (e + y) = dist x y := by
    intro e x y
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  have hL : LipschitzWith 1 (fun z : ℂ => d + z) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [hdist d]
      simp
  have hLinv : LipschitzWith 1 (fun z : ℂ => -d + z) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [hdist (-d)]
      simp
  have hle1 : eVariationOn (fun t => d + γ t) (Icc a b) ≤ eVariationOn γ (Icc a b) := by
    have h := hL.lipschitzOnWith.comp_eVariationOn_le
      (s := Icc a b) (g := γ) (t := Set.univ) (by intro x _hx; trivial)
    have hcomp_fun : ((fun z : ℂ => d + z) ∘ γ) = (fun t => d + γ t) := rfl
    rw [hcomp_fun] at h
    simpa only [ENNReal.coe_one, one_mul] using h
  have hcomp : (fun z : ℂ => -d + z) ∘ (fun t => d + γ t) = γ := by
    funext t
    simp
  have hle2 : eVariationOn γ (Icc a b) ≤ eVariationOn (fun t => d + γ t) (Icc a b) := by
    have h := hLinv.lipschitzOnWith.comp_eVariationOn_le
      (s := Icc a b) (g := fun t => d + γ t) (t := Set.univ) (by intro x _hx; trivial)
    rw [hcomp] at h
    simpa only [ENNReal.coe_one, one_mul] using h
  exact le_antisymm hle1 hle2

/-- **Arc length under a complex affine map**:
`arcLength (fun t ↦ c * γ t + d) a b = ofReal ‖c‖ * arcLength γ a b`. -/
theorem arcLength_affine (c d : ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    arcLength (fun t => c * γ t + d) a b = ENNReal.ofReal ‖c‖ * arcLength γ a b := by
  have h1 : (fun t => c * γ t + d) = (fun t => d + (fun t => c * γ t) t) := by
    funext t
    rw [add_comm]
  rw [h1, arcLength_add_const, arcLength_const_mul]

end TauCeti

end

end
