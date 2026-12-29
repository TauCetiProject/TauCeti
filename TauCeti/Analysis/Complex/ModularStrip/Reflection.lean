/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-!
# Reflection on the lower modular strip

Reflection across the midline exchanges the two edges. Adding the reflected conjugate
recovers the sum of the boundary values on the real axis when the lower values are real.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, §§3–4.
-/

open Complex Set
open scoped ComplexConjugate

namespace TauCeti.Modular

/-- The midline reflection preserves the closed strip. -/
public theorem reflection_mapsTo :
    MapsTo (fun z : ℂ => conj z - I) {z | -1 ≤ z.im ∧ z.im ≤ 0}
      {z | -1 ≤ z.im ∧ z.im ≤ 0} := by
  rintro z ⟨h₁, h₂⟩
  simp only [mem_ofPred_eq, sub_im, conj_im, I_im]
  constructor <;> linarith

/-- The midline reflection preserves the open strip. -/
public theorem reflection_mapsTo_open :
    MapsTo (fun z : ℂ => conj z - I) {z | -1 < z.im ∧ z.im < 0}
      {z | -1 < z.im ∧ z.im < 0} := by
  rintro z ⟨h₁, h₂⟩
  simp only [mem_ofPred_eq, sub_im, conj_im, I_im]
  constructor <;> linarith

/-- Conjugating the reflected function preserves holomorphy in the strip. -/
public theorem differentiableOn_reflection {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g {z : ℂ | -1 < z.im ∧ z.im < 0}) :
    DifferentiableOn ℂ (fun z => conj (g (conj z - I))) {z : ℂ | -1 < z.im ∧ z.im < 0} := by
  rintro z ⟨h₁, h₂⟩
  have ho : IsOpen {w : ℂ | -1 < w.im ∧ w.im < 0} :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have hz : -1 < (conj z - I).im ∧ (conj z - I).im < 0 :=
    reflection_mapsTo_open (x := z) ⟨h₁, h₂⟩
  exact ((differentiableAt_conj_conj_iff (x := z) (f := fun w => g (w - I))).mpr
    ((hd.differentiableAt (ho.mem_nhds hz)).comp (conj z)
      (differentiableAt_id.sub_const I))).differentiableWithinAt

/-- Add the reflected conjugate of a bounded strip function with real values on the
lower edge. The sum realizes conjugate boundary data and is real on the midline. -/
public theorem exists_reflected_extension {g : ℂ → ℂ} {a : ℝ → ℂ}
    (hc : ContinuousOn g {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0})
    (hb : Bornology.IsBounded (g '' {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0}))
    (hd : DifferentiableOn ℂ g {z : ℂ | -1 < z.im ∧ z.im < 0})
    (hs : ∀ t : ℝ, g t + g (t - I) = a t)
    (hr : ∀ t : ℝ, (g (t - I)).im = 0) :
    ∃ f : ℂ → ℂ,
      ContinuousOn f {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0} ∧
      Bornology.IsBounded (f '' {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0}) ∧
      DifferentiableOn ℂ f {z : ℂ | -1 < z.im ∧ z.im < 0} ∧
      (∀ t : ℝ, f t = a t) ∧
      (∀ t : ℝ, f (t - I) = conj (a t)) ∧
      (∀ t : ℝ, (f (t - I / 2)).im = 0) := by
  refine ⟨fun z => g z + conj (g (conj z - I)), ?_, ?_, hd.add (differentiableOn_reflection hd),
    ?_, ?_, ?_⟩
  · exact hc.add (continuous_conj.comp_continuousOn
      (hc.comp (continuous_conj.sub continuous_const).continuousOn reflection_mapsTo))
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
    refine isBounded_iff_forall_norm_le.mpr ⟨C + C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine (norm_add_le _ _).trans (add_le_add (hC _ (mem_image_of_mem g hz)) ?_)
    rw [norm_conj]
    exact hC _ (mem_image_of_mem g (reflection_mapsTo hz))
  · intro t
    dsimp only
    rw [conj_ofReal, conj_eq_iff_im.mpr (hr t), hs]
  · intro t
    dsimp only
    rw [map_sub, conj_ofReal, conj_I, sub_neg_eq_add, add_sub_cancel_right, ← hs, map_add,
      conj_eq_iff_im.mpr (hr t), add_comm]
  · intro t
    dsimp only
    have hfix : conj ((t : ℂ) - I / 2) - I = t - I / 2 := by
      apply Complex.ext <;> simp only [sub_re, sub_im, conj_re, conj_im, I_re, I_im,
        div_ofNat_re, div_ofNat_im, ofReal_im] <;> norm_num
    rw [hfix, add_im, conj_im, add_neg_cancel]

end TauCeti.Modular
