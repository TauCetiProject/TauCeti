/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic

/-!
# Reflection on the lower modular strip

The reflection `z ↦ conj z - I` exchanges the edges of `-1 ≤ im z ≤ 0` and fixes the midline.
Adding the reflected conjugate of a bounded holomorphic function gives conjugate boundary
values and real values on the midline. This reconstructs modular coefficients from their
regularized extensions.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, §§3–4.
-/

open Complex Set
open scoped ComplexConjugate

namespace TauCeti.Modular

/-- The midline reflection preserves the closed strip. -/
public theorem mapsTo_reflection_closedStrip :
    MapsTo (fun z : ℂ => conj z - I) {z | -1 ≤ z.im ∧ z.im ≤ 0}
      {z | -1 ≤ z.im ∧ z.im ≤ 0} := by
  rintro z ⟨h₁, h₂⟩
  simp only [mem_ofPred_eq, sub_im, conj_im, I_im]
  constructor <;> linarith

/-- The midline reflection preserves the open strip. -/
public theorem mapsTo_reflection_openStrip :
    MapsTo (fun z : ℂ => conj z - I) {z | -1 < z.im ∧ z.im < 0}
      {z | -1 < z.im ∧ z.im < 0} := by
  rintro z ⟨h₁, h₂⟩
  simp only [mem_ofPred_eq, sub_im, conj_im, I_im]
  constructor <;> linarith

end TauCeti.Modular

open TauCeti.Modular

/-- Conjugating the reflected function preserves holomorphy in the strip. -/
public theorem DifferentiableOn.modularStrip_reflection {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g {z : ℂ | -1 < z.im ∧ z.im < 0}) :
    DifferentiableOn ℂ (fun z => conj (g (conj z - I))) {z : ℂ | -1 < z.im ∧ z.im < 0} := by
  let D := {z : ℂ | -1 < z.im ∧ z.im < 0}
  have h : MapsTo (fun z : ℂ => z - I) (conj '' D) D :=
    mapsTo_image_iff.mpr mapsTo_reflection_openStrip
  simpa only [D, image_image, conj_conj, image_id', Function.comp_def, id_eq] using
    TauCeti.differentiableOn_conj_conj (hd.comp (differentiableOn_id.sub_const I) h)

/-- Adding the reflected conjugate of a bounded strip function realizes the prescribed
sum on the real axis, its conjugate on the lower edge and real values on the midline. -/
public theorem ContinuousOn.exists_modularStrip_reflected_extension
    {g : ℂ → ℂ} {a : ℝ → ℂ}
    (hc : ContinuousOn g {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0})
    (hb : Bornology.IsBounded (g '' {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0}))
    (hd : DifferentiableOn ℂ g {z : ℂ | -1 < z.im ∧ z.im < 0})
    (hs : ∀ t : ℝ, g t + conj (g (t - I)) = a t) :
    ∃ f : ℂ → ℂ,
      ContinuousOn f {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0} ∧
      Bornology.IsBounded (f '' {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0}) ∧
      DifferentiableOn ℂ f {z : ℂ | -1 < z.im ∧ z.im < 0} ∧
      (∀ t : ℝ, f t = a t) ∧
      (∀ t : ℝ, f (t - I) = conj (a t)) ∧
      (∀ t : ℝ, (f (t - I / 2)).im = 0) := by
  refine ⟨fun z => g z + conj (g (conj z - I)), ?_, ?_, hd.add hd.modularStrip_reflection,
    ?_, ?_, ?_⟩
  · exact hc.add (continuous_conj.comp_continuousOn
      (hc.comp (continuous_conj.sub continuous_const).continuousOn mapsTo_reflection_closedStrip))
  · refine (hb.add (Complex.isometry_conj.lipschitzWith.isBounded_image hb)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact Set.add_mem_add (mem_image_of_mem g hz)
      (mem_image_of_mem conj (mem_image_of_mem g (mapsTo_reflection_closedStrip hz)))
  · intro t
    simp only [conj_ofReal, hs t]
  · intro t
    have h : conj ((t : ℂ) - I) - I = t := by simp
    simp only [h, ← hs t, map_add, conj_conj, add_comm]
  · intro t
    have hfix : conj ((t : ℂ) - I / 2) - I = t - I / 2 := by
      apply Complex.ext <;> norm_num [map_ofNat]
    simp only [hfix, add_im, conj_im, add_neg_cancel]
