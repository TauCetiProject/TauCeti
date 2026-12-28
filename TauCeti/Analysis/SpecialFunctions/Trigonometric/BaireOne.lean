/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Topology.Baire.BaireOne
import Mathlib.Topology.Order.ProjIcc

/-!
# Arctangent and the first Baire class

To recover a function from its arctangent, project the continuous approximants onto expanding
closed subintervals of `(-π/2, π/2)` before applying the tangent.
-/

public section

open Filter Set Topology Real

namespace TauCeti

/-- A real function `f` on a topological space is of the first Baire class exactly when
`Real.arctan ∘ f` is. -/
@[simp] theorem isBaireOne_arctan_comp_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} :
    IsBaireOne (arctan ∘ f) ↔ IsBaireOne f := by
  refine ⟨fun h ↦ ?_, continuous_arctan.comp_isBaireOne⟩
  obtain ⟨g, hg, hlim⟩ := isBaireOne_iff.1 h
  obtain ⟨a, _, ha, hlimA⟩ := exists_seq_strictMono_tendsto' pi_div_two_pos
  let clamp (n : ℕ) := projIcc (-a n) (a n) (neg_le_self (ha n).1.le)
  refine isBaireOne_iff.2 ⟨fun n x ↦ tan (clamp n (g n x)), fun n ↦ ?_, fun x ↦ ?_⟩
  · exact continuousOn_tan_Ioo.comp_continuous
      (continuous_subtypeVal.comp (continuous_projIcc.comp (hg n))) fun x ↦
        Icc_subset_Ioo (neg_lt_neg (ha n).2) (ha n).2 (clamp n (g n x)).property
  have hclamp : Tendsto (fun n ↦ (clamp n (g n x) : ℝ)) atTop (𝓝 (arctan (f x))) := by
    simp only [clamp, coe_projIcc]
    have := hlimA.neg.max (hlimA.min (hlim x))
    rwa [Function.comp_apply, min_eq_right (arctan_lt_pi_div_two _).le,
      max_eq_right (neg_pi_div_two_lt_arctan _).le] at this
  have htan : ContinuousAt tan (arctan (f x)) :=
    continuousOn_tan_Ioo.continuousAt (isOpen_Ioo.mem_nhds (arctan_mem_Ioo _))
  rw [← tan_arctan (f x)]
  exact htan.tendsto.comp hclamp

end TauCeti
