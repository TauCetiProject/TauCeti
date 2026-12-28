/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Topology.Baire.BaireOne
import TauCeti.Topology.Order.ProjIcc

/-!
# Arctangent and the first Baire class

A real-valued function `f` on a topological space is of the first Baire class if and only if
`Real.arctan ∘ f` is (`TauCeti.isBaireOne_arctan_comp_iff`). Since arctangent is bounded,
this lets us prove that `f` is of the first Baire class by treating the bounded case.

To obtain continuous approximants of `f`, project the continuous approximants of
`Real.arctan ∘ f` onto expanding closed subintervals of `(-π/2, π/2)` before applying tangent.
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
  · have ht := continuousOn_tan_Ioo.mono (Icc_subset_Ioo (neg_lt_neg (ha n).2) (ha n).2)
    exact (ht.comp_projIcc (neg_le_self (ha n).1.le)).comp (hg n)
  have hclamp : Tendsto (fun n ↦ (clamp n (g n x) : ℝ)) atTop (𝓝 (arctan (f x))) :=
    hlimA.neg.projIcc hlimA (fun n ↦ neg_le_self (ha n).1.le)
      (mem_Icc_of_Ioo (arctan_mem_Ioo (f x))) (hlim x)
  exact (tanPartialHomeomorph.symm.tendsto_symm (mem_univ (f x))).comp hclamp

end TauCeti
