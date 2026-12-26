/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Convex.Subdifferential.MaximalMonotone

import TauCeti.Analysis.InnerProductSpace.Minty

/-!
# Checks: monotone and cyclically monotone sets on the line and in the plane

On `ℝ` the maximal monotone sets are the graphs of the subdifferentials of proper lower
semicontinuous convex functions, and the graph of `x ↦ -x` is not monotone
(`not_isMonotoneSet_graph_neg`).

In the plane, here `ℂ` with its real inner product, let `rotationGraph` be the graph of `x ↦ i x`.
It is maximal monotone (`maximal_isMonotoneSet_rotationGraph`), but it is not cyclically monotone
(`not_isCyclicallyMonotone_rotationGraph`): on the cycle `1, i, -1, -i`, giving each point the image
of the previous one raises the sum of the inner products from `0` to `4`. So it is the graph of no
subdifferential (`rotationGraph_ne_subdifferential`), and the hypothesis on the dimension in
`TauCeti.maximal_isMonotoneSet_iff_exists_subdifferential_of_rank_le_one` cannot be weakened to
dimension at most two.
-/

public section

open Complex
open scoped RealInnerProductSpace

namespace TauCeti.Examples.CyclicallyMonotone

/-- On `ℝ` the maximal monotone sets are the subdifferential graphs of proper lower semicontinuous
convex functions. -/
example (Γ : Set (ℝ × ℝ)) :
    Maximal (IsMonotoneSet (innerₗ ℝ)) Γ ↔
      ∃ f : ℝ → EReal, Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} ∧ (∀ x, f x ≠ ⊥) ∧
        (∃ x, f x ≠ ⊤) ∧ LowerSemicontinuous f ∧
        Γ = {p : ℝ × ℝ | p.2 ∈ subdifferential (innerₗ ℝ) f p.1} :=
  maximal_isMonotoneSet_iff_exists_subdifferential_of_rank_le_one (Module.rank_self ℝ).le Γ

/-- The graph of `x ↦ -x` on `ℝ` is not monotone. -/
theorem not_isMonotoneSet_graph_neg : ¬ IsMonotoneSet (innerₗ ℝ) {p : ℝ × ℝ | p.2 = -p.1} := by
  intro h
  have h01 := h.nonneg (p := (1, -1)) (q := (0, 0)) rfl (by simp)
  norm_num [innerₗ_apply_apply] at h01

/-- The graph of the rotation `x ↦ i x` of the plane `ℂ` by a right angle. -/
def rotationGraph : Set (ℂ × ℂ) := {p | p.2 = I * p.1}

theorem mem_rotationGraph_iff {p : ℂ × ℂ} : p ∈ rotationGraph ↔ p.2 = I * p.1 := Iff.rfl

/-- The graph of the rotation of the plane by a right angle is maximal monotone. -/
theorem maximal_isMonotoneSet_rotationGraph : Maximal (IsMonotoneSet (innerₗ ℂ)) rotationGraph := by
  refine maximal_isMonotoneSet_of_forall_exists (isMonotoneSet_iff.2 fun p hp q hq ↦ ?_)
    fun z ↦ ?_
  · have horth (v : ℂ) : ⟪v, I * v⟫ = 0 := real_inner_I_smul_self ℂ v
    rw [mem_rotationGraph_iff] at hp hq
    rw [hp, hq, ← mul_sub, innerₗ_apply_apply, horth]
  · have h : (1 + I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    refine ⟨z / (1 + I), mem_rotationGraph_iff.2 ?_⟩
    field_simp
    ring

/-- The graph of the rotation of the plane by a right angle is not cyclically monotone. -/
theorem not_isCyclicallyMonotone_rotationGraph :
    ¬ IsCyclicallyMonotone (pairingCost (innerₗ ℂ)) rotationGraph := by
  intro h
  have hle := (isCyclicallyMonotone_pairingCost_iff _).1 h 4 ![1, I, -1, -I] ![I, -1, -I, 1]
    (fun i ↦ by fin_cases i <;> simp [mem_rotationGraph_iff]) (finRotate 4).symm
  norm_num [Fin.sum_univ_four, Complex.inner] at hle

/-- The graph of the rotation of the plane by a right angle is the graph of no subdifferential. -/
theorem rotationGraph_ne_subdifferential (f : ℂ → EReal) :
    rotationGraph ≠ {p : ℂ × ℂ | p.2 ∈ subdifferential (innerₗ ℂ) f p.1} := fun h ↦
  not_isCyclicallyMonotone_rotationGraph (h ▸ isCyclicallyMonotone_pairingCost_subdifferential _ f)

end TauCeti.Examples.CyclicallyMonotone
