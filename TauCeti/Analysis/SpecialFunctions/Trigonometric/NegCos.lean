/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The change of height `δ ↦ −cos δ`

Mathlib's `Real.cosPartialHomeomorph` is the cosine as an open partial homeomorphism from `(0, π)`
onto `(−1, 1)`. Its negative `δ ↦ −cos δ` is the strictly increasing counterpart, an open partial
homeomorphism from `(0, π)` onto `(−1, 1)` with inverse `y ↦ arccos(−y)`
(`TauCeti.negCosPartialHomeomorph`). Composing `Real.cosPartialHomeomorph` with negation would give
the target `{y | −y ∈ (−1, 1)}`, equal to `(−1, 1)` only propositionally, so the map is defined
directly.

## Main results

* `Real.cosPartialHomeomorph_apply`, `Real.cosPartialHomeomorph_symm_apply` — Mathlib's
  `Real.cosPartialHomeomorph` is `cos`, with inverse `arccos`.
* `TauCeti.negCosPartialHomeomorph` — `δ ↦ −cos δ` from `(0, π)` onto `(−1, 1)`, with its
  coercion, inverse, source and target lemmas.
* `TauCeti.contDiff_negCosPartialHomeomorph` — it is smooth.
* `TauCeti.hasDerivAt_negCosPartialHomeomorph`, `TauCeti.deriv_negCosPartialHomeomorph` — its
  derivative at `δ` is `sin δ`.
* `TauCeti.deriv_negCosPartialHomeomorph_pos` — the derivative is positive on `(0, π)`.
-/

public section

noncomputable section

open Set

/-- Mathlib's `Real.cosPartialHomeomorph` is the cosine. -/
theorem Real.cosPartialHomeomorph_apply (δ : ℝ) : Real.cosPartialHomeomorph δ = Real.cos δ :=
  (rfl)

/-- The inverse of Mathlib's `Real.cosPartialHomeomorph` is the arccosine. -/
theorem Real.cosPartialHomeomorph_symm_apply (v : ℝ) :
    Real.cosPartialHomeomorph.symm v = Real.arccos v :=
  (rfl)

namespace TauCeti

/-- The change of height `δ ↦ −cos δ`, as an open partial homeomorphism from `(0, π)` onto
`(−1, 1)`, with inverse `y ↦ arccos(−y)`. -/
def negCosPartialHomeomorph : OpenPartialHomeomorph ℝ ℝ where
  toFun δ := -Real.cos δ
  invFun y := Real.arccos (-y)
  source := Ioo 0 Real.pi
  target := Ioo (-1) 1
  map_source' δ hδ := by
    have h : Real.cos δ ∈ Ioo (-1) 1 := Real.cosPartialHomeomorph.map_source hδ
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  map_target' y hy :=
    ⟨Real.arccos_pos.2 (by linarith [hy.1]), Real.arccos_lt_pi.2 (by linarith [hy.2])⟩
  left_inv' δ hδ := by simpa using Real.arccos_cos hδ.1.le hδ.2.le
  right_inv' y hy := by
    simp [Real.cos_arccos (by linarith [hy.2] : (-1 : ℝ) ≤ -y) (by linarith [hy.1])]
  open_source := isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := Real.continuous_cos.neg.continuousOn
  continuousOn_invFun := (Real.continuous_arccos.comp continuous_neg).continuousOn

@[simp]
theorem negCosPartialHomeomorph_apply (δ : ℝ) : negCosPartialHomeomorph δ = -Real.cos δ :=
  (rfl)

theorem coe_negCosPartialHomeomorph : ⇑negCosPartialHomeomorph = fun δ => -Real.cos δ :=
  funext negCosPartialHomeomorph_apply

@[simp]
theorem negCosPartialHomeomorph_symm_apply (y : ℝ) :
    negCosPartialHomeomorph.symm y = Real.arccos (-y) :=
  (rfl)

@[simp]
theorem negCosPartialHomeomorph_source : negCosPartialHomeomorph.source = Ioo 0 Real.pi :=
  (rfl)

@[simp]
theorem negCosPartialHomeomorph_target : negCosPartialHomeomorph.target = Ioo (-1) 1 :=
  (rfl)

/-- The change of height `δ ↦ −cos δ` is smooth. -/
theorem contDiff_negCosPartialHomeomorph {n : WithTop ℕ∞} :
    ContDiff ℝ n negCosPartialHomeomorph := by
  rw [coe_negCosPartialHomeomorph]
  exact Real.contDiff_cos.neg

/-- The change of height `δ ↦ −cos δ` has derivative `sin δ`. -/
theorem hasDerivAt_negCosPartialHomeomorph (δ : ℝ) :
    HasDerivAt negCosPartialHomeomorph (Real.sin δ) δ := by
  rw [coe_negCosPartialHomeomorph, ← neg_neg (Real.sin δ)]
  exact (Real.hasDerivAt_cos δ).fun_neg

/-- The change of height `δ ↦ −cos δ` has derivative `sin δ`. -/
@[simp]
theorem deriv_negCosPartialHomeomorph (δ : ℝ) :
    deriv negCosPartialHomeomorph δ = Real.sin δ :=
  (hasDerivAt_negCosPartialHomeomorph δ).deriv

/-- The change of height `δ ↦ −cos δ` has positive derivative on `(0, π)`. -/
theorem deriv_negCosPartialHomeomorph_pos {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    0 < deriv negCosPartialHomeomorph δ := by
  rw [deriv_negCosPartialHomeomorph]
  exact Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2

end TauCeti
