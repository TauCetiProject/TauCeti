/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Grassmannian.Presentation

/-!
# Pieri and Giambelli in the `2 × 2` rectangle, and the projective line

Checks of the results of
`TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Grassmannian.Pieri` and
`TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Grassmannian.Presentation` in the smallest cases.
For every family `σ` indexed by the diagrams in the `2 × 2` rectangle and satisfying the Pieri rule
for horizontal strips with special elements `c₁, c₂`, as do the Schubert classes of the Grassmannian
of planes in `ℂ⁴`:

* `σ_{(1)} = c₁`, `σ_{(2)} = c₂` and `σ_{(1, 1)} = c₁² - c₂`;
* `σ_{(1)}² = σ_{(2)} + σ_{(1, 1)}`.

For the `1 × 1` rectangle, the case of the projective line, the presentation is `R[e₁] ⧸ (e₁²)`.
-/

public section

namespace TauCeti.Examples

open MvPolynomial YoungDiagram

variable {A : Type*} [CommRing A] {σ : Set.Iic (rect 2 2) → A} {c : Fin 2 → A}

/-- `σ_{(1)} = c₁`. -/
theorem apply_rect_one_one (h : IsGrassmannianRowPieri σ c) :
    σ ⟨rect 1 1, le_rect_iff.mpr (by simp)⟩ = c 0 := by
  rw [h.eq_det _ (r := 1) (by simp), Matrix.det_unique]
  simpa using elementaryCoefficient_succ c 0

/-- `σ_{(2)} = c₂`. -/
theorem apply_rect_one_two (h : IsGrassmannianRowPieri σ c) :
    σ ⟨rect 1 2, le_rect_iff.mpr (by simp)⟩ = c 1 := by
  rw [h.eq_det _ (r := 1) (by simp), Matrix.det_unique]
  simpa using elementaryCoefficient_succ c 1

/-- `σ_{(1, 1)} = c₁² - c₂`. -/
theorem apply_rect_two_one (h : IsGrassmannianRowPieri σ c) :
    σ ⟨rect 2 1, le_rect_iff.mpr (by simp)⟩ = c 0 ^ 2 - c 1 := by
  have h1 : elementaryCoefficient c 1 = c 0 := by simpa using elementaryCoefficient_succ c 0
  have h2 : elementaryCoefficient c 2 = c 1 := by simpa using elementaryCoefficient_succ c 1
  rw [h.eq_det _ (r := 2) (by simp), Matrix.det_fin_two]
  simp [h1, h2, sq]

/-- `σ_{(1)}² = σ_{(2)} + σ_{(1, 1)}`. -/
example (h : IsGrassmannianRowPieri σ c) :
    σ ⟨rect 1 1, le_rect_iff.mpr (by simp)⟩ ^ 2 =
      σ ⟨rect 1 2, le_rect_iff.mpr (by simp)⟩ + σ ⟨rect 2 1, le_rect_iff.mpr (by simp)⟩ := by
  rw [apply_rect_one_one h, apply_rect_one_two h, apply_rect_two_one h]
  ring

/-- For the `1 × 1` rectangle the ideal of relations is `(e₁²)`. -/
example (R : Type*) [CommRing R] :
    Ideal.span (Set.range fun j : Fin 1 ↦ hsymmOfEsymm 1 R (1 + j + 1)) =
      Ideal.span {(X 0 : MvPolynomial (Fin 1) R) ^ 2} := by
  simp

end TauCeti.Examples
