/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
public import TauCeti.LinearAlgebra.Matrix.Commute

/-!
# Freeness of `1` and `g` for a regular `2 × 2` matrix

For a `2 × 2` matrix `g` over a commutative ring `R` with determinant `1` and invertible
discriminant `tr(g)² - 4`, the two matrices `1` and `g` are linearly independent over `R`: the
affine combination `α • 1 + β • g` vanishes only for `α = β = 0`. Equivalently, the map
`(α, β) ↦ α • 1 + β • g` is injective.

This is the "free on `1, g`" half of the centralizer description in
`SurfaceGroupCharacterVarieties` §0.8; the spanning half (`Commute X g ↔ ∃ α β, X = α • 1 + β • g`)
is proved separately under the same unit-discriminant hypothesis, and the two together identify
the centralizer with the free `R`-module `R · 1 ⊕ R · g`.

## Main results

* `TauCeti.scalar_add_smul_eq_zero_iff`: `α • 1 + β • g = 0 ↔ α = 0 ∧ β = 0`.
* `TauCeti.scalar_add_smul_injective`: `(α, β) ↦ α • 1 + β • g` is injective.
* `TauCeti.linearIndependent_one_g`: `![1, g]` is linearly independent over `R`.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **Freeness of `1` and `g`.** For `g : M₂(R)` with `det g = 1` and invertible discriminant
`tr(g)² - 4`, the affine combination `α • 1 + β • g` vanishes only for `α = β = 0`. -/
theorem scalar_add_smul_eq_zero_iff (g : Matrix (Fin 2) (Fin 2) R) (hg : g.det = 1)
    (h : IsUnit (g.trace ^ 2 - 4)) (α β : R) :
    α • (1 : Matrix (Fin 2) (Fin 2) R) + β • g = 0 ↔ α = 0 ∧ β = 0 := by
  constructor
  · intro hzero
    have h00 : α + β * g 0 0 = 0 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) hzero
      simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] using this
    have h01 : β * g 0 1 = 0 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) hzero
      simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] using this
    have h11 : α + β * g 1 1 = 0 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 1) hzero
      simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] using this
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using hg
    have hdisc : (g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0 = g.trace ^ 2 - 4 := by
      rw [Matrix.trace_fin_two]
      linear_combination -4 * hdet
    have hβd : β * (g 0 0 - g 1 1) = 0 := by
      linear_combination h00 - h11
    have hβdisc : β * ((g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0) = 0 := by
      linear_combination (g 0 0 - g 1 1) * hβd + 4 * g 1 0 * h01
    have hβ : β = 0 := h.mul_right_cancel (by simpa [hdisc] using hβdisc)
    have hα : α = 0 := by simpa [hβ] using h00
    exact ⟨hα, hβ⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The map `(α, β) ↦ α • 1 + β • g` is injective for a regular `g` with determinant `1`. -/
theorem scalar_add_smul_injective (g : Matrix (Fin 2) (Fin 2) R) (hg : g.det = 1)
    (h : IsUnit (g.trace ^ 2 - 4)) :
    Function.Injective fun p : R × R =>
      p.1 • (1 : Matrix (Fin 2) (Fin 2) R) + p.2 • g := by
  rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ hp
  have hz : (α₁ - α₂) • (1 : Matrix (Fin 2) (Fin 2) R) + (β₁ - β₂) • g = 0 := by
    have hEq : (α₁ - α₂) • (1 : Matrix (Fin 2) (Fin 2) R) + (β₁ - β₂) • g =
        (α₁ • (1 : Matrix (Fin 2) (Fin 2) R) + β₁ • g) - (α₂ • 1 + β₂ • g) := by
      rw [sub_smul, sub_smul]
      abel
    rw [hEq, sub_eq_zero.mpr hp]
  obtain ⟨hα, hβ⟩ := (scalar_add_smul_eq_zero_iff g hg h (α₁ - α₂) (β₁ - β₂)).mp hz
  exact Prod.ext (sub_eq_zero.mp hα) (sub_eq_zero.mp hβ)

/-- For a regular `2 × 2` matrix `g` of determinant one, the pair `![1, g]` is linearly
independent over `R`. -/
theorem linearIndependent_one_g (g : Matrix (Fin 2) (Fin 2) R) (hg : g.det = 1)
    (h : IsUnit (g.trace ^ 2 - 4)) :
    LinearIndependent R ![ (1 : Matrix (Fin 2) (Fin 2) R), g ] := by
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have hz : v 0 • (1 : Matrix (Fin 2) (Fin 2) R) + v 1 • g = 0 := by
    simpa [Fin.sum_univ_two] using hv
  obtain ⟨h0, h1⟩ := (scalar_add_smul_eq_zero_iff g hg h (v 0) (v 1)).mp hz
  intro i
  fin_cases i <;> simp [h0, h1]

end TauCeti
