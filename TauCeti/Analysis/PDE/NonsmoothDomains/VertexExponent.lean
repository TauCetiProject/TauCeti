/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# The vertex exponent of the Laplacian

A cross-section eigenvalue `μ ≥ 0` of the Laplacian near a vertex of a domain in `ℝ^d` produces
homogeneous harmonic functions `r^λ φ(θ)` with exponent `λ` a root of `λ (λ + d - 2) = μ`. The
larger (nonnegative) root is the vertex exponent
`λ⁺(μ) = -(d - 2) / 2 + √(((d - 2) / 2)² + μ)`
(`TauCeti.PDE.vertexExponent`), which is strictly positive when `μ > 0`.

The results below collect the algebra of this exponent used by the vertex regularity criteria of
Kondratiev's theory:

* `TauCeti.PDE.vertexExponent_mul_add`: `λ⁺(μ)` solves `λ (λ + d - 2) = μ`;
* `TauCeti.PDE.vertexExponent_strictMonoOn`: `λ⁺` is strictly increasing on `[0, ∞)`;
* `TauCeti.PDE.vertexExponent_nonneg`, `TauCeti.PDE.vertexExponent_pos`: `λ⁺(μ) ≥ 0` for
  `μ ≥ 0` and `λ⁺(μ) > 0` for `μ > 0`;
* `TauCeti.PDE.vertexExponent_zero`: for `d ≥ 2`, `λ⁺(0) = 0`;
* `TauCeti.PDE.eq_vertexExponent_of_mul_add`: a root `λ ≥ -(d - 2) / 2` of
  `λ (λ + d - 2) = μ` is `λ⁺(μ)`;
* `TauCeti.PDE.one_le_vertexExponent_iff`: for `μ ≥ 0`, `λ⁺(μ) ≥ 1` if and only if
  `μ ≥ d - 1`;
* `TauCeti.PDE.half_lt_vertexExponent_three_iff`: in dimension `3`, `λ⁺(μ) > 1 / 2` if and only
  if `μ > 3 / 4`.

## References

* V. A. Kozlov, V. G. Maz'ya, J. Rossmann, *Elliptic Boundary Value Problems in Domains with
  Point Singularities*, Mathematical Surveys and Monographs 52, American Mathematical Society,
  1997, Chapter 2.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Pitman, 1985, Chapter 4.
-/

public section

noncomputable section

open Set

namespace TauCeti.PDE

/-- The larger (nonnegative) vertex exponent of the Laplacian in dimension `d` for a cross-section
eigenvalue `μ ≥ 0`:
`λ⁺(μ) = -(d - 2) / 2 + √(((d - 2) / 2)² + μ)`. It is strictly positive when `μ > 0`. -/
def vertexExponent (d : ℕ) (μ : ℝ) : ℝ :=
  -((d : ℝ) - 2) / 2 + Real.sqrt ((((d : ℝ) - 2) / 2) ^ 2 + μ)

/-- The defining formula of the vertex exponent. -/
theorem vertexExponent_def (d : ℕ) (μ : ℝ) :
    vertexExponent d μ = -((d : ℝ) - 2) / 2 + Real.sqrt ((((d : ℝ) - 2) / 2) ^ 2 + μ) :=
  (rfl)

/-- The vertex exponent `λ⁺(μ)` solves `λ (λ + d - 2) = μ`. -/
@[simp] theorem vertexExponent_mul_add (d : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    vertexExponent d μ * (vertexExponent d μ + d - 2) = μ := by
  have hrad : 0 ≤ (((d : ℝ) - 2) / 2) ^ 2 + μ := add_nonneg (sq_nonneg _) hμ
  rw [vertexExponent]
  linear_combination Real.sq_sqrt hrad

/-- The vertex exponent is nonnegative for `μ ≥ 0`. -/
@[simp] theorem vertexExponent_nonneg (d : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ vertexExponent d μ := by
  have hrad : 0 ≤ (((d : ℝ) - 2) / 2) ^ 2 + μ := add_nonneg (sq_nonneg _) hμ
  have hsqrt : |((d : ℝ) - 2) / 2| ≤ Real.sqrt ((((d : ℝ) - 2) / 2) ^ 2 + μ) :=
    (Real.le_sqrt (abs_nonneg _) hrad).2 (by rw [sq_abs]; linarith)
  have hneg : -((d : ℝ) - 2) / 2 = -(((d : ℝ) - 2) / 2) := by ring
  rw [vertexExponent, hneg, add_comm, ← sub_eq_add_neg]
  exact sub_nonneg.mpr (le_trans (le_abs_self _) hsqrt)

/-- The vertex exponent is strictly positive for `μ > 0`. -/
@[simp] theorem vertexExponent_pos (d : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    0 < vertexExponent d μ := by
  have hsqrt : |((d : ℝ) - 2) / 2| < Real.sqrt ((((d : ℝ) - 2) / 2) ^ 2 + μ) :=
    (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; linarith)
  have hneg : -((d : ℝ) - 2) / 2 = -(((d : ℝ) - 2) / 2) := by ring
  rw [vertexExponent, hneg, add_comm, ← sub_eq_add_neg]
  exact sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) hsqrt)

/-- For `d ≥ 2`, the zero eigenvalue has vertex exponent zero. -/
@[simp] theorem vertexExponent_zero {d : ℕ} (hd : 2 ≤ d) : vertexExponent d 0 = 0 := by
  have hc : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [vertexExponent_def, add_zero, Real.sqrt_sq hc]
  ring

/-- A root `λ ≥ -(d - 2) / 2` of `λ (λ + d - 2) = μ` is the vertex exponent `λ⁺(μ)`. -/
theorem eq_vertexExponent_of_mul_add (d : ℕ) {μ l : ℝ}
    (hl : -((d : ℝ) - 2) / 2 ≤ l) (hroot : l * (l + (d : ℝ) - 2) = μ) :
    l = vertexExponent d μ := by
  let c : ℝ := ((d : ℝ) - 2) / 2
  have hl' : -c ≤ l := by dsimp [c]; linarith
  have hy : 0 ≤ l + c := by linarith
  have hrad : c ^ 2 + μ = (l + c) ^ 2 := by
    have hμeq : μ = l * (l + (d : ℝ) - 2) := hroot.symm
    rw [hμeq]
    dsimp [c]
    ring
  rw [vertexExponent_def, show ((d : ℝ) - 2) / 2 = c from rfl, hrad, Real.sqrt_sq hy]
  ring

/-- The vertex exponent `λ⁺` is strictly increasing in `μ` on `[0, ∞)`. -/
theorem vertexExponent_strictMonoOn (d : ℕ) : StrictMonoOn (vertexExponent d) (Ici 0) := by
  intro μ₁ hμ₁ μ₂ _hμ₂ hlt
  have hrad₁ : 0 ≤ (((d : ℝ) - 2) / 2) ^ 2 + μ₁ := add_nonneg (sq_nonneg _) hμ₁
  rw [vertexExponent, vertexExponent]
  exact add_lt_add_right (Real.sqrt_lt_sqrt hrad₁ (add_lt_add_right hlt _)) _

/-- For `μ ≥ 0`, the vertex exponent is at least `1` if and only if `d - 1 ≤ μ`. -/
@[simp] theorem one_le_vertexExponent_iff (d : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    1 ≤ vertexExponent d μ ↔ (d : ℝ) - 1 ≤ μ := by
  have hrad : 0 ≤ (((d : ℝ) - 2) / 2) ^ 2 + μ := add_nonneg (sq_nonneg _) hμ
  have ha : 0 ≤ 1 + ((d : ℝ) - 2) / 2 := by
    have h : (1 : ℝ) + ((d : ℝ) - 2) / 2 = (d : ℝ) / 2 := by ring
    rw [h]
    positivity
  rw [vertexExponent, neg_div, ← sub_eq_neg_add, le_sub_iff_add_le]
  rw [Real.le_sqrt ha hrad]
  constructor <;> intro h <;> linarith

/-- In dimension `3`, the vertex exponent is greater than `1 / 2` if and only if `μ > 3 / 4`. -/
@[simp] theorem half_lt_vertexExponent_three_iff {μ : ℝ} :
    (2 : ℝ)⁻¹ < vertexExponent 3 μ ↔ 3 / 4 < μ := by
  rw [vertexExponent, neg_div, ← sub_eq_neg_add, lt_sub_iff_add_lt]
  norm_num
  rw [Real.lt_sqrt zero_le_one]
  constructor <;> intro h <;> linarith

end TauCeti.PDE
