/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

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
* `TauCeti.PDE.one_le_vertexExponent_iff`: for convex cones, `λ⁺(μ) ≥ 1` if and only if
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

/-- The vertex exponent `λ⁺` is strictly increasing in `μ` on `[0, ∞)`. -/
theorem vertexExponent_strictMonoOn (d : ℕ) : StrictMonoOn (vertexExponent d) (Ici 0) := by
  intro μ₁ hμ₁ μ₂ _hμ₂ hlt
  have hrad₁ : 0 ≤ (((d : ℝ) - 2) / 2) ^ 2 + μ₁ := add_nonneg (sq_nonneg _) hμ₁
  rw [vertexExponent, vertexExponent]
  exact add_lt_add_right (Real.sqrt_lt_sqrt hrad₁ (add_lt_add_right hlt _)) _

/-- In convex cones, the vertex exponent is at least `1` if and only if `μ ≥ d - 1`. -/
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
