/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Valuation.Basic

/-!
# The valuation of the determinant of a twisted matrix

Let `σ` be an endomorphism of a field `L` and let `v` be a valuation on `L` with `v ∘ σ = v`.
For a square matrix `b` over `L`, the map `w ↦ b * w.map σ` acts on the columns of a matrix `w` by
the semilinear map `x ↦ b * σ x`. This file computes the valuation of the determinant of the
iterates of this map, and deduces the valuation of `det b` from an eigenbasis of an iterate: if the
columns `e i` of an invertible matrix satisfy `Φ ^ r (e i) = π ^ (a i) • e i`, then
`v (det b) ^ r = v π ^ ∑ i, a i`. For a discrete valuation normalized by `v π = exp (-1)`, this
says that `v (det b)` is the `r`-th root of `exp (-∑ i, a i)`.

## Main results

* `Valuation.map_det_iterate_mul_map`: the valuation of the determinant of the `i`-th iterate of
  `w ↦ b * w.map σ` at `E` is `v (det b) ^ i * v (det E)`.
* `Valuation.map_det_pow_eq_zpow_sum`: the valuation of `det b` from an eigenbasis of an iterate.

## References

* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  Section 4.
-/

public section

namespace Valuation

variable {n L Γ : Type*} [Fintype n] [DecidableEq n] [Field L] [LinearOrderedCommGroupWithZero Γ]

/-- If `σ` preserves the valuation `v`, then the determinant of the `i`-th iterate of
`w ↦ b * w.map σ` at `E` has valuation `v (det b) ^ i * v (det E)`. -/
theorem map_det_iterate_mul_map (v : Valuation L Γ) {σ : L →+* L} (hσ : ∀ x, v (σ x) = v x)
    (b E : Matrix n n L) (i : ℕ) :
    v ((fun w : Matrix n n L ↦ b * w.map σ)^[i] E).det = v b.det ^ i * v E.det := by
  -- The determinant of an entrywise image is the image of the determinant.
  have hdet (M : Matrix n n L) : (M.map σ).det = σ M.det := by
    rw [σ.map_det, RingHom.mapMatrix_apply]
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    rw [Matrix.det_mul, hdet, map_mul, hσ, ih, pow_succ']
    exact (mul_assoc _ _ _).symm

/-- Let `σ` preserve the valuation `v` and let `π` be nonzero. If the columns of a matrix `E` with
nonzero determinant satisfy `Φ ^ r (e i) = π ^ (a i) • e i` for `Φ w = b * w.map σ`, that is,
`Φ ^ r E = E * diagonal (π ^ a)`, then `v (det b) ^ r = v π ^ ∑ i, a i`. -/
theorem map_det_pow_eq_zpow_sum (v : Valuation L Γ) {σ : L →+* L} (hσ : ∀ x, v (σ x) = v x)
    (b E : Matrix n n L) {r : ℕ} {π : L} (hπ : π ≠ 0) {a : n → ℤ} (hE : E.det ≠ 0)
    (he : (fun w : Matrix n n L ↦ b * w.map σ)^[r] E = E * Matrix.diagonal fun i ↦ π ^ a i) :
    v b.det ^ r = v π ^ (∑ i, a i) := by
  have hvπ : v π ≠ 0 := (v.ne_zero_iff).mpr hπ
  have hvE : v E.det ≠ 0 := (v.ne_zero_iff).mpr hE
  -- The product of the powers `v π ^ a i` is the power with the summed exponent.
  have hsum (s : Finset n) : ∏ i ∈ s, v π ^ a i = v π ^ (∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ hvπ, ih]
  have h1 := map_det_iterate_mul_map v hσ b E r
  rw [he] at h1
  simp only [Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, map_zpow₀] at h1
  rw [hsum Finset.univ] at h1
  refine mul_right_cancel₀ hvE ?_
  rw [← h1, mul_comm]

end Valuation
