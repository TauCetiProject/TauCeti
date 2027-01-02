/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The total operation of a family satisfying the Cartan formula

Let `T i`, for `i : ℕ`, be additive maps between rings, such as the Steenrod squares or the reduced
powers on a cohomology ring. They satisfy the *Cartan formula* if
`T s (x y) = ∑_(i + j = s) T i x * T j y`. This means that the *total operation*
`x ↦ ∑_i T i x X^i`, with values in power series, is multiplicative (`TauCeti.totalOperation`).

Let `A` be a subset of a ring `R` which contains a unit `u`, such that `A` and `u⁻¹` generate `R`.
Then an additive and multiplicative map out of `R` is determined by its values on `A`, and so is
therefore a family of operators which satisfies the Cartan formula. This is how the Steenrod
operations on the Tate cohomology of a group of prime order are determined by their values in
degrees one and two.

## Main definitions

* `TauCeti.totalOperation`: the multiplicative additive map `x ↦ ∑_i T i x X^i`.

## Main results

* `TauCeti.eq_of_cartan_of_closure_eq_top`: families of operators which satisfy the Cartan formula
  agree if they agree on a set `A` which contains a unit `u`, such that `A` and `u⁻¹` generate the
  ring.

## References

* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies 50
  (1962), Chapters I and VI.
-/

public section

noncomputable section

namespace TauCeti

open Finset PowerSeries

/-- The *total operation* `x ↦ ∑_i T i x X^i` of a family of additive operators `T i` which satisfy
the Cartan formula. It is additive and multiplicative. It preserves `1` if and only if `T 0 1 = 1`
and `T i 1 = 0` for all `i > 0`, which is not assumed. -/
def totalOperation {R S : Type*} [NonUnitalNonAssocSemiring R] [Semiring S] (T : ℕ → R →+ S)
    (hT : ∀ s x y, T s (x * y) = ∑ ij ∈ antidiagonal s, T ij.1 x * T ij.2 y) : R →ₙ+* S⟦X⟧ where
  toFun x := .mk fun i ↦ T i x
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := by ext s; simp [coeff_mul, hT]

/-- The coefficients of the total operation are the operators `T i`. -/
@[simp]
theorem coeff_totalOperation {R S : Type*} [NonUnitalNonAssocSemiring R] [Semiring S]
    (T : ℕ → R →+ S) (hT : ∀ s x y, T s (x * y) = ∑ ij ∈ antidiagonal s, T ij.1 x * T ij.2 y)
    (s : ℕ) (x : R) : coeff s (totalOperation T hT x) = T s x :=
  (coeff_mk s fun i ↦ T i x :)

/-- **Operators which satisfy the Cartan formula are determined by their values on a set `A`** which
contains a unit `u`, if `A` and `u⁻¹` generate the ring. Let `T i` and `T' i` be additive maps
`R → S` which satisfy the Cartan formula and agree on `A`. Then `T i = T' i` for all `i`. -/
theorem eq_of_cartan_of_closure_eq_top {R S : Type*} [Ring R] [Semiring S] {T T' : ℕ → R →+ S}
    (hT : ∀ s x y, T s (x * y) = ∑ ij ∈ antidiagonal s, T ij.1 x * T ij.2 y)
    (hT' : ∀ s x y, T' s (x * y) = ∑ ij ∈ antidiagonal s, T' ij.1 x * T' ij.2 y)
    {u : Rˣ} {A : Set R} (hu : ↑u ∈ A) (hA : Subring.closure (insert ↑u⁻¹ A) = ⊤)
    (h : ∀ x ∈ A, ∀ s, T s x = T' s x) (s : ℕ) : T s = T' s := by
  let f := totalOperation T hT
  let f' := totalOperation T' hT'
  have hf (x : R) (hx : x ∈ A) : f x = f' x := PowerSeries.ext fun i ↦ by simp [f, f', h x hx]
  -- The total operations need not preserve `1`, but as they agree on `u`, they agree on `1`.
  have h₁ : f 1 = f' 1 := by
    calc f 1 = f ↑u⁻¹ * f' u * f' 1 := by
          rw [mul_assoc, ← map_mul f', mul_one, ← hf u hu, ← map_mul, u.inv_mul]
      _ = f 1 * (f u * f' ↑u⁻¹) := by
          rw [← hf u hu, ← map_mul, u.inv_mul, ← u.mul_inv, map_mul f', ← hf u hu]
      _ = f' 1 := by rw [← mul_assoc, ← map_mul f, one_mul, hf u hu, ← map_mul, u.mul_inv]
  -- Hence they agree on the inverse of `u`.
  have hv : f ↑u⁻¹ = f' ↑u⁻¹ := by
    calc f ↑u⁻¹ = f ↑u⁻¹ * (f' u * f' ↑u⁻¹) := by
          rw [← map_mul f', u.mul_inv, ← h₁, ← map_mul, mul_one]
      _ = f' ↑u⁻¹ := by
          rw [← mul_assoc, ← hf u hu, ← map_mul f, u.inv_mul, h₁, ← map_mul, one_mul]
  have hff (x : R) : f x = f' x := by
    have hx : x ∈ Subring.closure (insert ↑u⁻¹ A) := hA ▸ Subring.mem_top x
    induction hx using Subring.closure_induction with
    | mem x hx => exact hx.elim (fun hx ↦ hx ▸ hv) (hf x)
    | zero => rw [map_zero, map_zero]
    | one => exact h₁
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | neg x _ hx =>
      exact left_neg_eq_right_neg (a := f x) (by rw [← map_add, neg_add_cancel, map_zero])
        (by rw [hx, ← map_add, add_neg_cancel, map_zero])
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  ext x
  simpa [f, f'] using congrArg (coeff s) (hff x)

end TauCeti
