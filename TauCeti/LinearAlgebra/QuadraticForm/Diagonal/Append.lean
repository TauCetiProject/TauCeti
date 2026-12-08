/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Round

/-!
# Concatenation and blocks of diagonal quadratic forms

The diagonal form with the concatenated weights `Fin.append a b` is the orthogonal sum of the
diagonal forms with weights `a` and `b`. This file records that isometry, the resulting
congruence and Witt cancellation rules for concatenated weights, and the classical block
congruence `⟨c, c, c, c⟩ ≅ ⟨1, 1, 1, 1⟩` for a unit `c` that is a sum of four squares, in
particular for every positive integer `c` over a field.

## Main definitions

* `TauCeti.isometryEquivWeightedSumSquaresAppend`: `⟨a, b⟩ ≅ ⟨a⟩ ⊥ ⟨b⟩`.

## Main results

* `TauCeti.equivalent_weightedSumSquares_append`: congruences of diagonal forms concatenate.
* `TauCeti.equivalent_weightedSumSquares_of_append_left`: Witt cancellation of a common initial
  block of nonzero weights over a field in which `2` is invertible.
* `TauCeti.equivalent_weightedSumSquares_const_prod`,
  `TauCeti.equivalent_weightedSumSquares_const_mul`: a congruence `⟨c, …, c⟩ ≅ ⟨d, …, d⟩` of
  constant forms of rank `n` gives the same congruence in every rank that is a multiple of `n`.
* `TauCeti.equivalent_weightedSumSquares_fin_four_of_sum_four_squares`,
  `TauCeti.equivalent_weightedSumSquares_fin_four_natCast`: `⟨c, c, c, c⟩ ≅ ⟨1, 1, 1, 1⟩` for a
  unit `c` that is a sum of four squares, hence for the image of every natural number that is
  nonzero in a field.
* `TauCeti.equivalent_weightedSumSquares_of_append_const_mul`: if `⟨c, …, c⟩ ≅ ⟨1, …, 1⟩` in
  rank `n`, then `⟨1, …, 1, b⟩ ≅ ⟨c, …, c, b'⟩` with `t n` leading entries implies `⟨b⟩ ≅ ⟨b'⟩`.
-/

public section

open QuadraticMap

namespace TauCeti

section Append

variable {R : Type*} [CommSemiring R] {p q : ℕ}

/-- The diagonal form with the concatenated weights `Fin.append a b` is the orthogonal sum of
the diagonal forms with weights `a` and `b`. -/
def isometryEquivWeightedSumSquaresAppend (a : Fin p → R) (b : Fin q → R) :
    (weightedSumSquares R (Fin.append a b)).IsometryEquiv
      ((weightedSumSquares R a).prod (weightedSumSquares R b)) where
  __ := (LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin p) (Fin q) R R)
  map_app' x := by
    simp [weightedSumSquares_apply, Fin.sum_univ_add, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, LinearEquiv.sumArrowLequivProdArrow]

/-- The splitting isometry restricts a vector to the first and to the last coordinates. -/
@[simp]
theorem isometryEquivWeightedSumSquaresAppend_apply (a : Fin p → R) (b : Fin q → R)
    (x : Fin (p + q) → R) :
    isometryEquivWeightedSumSquaresAppend a b x =
      (fun i ↦ x (Fin.castAdd q i), fun j ↦ x (Fin.natAdd p j)) :=
  -- The parentheses keep the proof opaque, so the definition need not be exposed.
  (rfl)

/-- Congruences of diagonal forms concatenate. -/
theorem equivalent_weightedSumSquares_append {a a' : Fin p → R} {b b' : Fin q → R}
    (ha : (weightedSumSquares R a).Equivalent (weightedSumSquares R a'))
    (hb : (weightedSumSquares R b).Equivalent (weightedSumSquares R b')) :
    (weightedSumSquares R (Fin.append a b)).Equivalent
      (weightedSumSquares R (Fin.append a' b')) :=
  (Equivalent.trans ⟨isometryEquivWeightedSumSquaresAppend a b⟩ (ha.prod hb)).trans
    ⟨(isometryEquivWeightedSumSquaresAppend a' b').symm⟩

end Append

section Blocks

variable {R : Type*} [CommSemiring R] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A congruence `⟨c, …, c⟩ ≅ ⟨d, …, d⟩` of constant diagonal forms indexed by `κ` gives the same
congruence for the index type `ι × κ`, block by block. -/
theorem equivalent_weightedSumSquares_const_prod {c d : R}
    (h : (weightedSumSquares R fun _ : κ ↦ c).Equivalent (weightedSumSquares R fun _ : κ ↦ d)) :
    (weightedSumSquares R fun _ : ι × κ ↦ c).Equivalent
      (weightedSumSquares R fun _ : ι × κ ↦ d) := by
  obtain ⟨e⟩ := h
  refine ⟨{ (LinearEquiv.curry R R ι κ).trans ((LinearEquiv.piCongrRight fun _ ↦
      e.toLinearEquiv).trans (LinearEquiv.curry R R ι κ).symm) with map_app' := fun x ↦ ?_ }⟩
  have he (i : ι) := e.map_app (Function.curry x i)
  simp only [weightedSumSquares_apply] at he
  simp only [weightedSumSquares_apply, Fintype.sum_prod_type]
  exact Fintype.sum_congr _ _ he

/-- A congruence `⟨c, …, c⟩ ≅ ⟨d, …, d⟩` of constant diagonal forms of rank `n` gives the same
congruence in rank `t * n`. -/
theorem equivalent_weightedSumSquares_const_mul {c d : R} (t : ℕ) {n : ℕ}
    (h : (weightedSumSquares R fun _ : Fin n ↦ c).Equivalent
      (weightedSumSquares R fun _ : Fin n ↦ d)) :
    (weightedSumSquares R fun _ : Fin (t * n) ↦ c).Equivalent
      (weightedSumSquares R fun _ : Fin (t * n) ↦ d) :=
  ((QuadraticForm.equivalent_weightedSumSquares_of_comp_eq (w := fun _ : Fin (t * n) ↦ c)
    (w' := fun _ : Fin t × Fin n ↦ c) finProdFinEquiv fun _ ↦ rfl).symm.trans
      (equivalent_weightedSumSquares_const_prod h)).trans
    (QuadraticForm.equivalent_weightedSumSquares_of_comp_eq (w := fun _ : Fin (t * n) ↦ d)
      (w' := fun _ : Fin t × Fin n ↦ d) finProdFinEquiv fun _ ↦ rfl)

end Blocks

section FourSquares

/-- If a unit `c` of a commutative ring is a sum of four squares, then
`⟨c, c, c, c⟩ ≅ ⟨1, 1, 1, 1⟩`: the sum of four squares is a multiplicative form. -/
theorem equivalent_weightedSumSquares_fin_four_of_sum_four_squares {R : Type*} [CommRing R]
    (c : Rˣ) {x y z w : R} (h : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = c) :
    (weightedSumSquares R fun _ : Fin 4 ↦ (c : R)).Equivalent
      (weightedSumSquares R fun _ : Fin 4 ↦ (1 : R)) := by
  have hone : (![1, -(-1), -(-1), (-1) * (-1)] : Fin 4 → R) = fun _ ↦ 1 := by
    funext i
    fin_cases i <;> simp
  have hmem : c ∈ unitValueSet (weightedSumSquares R ![1, -(-1 : R), -(-1), (-1) * (-1)]) := by
    rw [mem_unitValueSet, represents_iff]
    exact ⟨![x, y, z, w], by
      simp [weightedSumSquares_apply, Fin.sum_univ_four, ← h]; ring⟩
  have hsmul : ((c : R) • fun _ : Fin 4 ↦ (1 : R)) = fun _ ↦ (c : R) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_one]
  have := (twoFoldPfister_smul_equivalent_iff (-1 : R) (-1) c).2 hmem
  rwa [hone, smul_weightedSumSquares, hsmul] at this

/-- Over a field, `⟨n, n, n, n⟩ ≅ ⟨1, 1, 1, 1⟩` for every natural number `n` that is nonzero in
the field, by Lagrange's four-square theorem. -/
theorem equivalent_weightedSumSquares_fin_four_natCast {K : Type*} [Field K] {n : ℕ}
    (hn : (n : K) ≠ 0) :
    (weightedSumSquares K fun _ : Fin 4 ↦ (n : K)).Equivalent
      (weightedSumSquares K fun _ : Fin 4 ↦ (1 : K)) := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  exact equivalent_weightedSumSquares_fin_four_of_sum_four_squares (Units.mk0 (n : K) hn)
    (x := a) (y := b) (z := c) (w := d) (by rw [Units.val_mk0, ← habcd]; push_cast; rfl)

end FourSquares

section Cancel

variable {K : Type*} [Field K] [Invertible (2 : K)] {p q : ℕ}

/-- **Witt cancellation** of a common initial block of nonzero weights of two diagonal forms. -/
theorem equivalent_weightedSumSquares_of_append_left {a : Fin p → K} (ha : ∀ i, a i ≠ 0)
    {b b' : Fin q → K}
    (h : (weightedSumSquares K (Fin.append a b)).Equivalent
      (weightedSumSquares K (Fin.append a b'))) :
    (weightedSumSquares K b).Equivalent (weightedSumSquares K b') :=
  equivalent_of_equivalent_prod
    (nondegenerate_weightedSumSquares_iff.2 fun i ↦ isRegular_iff_ne_zero.2 (ha i))
    ((Equivalent.trans ⟨(isometryEquivWeightedSumSquaresAppend a b).symm⟩ h).trans
      ⟨isometryEquivWeightedSumSquaresAppend a b'⟩)

/-- If `⟨c, …, c⟩ ≅ ⟨1, …, 1⟩` in rank `n`, then a congruence `⟨1, …, 1, b⟩ ≅ ⟨c, …, c, b'⟩` with
`t * n` leading entries gives `⟨b⟩ ≅ ⟨b'⟩`: replace the leading blocks `⟨c, …, c⟩` by `⟨1, …, 1⟩`
and cancel. -/
theorem equivalent_weightedSumSquares_of_append_const_mul {c : K} (t : ℕ) {n : ℕ}
    (hc : (weightedSumSquares K fun _ : Fin n ↦ c).Equivalent
      (weightedSumSquares K fun _ : Fin n ↦ (1 : K))) {b b' : Fin q → K}
    (h : (weightedSumSquares K (Fin.append (fun _ : Fin (t * n) ↦ (1 : K)) b)).Equivalent
      (weightedSumSquares K (Fin.append (fun _ : Fin (t * n) ↦ c) b'))) :
    (weightedSumSquares K b).Equivalent (weightedSumSquares K b') :=
  equivalent_weightedSumSquares_of_append_left (fun _ ↦ one_ne_zero)
    (h.trans (equivalent_weightedSumSquares_append
      (equivalent_weightedSumSquares_const_mul t hc) (Equivalent.refl _)))

end Cancel

end TauCeti
