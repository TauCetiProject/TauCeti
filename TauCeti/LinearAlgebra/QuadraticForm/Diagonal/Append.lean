/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation

/-!
# Concatenation and blocks of diagonal quadratic forms

This file records congruence and Witt cancellation rules for concatenated weights, and transports
congruences of constant diagonal forms to products of index types and multiples of their rank.
The splitting isometry and its coordinate formulas are in
`TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic`.

## Main results

* `TauCeti.equivalent_weightedSumSquares_append`: congruences concatenate.
* `TauCeti.equivalent_weightedSumSquares_const_prod`,
  `TauCeti.equivalent_weightedSumSquares_const_mul`: repeat a constant-form congruence in blocks.
* `TauCeti.equivalent_weightedSumSquares_of_append_left`: cancel a common nonzero block.
* `TauCeti.equivalent_weightedSumSquares_of_append_const_mul`: replace and cancel constant blocks.
* `TauCeti.equivalent_binary_of_equivalent_quaternary`: reduce a quaternary congruence to a binary
  one by adjoining a line and cancelling a common block.
-/

public section

open QuadraticMap

namespace TauCeti

section Append

variable {R : Type*} [CommSemiring R] {p q : ℕ}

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

/-- If `⟨m, m, m, m⟩ ≅ ⟨1, 1, 1, 1⟩`, then `⟨1, 1, 1, c⟩ ≅ ⟨m, m, m, c'⟩` implies
`⟨c, m⟩ ≅ ⟨1, c'⟩`: adjoin `⟨m⟩`, replace the block `⟨m, m, m, m⟩` and cancel `⟨1, 1, 1⟩`. -/
theorem equivalent_binary_of_equivalent_quaternary {K : Type*} [Field K]
    [Invertible (2 : K)] {m c c' : K}
    (h4 : (weightedSumSquares K fun _ : Fin 4 ↦ m).Equivalent
      (weightedSumSquares K fun _ : Fin 4 ↦ (1 : K)))
    (h : (weightedSumSquares K fun j : Fin (3 + 1) ↦ if (j : ℕ) < 3 then 1 else c).Equivalent
      (weightedSumSquares K fun j : Fin (3 + 1) ↦ if (j : ℕ) < 3 then m else c')) :
    (weightedSumSquares K ![c, m]).Equivalent (weightedSumSquares K ![1, c']) := by
  have h1 : Fin.append (fun j : Fin (3 + 1) ↦ if (j : ℕ) < 3 then 1 else c) ![m] =
      Fin.append (fun _ : Fin 3 ↦ (1 : K)) ![c, m] := by
    funext i
    fin_cases i <;> rfl
  have h2 : ∀ i : Fin 5, (Fin.append (fun j : Fin (3 + 1) ↦ if (j : ℕ) < 3 then m else c') ![m])
      (Equiv.swap (3 : Fin 5) 4 i) • (1 : K) =
        (Fin.append (fun _ : Fin 4 ↦ m) ![c']) i • (1 : K) := by
    intro i
    fin_cases i <;> rfl
  have h3 : Fin.append (fun _ : Fin 4 ↦ (1 : K)) ![c'] =
      Fin.append (fun _ : Fin 3 ↦ (1 : K)) ![1, c'] := by
    funext i
    fin_cases i <;> rfl
  have key := ((equivalent_weightedSumSquares_append h (Equivalent.refl
    (weightedSumSquares K ![m]))).trans
      (QuadraticForm.equivalent_weightedSumSquares_of_comp_eq _ h2).symm).trans
        (equivalent_weightedSumSquares_append h4 (Equivalent.refl (weightedSumSquares K ![c'])))
  rw [h1, h3] at key
  exact equivalent_weightedSumSquares_of_append_left (fun _ ↦ one_ne_zero) key

end Cancel

end TauCeti
