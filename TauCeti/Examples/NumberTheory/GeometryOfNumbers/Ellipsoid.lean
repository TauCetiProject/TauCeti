/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.Ellipsoid

/-!
# Lattice vectors close to a target, for explicit lattices

The lattice vectors `B x` within squared distance `R` of a target `y = B t` are read off from the
integer points of the ellipsoid of `Bᵀ B` with centre `t` and bound `R`
(`Matrix.mem_ellipsoidPoints_transpose_mul_self`).

* For `Γ = ℤ²`, `y = (1/2, 0)` and `R = 1`, the integer points are `(0, 0)` and `(1, 0)`, both at
  squared distance `1/4`. So every vector of `ℤ²` has squared distance at least `1/4` from `y`,
  which is sharp; the bound `R = 1` itself would be false.
* For `Γ = ℤ (1, 0) + ℤ (0, 10)`, `y = (0, -1)` and `R = 1/2`, there are no integer points, so
  every vector of `Γ` has squared distance greater than `1/2` from `y`. The true distance is `1`.

## References

* B. M. M. de Weger, *Algorithms for Diophantine Equations*, CWI Tract 65, Centrum voor Wiskunde
  en Informatica, Amsterdam, 1989, §3.6, printed pp. 51–53.
-/

public section

open Matrix

namespace TauCeti.Examples.NumberTheory.GeometryOfNumbers.Ellipsoid

/-! ### The lattice `ℤ²` and the target `(1/2, 0)` -/

/-- The vectors of `ℤ²` within squared distance `1` of `(1/2, 0)` are `(0, 0)` and `(1, 0)`. -/
theorem ellipsoidPoints_one_half :
    ((1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * 1).ellipsoidPoints ![1 / 2, 0] 1 = {![0, 0], ![1, 0]} := by
  ext x
  rw [mem_ellipsoidPoints_transpose_mul_self (one_mulVec _)]
  simp only [one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Function.comp_apply,
    cons_val_zero, cons_val_one, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff,
    funext_iff, Fin.forall_fin_two]
  constructor
  · intro h
    have h' : (2 * x 0 - 1) ^ 2 + 4 * x 1 ^ 2 ≤ 4 := by
      have : (((2 * x 0 - 1) ^ 2 + 4 * x 1 ^ 2 : ℤ) : ℚ) ≤ (4 : ℤ) := by
        push_cast
        nlinarith
      exact_mod_cast this
    have h₀ : 0 ≤ x 0 ∧ x 0 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (x 1)]
    have h₁ : -1 ≤ x 1 ∧ x 1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * x 0 - 1)]
    obtain ⟨a, ha⟩ : ∃ a, x 0 = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, x 1 = b := ⟨_, rfl⟩
    rw [ha, hb] at h' ⊢
    rw [ha] at h₀
    rw [hb] at h₁
    obtain ⟨h₀, h₀'⟩ := h₀
    obtain ⟨h₁, h₁'⟩ := h₁
    interval_cases a <;> interval_cases b <;> simp_all
  · rintro (⟨h₀, h₁⟩ | ⟨h₀, h₁⟩) <;> simp [h₀, h₁] <;> norm_num

/-- Every vector of `ℤ²` has squared distance at least `1/4` from `(1/2, 0)`, the least value at
the two integer points. -/
example (x : Fin 2 → ℤ) :
    1 / 4 ≤ ((1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (Int.cast ∘ x) - ![1 / 2, 0]) ⬝ᵥ
      ((1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (Int.cast ∘ x) - ![1 / 2, 0]) := by
  refine le_dotProduct_of_forall_mem_ellipsoidPoints_transpose_mul_self (one_mulVec _)
    (R := 1) (by norm_num) ?_ x
  rw [ellipsoidPoints_one_half]
  rintro x (rfl | rfl) <;> norm_num [dotProduct, Fin.sum_univ_two]

/-- The bound `1/4` is sharp, and the bound `R = 1` would be false. -/
example : ¬ ∀ x : Fin 2 → ℤ,
    1 ≤ ((1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (Int.cast ∘ x) - ![1 / 2, 0]) ⬝ᵥ
      ((1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (Int.cast ∘ x) - ![1 / 2, 0]) := fun h ↦ by
  have := h 0
  norm_num [dotProduct, Fin.sum_univ_two] at this

/-! ### The lattice `ℤ (1, 0) + ℤ (0, 10)` and the target `(0, -1)` -/

/-- No vector of `ℤ (1, 0) + ℤ (0, 10)` lies within squared distance `1/2` of `(0, -1)`. -/
theorem ellipsoidPoints_diagonal_eq_empty :
    ((!![1, 0; 0, 10] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * !![1, 0; 0, 10]).ellipsoidPoints
      ![0, -1 / 10] (1 / 2) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [mem_ellipsoidPoints_transpose_mul_self (y := ![0, -1]) (by ext i; fin_cases i <;> simp)]
    at hx
  simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, mulVec, Function.comp_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, one_mul, zero_mul,
    add_zero, zero_add, sub_zero, sub_neg_eq_add] at hx
  have h : 2 * (x 0 ^ 2 + (10 * x 1 + 1) ^ 2) ≤ 1 := by
    have : ((2 * (x 0 ^ 2 + (10 * x 1 + 1) ^ 2) : ℤ) : ℚ) ≤ (1 : ℤ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  rcases le_or_gt 0 (x 1) with h₁ | h₁ <;> nlinarith [sq_nonneg (x 0)]

/-- Every vector of `ℤ (1, 0) + ℤ (0, 10)` has squared distance greater than `1/2` from
`(0, -1)`. -/
example (x : Fin 2 → ℤ) :
    1 / 2 < ((!![1, 0; 0, 10] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (Int.cast ∘ x) - ![0, -1]) ⬝ᵥ
      ((!![1, 0; 0, 10] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (Int.cast ∘ x) - ![0, -1]) :=
  not_le.mp ((mem_ellipsoidPoints_transpose_mul_self (t := ![0, -1 / 10])
    (by ext i; fin_cases i <;> simp)).not.mp
      (by rw [ellipsoidPoints_diagonal_eq_empty]; exact Set.notMem_empty x))

end TauCeti.Examples.NumberTheory.GeometryOfNumbers.Ellipsoid
