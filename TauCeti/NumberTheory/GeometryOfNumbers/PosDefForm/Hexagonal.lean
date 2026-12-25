/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Extreme

/-!
# The hexagonal form

The *hexagonal form* is the binary form `2x² + 2xy + 2y² = x² + y² + (x + y)²`, a Gram matrix of the
root lattice `A₂`. Its minimum is `2`, attained at the six vectors `±(1, 0)`, `±(0, 1)`, `±(1, -1)`.
It is perfect, and it is eutactic with all six coefficients equal to `1/6`, so it is extreme by
Voronoi's theorem. Its six minimal vectors attain the lower bound `n(n + 1)` for the kissing number
of a perfect form.

## Main definitions

* `TauCeti.PosDefForm.hexagonal`: the hexagonal form.

## Main results

* `TauCeti.PosDefForm.minimum_hexagonal`, `TauCeti.PosDefForm.minimalVectors_hexagonal`,
  `TauCeti.PosDefForm.kissingNumber_hexagonal`.
* `TauCeti.PosDefForm.isPerfect_hexagonal`, `TauCeti.PosDefForm.isEutactic_hexagonal`,
  `TauCeti.PosDefForm.isExtreme_hexagonal`.

## References

* J. H. Conway, N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer, 1999,
  Ch. 4 §6.2.
* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Grundlehren 327, Springer, 2003, Ch. 3.
-/

public section

open Matrix

namespace TauCeti

namespace PosDefForm

/-- The hexagonal form `2x² + 2xy + 2y²`, a Gram matrix of the root lattice `A₂`. -/
noncomputable def hexagonal : PosDefForm 2 :=
  ⟨!![2, 1; 1, 2], by
    refine .of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      fun x hx ↦ ?_
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (by ext i; fin_cases i <;> simp [h])
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one]
    rcases hx' with h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]⟩

@[simp]
theorem coe_hexagonal : (hexagonal : Matrix (Fin 2) (Fin 2) ℝ) = !![2, 1; 1, 2] :=
  (rfl)

theorem eval_hexagonal (x : Fin 2 → ℝ) :
    hexagonal.eval x = 2 * (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2) := by
  simp only [eval_apply, coe_hexagonal, dotProduct, mulVec, Fin.sum_univ_two, of_apply,
    cons_val_zero, cons_val_one]
  ring

/-- The minimum of the hexagonal form is `2`. -/
@[simp]
theorem minimum_hexagonal : hexagonal.minimum = 2 := by
  refine le_antisymm ?_ (hexagonal.le_minimum_iff.2 fun x hx ↦ ?_)
  · simpa using hexagonal.minimum_le_eval
      (Pi.single_ne_zero_iff.2 one_ne_zero : (Pi.single 0 1 : Fin 2 → ℤ) ≠ 0)
  · -- `x₀² + x₀x₁ + x₁²` is a positive integer.
    have hpos := hexagonal.eval_pos (intCast_eq_zero_iff.not.2 hx)
    rw [eval_hexagonal] at hpos ⊢
    simp only [intCast_apply] at hpos ⊢
    have h : 0 < x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 := by
      have : (0 : ℝ) < x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 := by linarith
      exact_mod_cast this
    have h1 : (1 : ℝ) ≤ x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 := by exact_mod_cast h
    linarith

/-- The six minimal vectors of the hexagonal form. -/
theorem minimalVectors_hexagonal :
    hexagonal.minimalVectors = ({![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]} :
      Finset (Fin 2 → ℤ)) := by
  ext x
  have hcast : hexagonal.eval (intCast x) = 2 ↔ x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 = 1 := by
    rw [eval_hexagonal]
    simp only [intCast_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : (x 0 : ℝ) ^ 2 + x 0 * x 1 + x 1 ^ 2 = 1 := by linarith
      exact_mod_cast this
    · have : (x 0 : ℝ) ^ 2 + x 0 * x 1 + x 1 ^ 2 = 1 := by exact_mod_cast h
      linarith
  rw [mem_minimalVectors_iff, minimum_hexagonal, hcast]
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
  simp only [cons_val_zero, cons_val_one, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff, vecCons_inj, and_true]
  constructor
  · rintro ⟨-, h⟩
    -- Both coordinates are at most one in absolute value.
    have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a + 2 * b)]
    have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
    obtain ⟨ha₁, ha₂⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one a).1 ha)
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one b).1 hb)
    interval_cases a <;> interval_cases b <;> simp_all
  · rintro (h | h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;> simp

/-- The hexagonal form has kissing number `6`. -/
@[simp]
theorem kissingNumber_hexagonal : hexagonal.kissingNumber = 6 := by
  rw [kissingNumber_def, minimalVectors_hexagonal, Set.ncard_coe_finset]
  decide

/-- The hexagonal form is perfect: a binary form `ax² + 2bxy + cy²` vanishing at `(1, 0)`, `(0, 1)`
and `(1, -1)` is zero. -/
theorem isPerfect_hexagonal : hexagonal.IsPerfect := by
  refine hexagonal.isPerfect_iff_forall_isSymm.2 fun H hH hx ↦ ?_
  simp only [minimalVectors_hexagonal, SetLike.mem_coe] at hx
  have h₁ := hx ![1, 0] (by simp)
  have h₂ := hx ![0, 1] (by simp)
  have h₃ := hx ![1, -1] (by simp)
  have h₄ := hH.apply 0 1
  simp only [dotProduct, mulVec, Fin.sum_univ_two, intCast_apply, cons_val_zero, cons_val_one,
    Int.cast_one, Int.cast_zero, Int.cast_neg] at h₁ h₂ h₃
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The entries of `xxᵀ` for a vector `x = (a, b)`. -/
private theorem rankOneMatrix_vecCons (a b : ℤ) :
    rankOneMatrix ![a, b] = !![(a : ℝ) * a, a * b; b * a, b * b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rankOneMatrix_def, vecMulVec_apply]

/-- The hexagonal form is eutactic, with all coefficients equal to `1/6`. -/
theorem isEutactic_hexagonal : hexagonal.IsEutactic := by
  refine hexagonal.isEutactic_iff.2 ⟨fun _ ↦ 1 / 6, fun _ _ ↦ by norm_num, ?_⟩
  have hS : hexagonal.finite_minimalVectors.toFinset =
      {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]} := by
    ext x
    rw [Set.Finite.mem_toFinset, minimalVectors_hexagonal, Finset.mem_coe]
  rw [hS, ← Finset.smul_sum]
  refine inv_eq_right_inv ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [rankOneMatrix_vecCons, coe_hexagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The hexagonal form is extreme, by Voronoi's theorem. -/
theorem isExtreme_hexagonal : hexagonal.IsExtreme :=
  isPerfect_hexagonal.isExtreme isEutactic_hexagonal

end PosDefForm

end TauCeti
