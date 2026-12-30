/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Transvections in `SL₂`

Mathlib's `Matrix.SpecialLinearGroup.transvection hij b` has underlying matrix
`1 + single i j b` (`Matrix.SpecialLinearGroup.transvection_coe`). In size two there are exactly
two transvections, the lower one `!![1, 0; c, 1]` and the upper one `!![1, b; 0, 1]`; this file
states them as matrix literals, so that `simp` reads their entries directly.

It also computes the conjugates of upper transvections by upper triangular matrices, and uses such
computations to find transvections, and matrices that are not upper triangular, in subgroups of
`SL₂(R)` that are normalized by transvections.

## Main results

* `Matrix.SpecialLinearGroup.coe_transvection_one_zero`: the lower transvection is
  `!![1, 0; c, 1]`.
* `Matrix.SpecialLinearGroup.coe_transvection_zero_one`: the upper transvection is
  `!![1, b; 0, 1]`.
* `Matrix.SpecialLinearGroup.mul_transvection_zero_one_mul_inv`: conjugation by an upper
  triangular matrix rescales the upper transvections by the square of its upper left entry.
* `Matrix.SpecialLinearGroup.commutatorElement_transvection_zero_one`: the commutator of an upper
  triangular matrix with upper left entry `a` and the upper transvection with parameter `t` is the
  upper transvection with parameter `(a² - 1) t`.
* `Matrix.SpecialLinearGroup.transvection_zero_one_sq_sub_one_mul_mem`: a subgroup normalized by the
  upper transvection with parameter `t` that contains an upper triangular matrix with upper left
  entry `a` contains the upper transvection with parameter `(a² - 1) t`.
* `Matrix.SpecialLinearGroup.exists_mem_apply_one_zero_ne_zero`: without zero divisors, a
  noncentral subgroup normalized by two different nontrivial lower transvections contains a matrix
  with nonzero lower left entry.
* `Matrix.SpecialLinearGroup.mapGL_transvection_zero_one`: the image in `GL(2, S)` of the upper
  transvection is Mathlib's translation `Matrix.GeneralLinearGroup.upperRightHom`.
-/

public section

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

@[simp]
theorem coe_transvection_one_zero (h : (1 : Fin 2) ≠ 0) (c : R) :
    (transvection h c : Matrix (Fin 2) (Fin 2) R) = !![1, 0; c, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transvection_coe]

@[simp]
theorem coe_transvection_zero_one (h : (0 : Fin 2) ≠ 1) (b : R) :
    (transvection h b : Matrix (Fin 2) (Fin 2) R) = !![1, b; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transvection_coe]

/-- Conjugation by an upper triangular matrix `g = (a, b; 0, d)` of `SL₂(R)` rescales the upper
transvections by `a²`. -/
theorem mul_transvection_zero_one_mul_inv (h : (0 : Fin 2) ≠ 1) {g : SpecialLinearGroup (Fin 2) R}
    (hg : g 1 0 = 0) (t : R) :
    g * transvection h t * g⁻¹ = transvection h (g 0 0 ^ 2 * t) := by
  have hdet := apply_zero_zero_mul_apply_one_one_of_apply_one_zero_eq_zero hg
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hg]
  linear_combination (-(g 0 0 * t)) * hdet

open scoped commutatorElement in
/-- The commutator of an upper triangular matrix `(a, b; 0, d)` of `SL₂(R)` with `e₀₁(t)` is
`e₀₁((a² - 1) t)`. -/
theorem commutatorElement_transvection_zero_one (h : (0 : Fin 2) ≠ 1)
    {y : SpecialLinearGroup (Fin 2) R} (hy : y 1 0 = 0) (t : R) :
    ⁅y, transvection h t⁆ = transvection h ((y 0 0 ^ 2 - 1) * t) := by
  rw [commutatorElement_def, mul_transvection_zero_one_mul_inv h hy, transvection_inv,
    ← transvection_add, ← sub_eq_add_neg, ← sub_one_mul]

/-- If a subgroup `X` of `SL₂(R)` contains an upper triangular matrix `y = (a, b; 0, d)` and is
normalized by `e₀₁(t)`, then it contains the commutator `e₀₁((a² - 1) t)` of the two. -/
theorem transvection_zero_one_sq_sub_one_mul_mem (h : (0 : Fin 2) ≠ 1)
    {X : Subgroup (SpecialLinearGroup (Fin 2) R)} {y : SpecialLinearGroup (Fin 2) R} (hyX : y ∈ X)
    (hy : y 1 0 = 0) {t : R} (ht : transvection h t ∈ Subgroup.normalizer (X : Set _)) :
    transvection h ((y 0 0 ^ 2 - 1) * t) ∈ X := by
  have hmem := mul_mem hyX ((Subgroup.mem_normalizer_iff.1 ht _).1 (inv_mem hyX))
  rwa [← mul_assoc, ← mul_assoc, ← commutatorElement_def,
    commutatorElement_transvection_zero_one h hy] at hmem

/-- Over a ring without zero divisors, a noncentral subgroup of `SL₂(R)` normalized by two lower
transvections with distinct nonzero parameters contains a matrix with nonzero lower left entry. -/
theorem exists_mem_apply_one_zero_ne_zero [NoZeroDivisors R] (h : (1 : Fin 2) ≠ 0)
    {X : Subgroup (SpecialLinearGroup (Fin 2) R)}
    (hX : ¬ X ≤ Subgroup.center (SpecialLinearGroup (Fin 2) R)) {t₁ t₂ : R} (h₁ : t₁ ≠ 0)
    (h₂ : t₂ ≠ 0) (h₁₂ : t₁ ≠ t₂) (hn₁ : transvection h t₁ ∈ Subgroup.normalizer (X : Set _))
    (hn₂ : transvection h t₂ ∈ Subgroup.normalizer (X : Set _)) :
    ∃ g ∈ X, g 1 0 ≠ 0 := by
  by_contra! hzero
  refine hX fun g hg ↦ ?_
  have hg₀ : g 1 0 = 0 := hzero g hg
  -- the lower left entry of the conjugate of `(a, b; 0, d)` by `e₁₀(t)` is `t (a - d - t b)`
  have key {t : R} (ht : t ≠ 0) (hn : transvection h t ∈ Subgroup.normalizer (X : Set _)) :
      g 0 0 - g 1 1 = t * g 0 1 := by
    have h0 := hzero _ ((Subgroup.mem_normalizer_iff.1 hn g).1 hg)
    simp [transvection_inv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      hg₀] at h0
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left ht)
    linear_combination h0
  have hb : g 0 1 = 0 := by
    have : (t₁ - t₂) * g 0 1 = 0 := by linear_combination key h₂ hn₂ - key h₁ hn₁
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h₁₂)
  have had : g 0 0 = g 1 1 := by
    have := key h₁ hn₁
    rwa [hb, mul_zero, sub_eq_zero] at this
  obtain ⟨c, hc⟩ := TauCeti.mem_range_scalar_fin_two_iff.2 ⟨hb, hg₀, had⟩
  exact SpecialLinearGroup.mem_center_iff.2 ⟨c, by simpa [← hc] using g.det_coe, hc⟩

/-- For an `R`-algebra `S`, the image in `GL(2, S)` of the transvection `!![1, b; 0, 1]` is
Mathlib's translation `Matrix.GeneralLinearGroup.upperRightHom` by the image of `b` in `S`. -/
theorem mapGL_transvection_zero_one {S : Type*} [CommRing S] [Algebra R S] (b : R) :
    mapGL S (transvection (zero_ne_one' (Fin 2)) b) =
      GeneralLinearGroup.upperRightHom (algebraMap R S b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Matrix.SpecialLinearGroup
