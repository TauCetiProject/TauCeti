/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Matrix.Mul

/-!
# Weighted sums of squared absolute values

A finitely supported family of complex numbers `f` and real weights `w` give the real sum
`∑ₛ |f s|² w s`, which is the weighted Hermitian sum `∑ₛ conj (f s) * w s * f s`
(`Finsupp.ofReal_sum_normSq_mul`). For nonnegative weights this sum is nonnegative
(`Finsupp.sum_normSq_mul_nonneg`) and vanishes exactly when `f` vanishes at every index of nonzero
weight (`Finsupp.sum_normSq_mul_eq_zero_iff`). The coordinate contraction
`Complex.sum_intCast_mul_single` selects one coordinate of an integer-valued family using a
real coordinate vector, and `Complex.re_list_sum` takes the real part of a sum over a list
termwise.
-/

public section

open ComplexConjugate

namespace Finsupp

/-- The real sum `∑ₛ |f s|² w s`, viewed as a complex number, is the weighted Hermitian sum
`∑ₛ conj (f s) * (w s * f s)`. -/
theorem ofReal_sum_normSq_mul {α : Type*} (f : α →₀ ℂ) (w : α → ℝ) :
    (((f.sum fun s z ↦ Complex.normSq z * w s : ℝ)) : ℂ) =
      f.sum fun s z ↦ conj z * ((w s : ℂ) * f s) := by
  rw [Finsupp.sum, Finsupp.sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  ring

/-- A real sum `∑ₛ |f s|² w s` with nonnegative weights is nonnegative. -/
theorem sum_normSq_mul_nonneg {α : Type*} (f : α →₀ ℂ) {w : α → ℝ} (hw : ∀ s, 0 ≤ w s) :
    0 ≤ f.sum fun s z ↦ Complex.normSq z * w s :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (Complex.normSq_nonneg _) (hw s)

/-- A real sum `∑ₛ |f s|² w s` with nonnegative weights vanishes exactly when `f` vanishes at every
index of nonzero weight. -/
theorem sum_normSq_mul_eq_zero_iff {α : Type*} (f : α →₀ ℂ) {w : α → ℝ} (hw : ∀ s, 0 ≤ w s) :
    (f.sum fun s z ↦ Complex.normSq z * w s) = 0 ↔ ∀ s, w s ≠ 0 → f s = 0 := by
  rw [Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
    mul_nonneg (Complex.normSq_nonneg _) (hw s)]
  refine ⟨fun h s hs ↦ ?_, fun h s _ ↦ ?_⟩
  · by_contra hf
    exact hf (Complex.normSq_eq_zero.mp
      ((mul_eq_zero.mp (h s (Finsupp.mem_support_iff.mpr hf))).resolve_right hs))
  · by_cases hs : w s = 0
    · simp [hs]
    · simp [h s hs]

end Finsupp

namespace Complex

/-- Contracting an integer frequency with a real coordinate vector selects that coordinate. -/
theorem sum_intCast_mul_single {d : Type*} [Fintype d] [DecidableEq d] (i : d) (n : d → ℤ) :
    ∑ j, (n j : ℂ) * ((Pi.single i 1 : d → ℝ) j : ℂ) = (n i : ℂ) := by
  have hcast : (fun j ↦ ((Pi.single i 1 : d → ℝ) j : ℂ)) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply, apply_ite Complex.ofReal]
  rw [← dotProduct, hcast, dotProduct_single_one]

/-- The real part of a sum over a list is the sum of the real parts: the list version of
`Complex.re_sum`. -/
@[simp]
theorem re_list_sum {ι : Type*} (L : List ι) (f : ι → ℂ) :
    (L.map f).sum.re = (L.map fun x ↦ (f x).re).sum := by
  simpa [Function.comp_def] using map_list_sum reAddGroupHom (L.map f)

end Complex
