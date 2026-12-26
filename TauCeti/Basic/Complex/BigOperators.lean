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
real coordinate vector. A sum over a list of the real affine expressions `p Re (f x) + q g x + r`
is the same expression in the sums of `f` and `g` and the length of the list
(`List.sum_map_mul_re_add_mul_add`).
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

end Complex

namespace List

/-- A sum over a list of the affine expressions `p Re (f x) + q g x + r`, with `f` complex-valued
and `g` real-valued. -/
theorem sum_map_mul_re_add_mul_add {ι : Type*} (L : List ι) (f : ι → ℂ) (g : ι → ℝ)
    (p q r : ℝ) :
    (L.map fun x ↦ p * (f x).re + q * g x + r).sum =
      p * (L.map f).sum.re + q * (L.map g).sum + r * L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Complex.add_re]
    push_cast
    ring

end List
