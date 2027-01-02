/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.FieldTheory.IsCi.RationalFunctions
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Round
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Round

/-!
# Pfister forms over real rational function fields represent sums of two squares

Let `R` be a real closed field and `F = R(x₁, …, xₘ)`. Every `n`-fold Pfister form over `F` with
`m ≤ n` represents every sum of two squares in `F`. This is the step for two squares in the proof of
Pfister's theorem that every sum of squares in `F` is a sum of `2 ^ m` squares.

The result rests on the roundness of Pfister forms and on the Tsen–Lang theorem, by which every
diagonal quadratic form over `F(i)` in more than `2 ^ m` variables has a nontrivial zero.

## Main results

* `TauCeti.represents_presentedForm_pfisterForm_sq_add_sq`: for `R` real closed and `σ` finite with
  at most `n` elements, every `n`-fold Pfister form over the field of fractions of `R[X_σ]`
  represents every sum of two squares.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, proof of
  Theorem 6.4.17 (pp. 120–121), with the convention `⟨⟨a⟩⟩ = ⟨1, a⟩`. Here `⟨⟨a⟩⟩ = ⟨1, -a⟩`.
-/

public section

open QuadraticMap

namespace TauCeti

/-- **Sums of two squares over real rational function fields**: let `R` be a real closed field, `σ`
a finite type with at most `n` elements and `F` the field of fractions of `R[X_σ]`. Every `n`-fold
Pfister form over `F` represents `x ^ 2 + y ^ 2` for all `x` and `y` in `F`. -/
theorem represents_presentedForm_pfisterForm_sq_add_sq (R σ : Type*) {F : Type*} [Field R]
    [IsRealClosed R] [Finite σ] [Field F] [Algebra (MvPolynomial σ R) F]
    [IsFractionRing (MvPolynomial σ R) F] {n : ℕ} (hn : Nat.card σ ≤ n) (a : Fin n → Fˣ)
    (x y : F) : (presentedForm ⟨2 ^ n, pfisterForm a⟩).Represents (x ^ 2 + y ^ 2) := by
  have : CharZero F := IsFractionRing.charZero_of_isFractionRing (MvPolynomial σ R)
  refine represents_presentedForm_sq_add_sq_of_forall
    (fun _ ↦ presentedForm_pfisterForm_smul_equivalent_of_represents a)
    (fun _ _ ↦ exists_ne_zero_sum_re_eq_zero_and_sum_im_eq_zero (σ := σ)
      (M := nonZeroDivisors _) R le_rfl ?_ _ _) x y
  rw [Fintype.card_fin]
  exact Nat.lt_succ_of_le (Nat.pow_le_pow_right two_pos hn)

section Examples

variable {R σ F : Type*} [Field R] [IsRealClosed R] [Field F] [Algebra (MvPolynomial σ R) F]
  [IsFractionRing (MvPolynomial σ R) F]

include R σ

/-- Without variables the field is `R`, and a sum of two squares is a square. -/
example [IsEmpty σ] (x y : F) : ∃ z : F, z ^ 2 = x ^ 2 + y ^ 2 := by
  obtain ⟨v, hv⟩ := Set.mem_range.mp ((represents_iff _ _).mp
    (represents_presentedForm_pfisterForm_sq_add_sq R σ (n := 0) (by simp) ![] x y))
  rw [presentedForm_apply] at hv
  exact ⟨v 0, by simpa [pow_two] using hv⟩

/-- In at most one variable, a sum of two squares has the form `u ^ 2 - a * v ^ 2` for every
`a ≠ 0`. -/
example [Subsingleton σ] (a : Fˣ) (x y : F) : ∃ u v : F, u ^ 2 - a * v ^ 2 = x ^ 2 + y ^ 2 := by
  obtain ⟨v, hv⟩ := Set.mem_range.mp ((represents_iff _ _).mp
    (represents_presentedForm_pfisterForm_sq_add_sq R σ (n := 1)
      (Finite.card_le_one_iff_subsingleton.mpr inferInstance) ![a] x y))
  rw [presentedForm_apply] at hv
  exact ⟨v 0, v 1, by simpa [pow_two,Fin.sum_univ_two, sub_eq_add_neg] using hv⟩

end Examples

end TauCeti
