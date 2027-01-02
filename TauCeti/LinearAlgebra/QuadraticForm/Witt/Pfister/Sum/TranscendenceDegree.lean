/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Sum.Squares
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Sum.TwoSquares

/-!
# Pfister's theorem on sums of squares in bounded transcendence degree

Let `F` be an extension field of transcendence degree at most `n` of a real closed field. Every
`n`-fold Pfister form over `F` represents every sum of squares in `F`. The form `⟨⟨-1, …, -1⟩⟩` is
the sum of `2 ^ n` squares, so every sum of squares in `F` is a sum of `2 ^ n` squares. For instance
`F` can be the function field of an irreducible variety of dimension `n` over a real closed field.

## Main results

* `TauCeti.exists_sum_pfisterForm_mul_sq_eq_of_isSumSq`: Pfister forms represent sums of squares.
* `TauCeti.exists_eq_sum_sq_of_isSumSq_of_trdeg_le`: **Pfister's bound**.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Theorem 6.4.17
  (p. 120), for transcendence degree `n`. Their convention is `⟨⟨a⟩⟩ = ⟨1, a⟩`. Here
  `⟨⟨a⟩⟩ = ⟨1, -a⟩`.
* A. Pfister, *Zur Darstellung definiter Funktionen als Summe von Quadraten*, Invent. Math. 4
  (1967), 229–237.
-/

public section

namespace TauCeti

variable {R F : Type*} [Field R] [IsRealClosed R] [Field F] [Algebra R F] {n : ℕ}

/-- **Pfister forms represent sums of squares**: let `F` be an extension field of a real closed
field `R`, of transcendence degree at most `n`. For all units `a₁, …, aₙ` of `F` and every sum of
squares `b` in `F`, there are `v i` in `F` with `∑ i, w i * v i ^ 2 = b`, where the `w i` are the
`2 ^ n` weights of the Pfister form `⟨⟨a₁, …, aₙ⟩⟩`. -/
theorem exists_sum_pfisterForm_mul_sq_eq_of_isSumSq (hF : Algebra.trdeg R F ≤ n)
    (a : Fin n → Fˣ) {b : F} (hb : IsSumSq b) :
    ∃ v : Fin (2 ^ n) → F, ∑ i, (pfisterForm a i : F) * v i ^ 2 = b := by
  obtain ⟨v, hv⟩ := (QuadraticMap.represents_iff _ _).mp
    (represents_presentedForm_pfisterForm_of_forall_of_isSumSq
      (represents_presentedForm_pfisterForm_sq_add_sq R hF) a hb)
  rw [presentedForm_apply] at hv
  exact ⟨v, by simpa only [_root_.sq] using hv⟩

/-- **Pfister's bound**: let `F` be an extension field of a real closed field `R`, of transcendence
degree at most `n`. Every sum of squares in `F` is a sum of `2 ^ n` squares. -/
theorem exists_eq_sum_sq_of_isSumSq_of_trdeg_le (hF : Algebra.trdeg R F ≤ n) {b : F}
    (hb : IsSumSq b) : ∃ v : Fin (2 ^ n) → F, b = ∑ i, v i ^ 2 := by
  obtain ⟨v, hv⟩ := exists_sum_pfisterForm_mul_sq_eq_of_isSumSq hF (fun _ ↦ -1) hb
  exact ⟨v, by simpa only [pfisterForm_neg_one, Units.val_one, one_mul] using hv.symm⟩

end TauCeti
