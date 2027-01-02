/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.FieldTheory.IsCi.TranscendenceDegree
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Round
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Round

/-!
# Pfister forms over extensions of real closed fields represent sums of two squares

Let `F` be an extension field of transcendence degree at most `n` of a real closed field. Every
`n`-fold Pfister form over `F` represents every sum of two squares in `F`. This is the step for two
squares in the proof of Pfister's theorem that every sum of squares in `F` is a sum of `2 ^ n`
squares.

The result rests on the roundness of Pfister forms and on the Tsen–Lang theorem, by which every
diagonal quadratic form over `F ⊕ iF` in more than `2 ^ n` variables has a nontrivial zero.

## Main results

* `TauCeti.represents_presentedForm_pfisterForm_sq_add_sq`: for `R` real closed and `F` an extension
  field of `R` of transcendence degree at most `n`, every `n`-fold Pfister form over `F` represents
  every sum of two squares.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, proof of
  Theorem 6.4.17 (pp. 120–121), with the convention `⟨⟨a⟩⟩ = ⟨1, a⟩`. Here `⟨⟨a⟩⟩ = ⟨1, -a⟩`.
-/

public section

open QuadraticMap

namespace TauCeti

variable (R : Type*) {F : Type*} [Field R] [IsRealClosed R] [Field F] [Algebra R F]

include R

/-- **Sums of two squares over extensions of real closed fields**: let `F` be an extension field of
a real closed field `R`, of transcendence degree at most `n`. Every `n`-fold Pfister form over `F`
represents `x ^ 2 + y ^ 2` for all `x` and `y` in `F`. -/
theorem represents_presentedForm_pfisterForm_sq_add_sq {n : ℕ} (hF : Algebra.trdeg R F ≤ n)
    (a : Fin n → Fˣ) (x y : F) :
    (presentedForm ⟨2 ^ n, pfisterForm a⟩).Represents (x ^ 2 + y ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap R F).injective
  refine represents_presentedForm_sq_add_sq_of_forall
    (fun _ ↦ presentedForm_pfisterForm_smul_equivalent_of_represents a)
    (fun _ _ ↦ exists_ne_zero_sum_re_eq_zero_and_sum_im_eq_zero_of_trdeg_le R hF (by simp) _ _) x y

section Examples

/-- In an algebraic extension of a real closed field, a sum of two squares is a square. -/
example [Algebra.IsAlgebraic R F] (x y : F) : ∃ z : F, z ^ 2 = x ^ 2 + y ^ 2 := by
  obtain ⟨v, hv⟩ := Set.mem_range.mp ((represents_iff _ _).mp
    (represents_presentedForm_pfisterForm_sq_add_sq R (n := 0) (by simp [trdeg_eq_zero]) ![] x y))
  rw [presentedForm_apply] at hv
  exact ⟨v 0, by simpa [pow_two] using hv⟩

/-- In transcendence degree at most one, a sum of two squares has the form `u ^ 2 - a * v ^ 2` for
every `a ≠ 0`. -/
example (hF : Algebra.trdeg R F ≤ 1) (a : Fˣ) (x y : F) :
    ∃ u v : F, u ^ 2 - a * v ^ 2 = x ^ 2 + y ^ 2 := by
  obtain ⟨v, hv⟩ := Set.mem_range.mp ((represents_iff _ _).mp
    (represents_presentedForm_pfisterForm_sq_add_sq R (n := 1) (by simpa using hF) ![a] x y))
  rw [presentedForm_apply] at hv
  exact ⟨v 0, v 1, by simpa [pow_two, Fin.sum_univ_two, sub_eq_add_neg] using hv⟩

end Examples

end TauCeti
