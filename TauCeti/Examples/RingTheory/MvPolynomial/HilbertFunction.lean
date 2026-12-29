/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Ideal.Gotzmann
public import TauCeti.RingTheory.MvPolynomial.Ideal.Macaulay

/-!
# Hilbert functions of homogeneous ideals

These examples illustrate Macaulay's characterisation of the Hilbert functions of homogeneous
ideals and Gotzmann's representation of their values in large degrees. Write `a^⟨d⟩` for
`Nat.macaulayUpper d a`.

* `1, 3, 3, 2, 0, 0, …` is an O-sequence, because `3^⟨2⟩ = 4`, `2^⟨3⟩ = 2` and `0^⟨d⟩ = 0`. So it is
  the Hilbert function of a homogeneous ideal in three variables.
* `1, 3, 5, 8, …` is not an O-sequence, because `5 = C(3, 2) + C(2, 1)` gives
  `5^⟨2⟩ = C(4, 3) + C(3, 2) = 7`.
* In no variables the only Hilbert function of a proper homogeneous ideal is `1, 0, 0, …`.
* The ideal of a nonzero form of degree `e` in `a + 2` variables has the Gotzmann representation
  `a, …, a` with `e` entries
  (`MvPolynomial.IsHomogeneous.eventually_hilbertFunction_span_singleton_eq_gotzmannSum_iff`). For
  `x²` in two variables this is `0, 0`, so the Hilbert function is eventually `2`; for a quadric in
  three variables it is `1, 1`, so it is eventually `(d + 1) + d = 2d + 1`.
* A Hilbert function that is eventually zero has the empty Gotzmann representation.

## References

* G. Favacchio, *A numerical property of Hilbert functions and lex segment ideals*,
  arXiv:1710.09358v3 (2018), Definition 1.1 (O-sequences).
* C. Blancafort, *Hilbert functions of graded algebras over Artinian rings*, Theorem 2.8 and
  Definition 3.10.
-/

public section

open Filter MvPolynomial Nat TauCeti

namespace TauCeti.Examples.HilbertFunction

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type*} [Field k]

/-- The sequence `1, 3, 3, 2, 0, 0, …` is an O-sequence, so some proper homogeneous ideal in three
variables has it as its Hilbert function. -/
example : ∃ I : Ideal (MvPolynomial (Fin 3) k), I.IsHomogeneous (homogeneousSubmodule (Fin 3) k) ∧
    I ≠ ⊤ ∧ ∀ d, I.hilbertFunction d = [1, 3, 3, 2].getD d 0 := by
  refine Ideal.exists_isHomogeneous_hilbertFunction_eq_iff.2 ⟨⟨by simp, fun d _ ↦ ?_⟩, by simp⟩
  match d with
  | 1 =>
    rw [show [1, 3, 3, 2].getD 1 0 = choose 3 1 by decide, macaulayUpper_choose one_pos]
    decide
  | 2 =>
    rw [show [1, 3, 3, 2].getD 2 0 = choose 3 2 by decide, macaulayUpper_choose two_pos]
    decide
  | d + 3 => simp

/-- `5^⟨2⟩ = 7`, because `5 = C(3, 2) + C(2, 1)`. So a sequence `h` with `h 2 = 5` and `h 3 = 8`,
such as `1, 3, 5, 8, …`, is not an O-sequence. -/
example {h : ℕ → ℕ} (h2 : h 2 = 5) (h3 : h 3 = 8) : ¬ IsOSequence h := fun hh ↦ by
  have h7 : macaulayUpper 2 5 = 7 := calc
    macaulayUpper 2 5 = macaulayUpper 2 (choose 3 2 + choose 2 1) := by
      rw [show choose 3 2 + choose 2 1 = 5 by decide]
    _ = choose 4 3 + choose 3 2 := by
      rw [macaulayUpper_choose_add (by decide), macaulayUpper_choose one_pos]
    _ = 7 := by decide
  simpa [h2, h3, h7] using hh.succ_le_macaulayUpper 2 two_pos

/-- In no variables the only Hilbert function of a proper homogeneous ideal is `1, 0, 0, …`. -/
example {h : ℕ → ℕ} :
    (∃ I : Ideal (MvPolynomial (Fin 0) k), I.IsHomogeneous (homogeneousSubmodule (Fin 0) k) ∧
      I ≠ ⊤ ∧ ∀ d, I.hilbertFunction d = h d) ↔ h = Pi.single 0 1 := by
  rw [Ideal.exists_isHomogeneous_hilbertFunction_eq_iff, Fintype.card_fin]
  constructor
  · rintro ⟨hh, h1⟩
    funext d
    rcases d.eq_zero_or_pos with rfl | hd
    · simp [hh.zero]
    · simp [hh.eq_zero_of_le (Nat.le_zero.1 h1) hd, hd.ne']
  · rintro rfl
    exact ⟨⟨by simp, fun d _ ↦ by simp⟩, by simp⟩

/-- The Gotzmann representation of the ideal of `x²` in two variables is `0, 0`. -/
example (l : List ℕ) :
    (l.Pairwise (· ≥ ·) ∧ ∀ᶠ d in atTop,
      (Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 2) k)}).hilbertFunction d = l.gotzmannSum d) ↔
      l = [0, 0] :=
  (isHomogeneous_X_pow 0 2).eventually_hilbertFunction_span_singleton_eq_gotzmannSum_iff
    (Fintype.card_fin 2) (pow_ne_zero 2 (X_ne_zero 0))

/-- The Gotzmann representation of the ideal of a nonzero quadratic form in three variables is
`1, 1`. -/
example {q : MvPolynomial (Fin 3) k} (hq : q.IsHomogeneous 2) (hq0 : q ≠ 0) (l : List ℕ) :
    (l.Pairwise (· ≥ ·) ∧ ∀ᶠ d in atTop, (Ideal.span {q}).hilbertFunction d = l.gotzmannSum d) ↔
      l = [1, 1] :=
  hq.eventually_hilbertFunction_span_singleton_eq_gotzmannSum_iff (Fintype.card_fin 3) hq0

/-- A Hilbert function that is eventually zero has the empty Gotzmann representation. -/
example {n : ℕ} {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    (h0 : ∀ᶠ d in atTop, I.hilbertFunction d = 0) {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    (h : ∀ᶠ d in atTop, I.hilbertFunction d = l.gotzmannSum d) : l = [] :=
  hI.existsUnique_gotzmannRepresentation.unique ⟨hl, h⟩ ⟨.nil, by simpa using h0⟩

end TauCeti.Examples.HilbertFunction
