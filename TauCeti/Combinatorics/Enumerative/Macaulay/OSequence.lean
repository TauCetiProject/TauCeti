/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macaulay.Expansion
import TauCeti.Combinatorics.Enumerative.Macaulay.Operators

/-!
# O-sequences

An *O-sequence* is a function `h : ℕ → ℕ` with `h 0 = 1` that satisfies Macaulay's growth bound
`h (d + 1) ≤ (h d)^⟨d⟩` in every positive degree `d`, where `a^⟨d⟩` is the upper Macaulay operator
`Nat.macaulayUpper d a`. By Macaulay's theorem the O-sequences with `h 1 ≤ n` are exactly the
Hilbert functions of the quotients of a polynomial ring in `n` variables over a field by its proper
homogeneous ideals (`Ideal.exists_isHomogeneous_hilbertFunction_eq_iff`).

The growth bound says nothing about the step from degree zero to degree one, since the operator
has no meaning in degree zero. The value `h 1`, the number of variables that are needed, is
therefore free, and `h 1 ≤ n` bounds every later value by the number of monomials of that degree in
`n` variables (`TauCeti.IsOSequence.le_multichoose`).

## Main definitions

* `TauCeti.IsOSequence h`: the function `h` is an O-sequence.

## Main results

* `TauCeti.IsOSequence.le_multichoose`: an O-sequence with `h 1 ≤ n` is bounded by the numbers of
  monomials in `n` variables.
* `TauCeti.IsOSequence.eq_zero_of_le`: an O-sequence that reaches zero stays zero.
* `TauCeti.isOSequence_multichoose`: the numbers of monomials in `n` variables form an O-sequence.

## References

* C. Blancafort, *Hilbert functions of graded algebras over Artinian rings*,
  arXiv:math/9504203v1 (1995), Theorem 2.8.
* G. Favacchio, *A numerical property of Hilbert functions and lex segment ideals*,
  arXiv:1710.09358v3 (2018), Definition 1.1.
-/

public section

open Nat

namespace TauCeti

/-- An **O-sequence**: a function `h : ℕ → ℕ` with `h 0 = 1` and `h (d + 1) ≤ (h d)^⟨d⟩` for every
`d ≥ 1`, where `a^⟨d⟩` is the upper Macaulay operator. -/
structure IsOSequence (h : ℕ → ℕ) : Prop where
  /-- An O-sequence starts at one. -/
  zero : h 0 = 1
  /-- An O-sequence satisfies Macaulay's growth bound in positive degrees. -/
  succ_le_macaulayUpper : ∀ d, 0 < d → h (d + 1) ≤ macaulayUpper d (h d)

namespace IsOSequence

variable {h : ℕ → ℕ}

/-- An O-sequence with `h 1 ≤ n` is bounded by the number of monomials of degree `d` in `n`
variables. -/
theorem le_multichoose (hh : IsOSequence h) {n : ℕ} (hn : h 1 ≤ n) (d : ℕ) :
    h d ≤ n.multichoose d :=
  le_multichoose_of_succ_le_macaulayUpper hh.zero.le hn hh.succ_le_macaulayUpper d

/-- An O-sequence that reaches zero stays zero. -/
theorem eq_zero_of_le (hh : IsOSequence h) {d e : ℕ} (hd : h d = 0) (hde : d ≤ e) : h e = 0 := by
  induction e, hde using Nat.le_induction with
  | base => exact hd
  | succ e _ ih =>
    have he : 0 < e := Nat.pos_of_ne_zero fun he ↦ by simp [he, hh.zero] at ih
    simpa [ih] using hh.succ_le_macaulayUpper e he

end IsOSequence

/-- The numbers of monomials of each degree in `n` variables form an O-sequence. -/
theorem isOSequence_multichoose (n : ℕ) : IsOSequence n.multichoose where
  zero := multichoose_zero_right n
  succ_le_macaulayUpper d hd := by
    rw [multichoose_eq, multichoose_eq, macaulayUpper_choose hd]
    exact (congrArg (choose · (d + 1)) (by omega)).le

end TauCeti
