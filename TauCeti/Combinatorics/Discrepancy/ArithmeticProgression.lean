/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.SetSystem

import Mathlib.Algebra.Order.Ring.Abs

/-!
# The arithmetic progressions in an interval

For a natural number `n`, the family `TauCeti.arithProg n` of arithmetic progressions in
`{0, ..., n - 1}` is indexed by triples `(a, d, ℓ)` with `a < n`, `d < n` and `ℓ ≤ n`: the set of
the triple is the set of points `x < n` of the form `a + k * d` with `k < ℓ`. Every arithmetic
progression contained in `{0, ..., n - 1}` occurs in the family, and with `d = 0` the set of a
triple is a single point or empty. For `n = 0` the index type is empty.

## Main definitions

* `TauCeti.arithProg n`: the family of arithmetic progressions in `{0, ..., n - 1}`.

## Main statements

* `TauCeti.mem_arithProg`: membership in a set of the family.
* `TauCeti.arithProg_singleton`: a triple of length `1` gives a single point.
* `TauCeti.one_le_setSystemDisc_arithProg`: for `0 < n` the discrepancy of the family is at
  least `1`.

## References

* N. Bansal and A. Nikolov, *Discrepancy Theory: An Algorithmic and Geometric Perspective*,
  arXiv:2608.00140v1 (2026).
-/

public section

namespace TauCeti

open Finset

/-- The arithmetic progressions in `{0, ..., n - 1}`: for a start `a < n`, a difference `d < n`
and a length `ℓ ≤ n`, the set of the points `x < n` of the form `a + k * d` with `k < ℓ`. -/
def arithProg (n : ℕ) (p : Fin n × Fin n × Fin (n + 1)) : Finset (Fin n) :=
  univ.filter fun x : Fin n => ∃ k ∈ range p.2.2, (x : ℕ) = p.1 + k * p.2.1

/-- Unfolding the arithmetic progression of an index triple. -/
theorem arithProg_def (n : ℕ) (p : Fin n × Fin n × Fin (n + 1)) :
    arithProg n p = univ.filter fun x : Fin n => ∃ k ∈ range p.2.2, (x : ℕ) = p.1 + k * p.2.1 :=
  (rfl)

/-- A point `x` lies in the arithmetic progression of the triple `p = (a, d, ℓ)` exactly when
`x = a + k * d` for some `k < ℓ`. -/
@[simp]
theorem mem_arithProg {n : ℕ} {p : Fin n × Fin n × Fin (n + 1)} {x : Fin n} :
    x ∈ arithProg n p ↔ ∃ k < (p.2.2 : ℕ), (x : ℕ) = p.1 + k * p.2.1 := by
  simp [arithProg_def]

/-- The arithmetic progression of length `1` with start `a` is the single point `a`. -/
theorem arithProg_singleton {n : ℕ} (a d : Fin n) : arithProg n (a, d, 1) = {a} := by
  have h1 : 1 < n + 1 := Nat.succ_lt_succ a.pos
  ext x
  simp [Fin.ext_iff, Nat.mod_eq_of_lt h1]

/-- For `0 < n`, the discrepancy of the arithmetic progressions in `{0, ..., n - 1}` is at least
`1`: every colouring has imbalance `1` on a single point. -/
theorem one_le_setSystemDisc_arithProg {n : ℕ} (hn : 0 < n) :
    1 ≤ setSystemDisc (arithProg n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (le_setSystemDisc_iff _).2 fun x ↦ ⟨(⟨0, hn⟩, ⟨0, hn⟩, 1), ?_⟩
  rw [arithProg_singleton, sum_singleton, abs_unit_intCast]

end TauCeti
