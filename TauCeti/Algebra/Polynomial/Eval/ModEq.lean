/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Polynomial.Div

/-!
# Values of integer polynomials modulo an integer

The value of an integer polynomial modulo `m` depends only on the argument modulo `m`. Hence
whether `m` divides a value depends only on the residue of the argument, and an argument at which
`n ≠ 0` divides no value of a family of polynomials can be looked for among `0, …, n - 1`.

## Main results

* `Int.ModEq.eval`: congruent arguments give congruent values of an integer polynomial.
* `Polynomial.dvd_eval_emod_iff`: `m ∣ G(a % m)` exactly when `m ∣ G(a)`.
* `Polynomial.exists_nat_lt_forall_not_dvd_eval_iff`: for a family of integer polynomials and
  `n ≠ 0`, there is a common integer argument at which `n` divides no value exactly when there is
  one among `0, …, n - 1`.

## References

* The lemmas are adapted from the formalization by CraziedAres in
  https://github.com/TauCetiProject/TauCeti/pull/48083.
-/

public section

namespace Polynomial

variable {n : ℕ}

/-- The value of an integer polynomial modulo `m` depends only on the argument modulo `m`. -/
@[gcongr]
theorem _root_.Int.ModEq.eval {m a b : ℤ} (h : a ≡ b [ZMOD m]) (G : ℤ[X]) :
    G.eval a ≡ G.eval b [ZMOD m] :=
  Int.modEq_iff_dvd.2 (h.dvd.trans (sub_dvd_eval_sub b a G))

/-- Divisibility by `m` of a value of an integer polynomial depends only on the residue of the
argument modulo `m`. -/
@[simp]
theorem dvd_eval_emod_iff (G : ℤ[X]) (m a : ℤ) : m ∣ G.eval (a % m) ↔ m ∣ G.eval a :=
  ((Int.mod_modEq a m).eval G).dvd_iff

/-- An integer argument at which `n ≠ 0` divides no value of a family of integer polynomials can
be taken among the natural numbers below `n`. -/
theorem exists_nat_lt_forall_not_dvd_eval_iff {ι : Sort*} (F : ι → ℤ[X]) (hn : n ≠ 0) :
    (∃ a < n, ∀ i, ¬(n : ℤ) ∣ (F i).eval (a : ℤ)) ↔ ∃ a : ℤ, ∀ i, ¬(n : ℤ) ∣ (F i).eval a := by
  refine ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  have hn0 : (n : ℤ) ≠ 0 := mod_cast hn
  refine ⟨a.natMod n, Int.natMod_lt hn, ?_⟩
  simpa only [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg a hn0), dvd_eval_emod_iff] using ha

end Polynomial
