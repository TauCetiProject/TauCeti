/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.SquarefreeTotientSum.Asymptotic

/-!
# The finite range of Montgomery and Vaughan's diagonal bound

Montgomery and Vaughan's weighted large sieve proves the Brun–Titchmarsh inequality with
constant `2` from the lower bound `log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)` for every real
`u ≥ 6`. Büthe's explicit asymptotic gives this bound from `10⁹` on
(`TauCeti.log_add_le_sum_Icc_moebius_sq_div_totient`), so it is equivalent to its finite
range `6 ≤ u < 10⁹`, which this file states as a hypothesis.

## Main results

* `TauCeti.MVDiagonalFiniteRange`: the finite-range proposition `log u + 1.07 ≤ S(u)` for
  `6 ≤ u < 10⁹`, with its unfolding `TauCeti.mvDiagonalFiniteRange_def`.
* `TauCeti.mvDiagonalFiniteRange_iff`: its equivalence with the bound for every `u ≥ 6`.

## References

* H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), Lemma 7.
* J. Büthe, *A Brun–Titchmarsh inequality for weighted sums over prime numbers*, Acta Arith.
  166 (2014), Lemma 4.5.
-/

public section

open Finset Real
open scoped ArithmeticFunction.Moebius Nat

namespace TauCeti

/-- **Montgomery and Vaughan's diagonal bound on its finite range**: for every real `u` with
`6 ≤ u < 10⁹`, `log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)`. From `10⁹` on, the bound holds
unconditionally (`TauCeti.log_add_le_sum_Icc_moebius_sq_div_totient`). -/
def MVDiagonalFiniteRange : Prop :=
  ∀ u : ℝ, 6 ≤ u → u < 10 ^ 9 → log u + 1.07 ≤ ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q

/-- Unfolding `TauCeti.MVDiagonalFiniteRange`: the bound
`log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)` for every real `u` with `6 ≤ u < 10⁹`. -/
theorem mvDiagonalFiniteRange_def :
    MVDiagonalFiniteRange ↔
      ∀ u : ℝ, 6 ≤ u → u < 10 ^ 9 → log u + 1.07 ≤ ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q :=
  Iff.rfl

/-- `TauCeti.MVDiagonalFiniteRange` is equivalent to Montgomery and Vaughan's bound
`log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)` for every real `u ≥ 6`, since the range from `10⁹` on
is `TauCeti.log_add_le_sum_Icc_moebius_sq_div_totient`. -/
theorem mvDiagonalFiniteRange_iff :
    MVDiagonalFiniteRange ↔
      ∀ u : ℝ, 6 ≤ u → log u + 1.07 ≤ ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q := by
  refine ⟨fun h u hu ↦ ?_, fun h ↦ mvDiagonalFiniteRange_def.2 fun u hu _ ↦ h u hu⟩
  rcases lt_or_ge u (10 ^ 9) with hlt | hge
  · exact mvDiagonalFiniteRange_def.1 h u hu hlt
  · exact log_add_le_sum_Icc_moebius_sq_div_totient hge

end TauCeti
