/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Hypergraph.Triadic.CountingParameters
import TauCeti.Combinatorics.Hypergraph.Triadic.Nontransversal

/-!
# Regression examples for the parameters of induced counting

These downstream examples evaluate the host-independent parameters of the induced counting lemma
for a pattern on `k = 3` vertices at the error `ε = 1 / 10`, through their public definitions.

* The edit and exceptional-mass parameter is `(ε / 6) / 3³ = 1 / 1620`.
* The error schedule is `(ε / 12) / (3³ · n³) = 1 / (3240 n³)` for `n ≥ 1`; at `n = 0` the maximum
  with one in its denominator gives `1 / 3240`.
* The number of vertex cells is `⌈24 · 3 / ε⌉ = 720`.
* With `m = 2` pair colors, a placement of three pattern vertices has at most `2³ = 8` routes and
  the per-route budget is `ε / 8`, so the budgets of all routes of a placement sum to at most `ε`.
-/

open Finset

namespace TauCeti

-- The edit and exceptional-mass parameter for three pattern vertices at `ε = 1 / 10`.
example : inducedCountingParameter3 3 (1 / 10) = 1 / 1620 := by
  norm_num [inducedCountingParameter3_def]

-- The error schedule for three pattern vertices at `ε = 1 / 10`, at every `n ≥ 1`.
example {n : ℕ} (hn : 1 ≤ n) : inducedCountingSchedule3 3 (1 / 10) n = 1 / (3240 * n ^ 3) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  rw [inducedCountingSchedule3_def, show Nat.choose 3 2 = 3 by decide, max_eq_right hn']
  norm_num
  ring

-- At `n = 0` the schedule is `1 / 3240`, not `1 / 0`.
example : inducedCountingSchedule3 3 (1 / 10) 0 = 1 / 3240 := by
  norm_num [inducedCountingSchedule3_def]

-- The number of vertex cells for three pattern vertices at `ε = 1 / 10`.
example : diagonalControl3 3 (1 / 10) = 720 := by
  rw [diagonalControl3_def, show Nat.choose 3 2 = 3 by decide, Nat.ceil_eq_iff (by norm_num)]
  norm_num

variable {V : Type*} [Fintype V] [DecidableEq V] {κ : Type*}

-- With two pair colors, the per-route budget for three pattern vertices is `ε / 8`.
example (C : TriadicComplex3 V) (hC : C.pairColorCount = 2) (ε : ℝ) :
    routeBudget3 C 3 ε = ε / 8 := by
  rw [routeBudget3_def, hC, show Nat.choose 3 2 = 3 by decide]
  norm_num

-- With two pair colors, a placement of three pattern vertices has at most `8` routes, and the
-- per-route budgets of all of them sum to at most `ε`.
example (C : TriadicComplex3 V) (hC : C.pairColorCount = 2) {F : FiniteColored3Pattern κ}
    (hF : F.k = 3) (φ : PatternPlacement3 C F) {ε : ℝ} (hε : 0 ≤ ε) :
    Fintype.card (PairColorPlacement3 φ) ≤ 8 ∧
      ∑ _ψ : PairColorPlacement3 φ, routeBudget3 C 3 ε ≤ ε := by
  have h8 : Fintype.card (PairColorPlacement3 φ) ≤ 8 := by
    simpa [hC, hF] using PairColorPlacement3.card_le_pairColorCount_pow (φ := φ)
  refine ⟨h8, ?_⟩
  rw [sum_const, card_univ, nsmul_eq_mul]
  calc (Fintype.card (PairColorPlacement3 φ) : ℝ) * routeBudget3 C 3 ε
      ≤ (C.pairColorCount : ℝ) ^ Nat.choose 3 2 * routeBudget3 C 3 ε := by
        gcongr
        · exact routeBudget3_nonneg C 3 hε
        · rw [hC, show Nat.choose 3 2 = 3 by decide]
          exact_mod_cast h8
    _ ≤ ε := routeBudget3_charge C 3 hε

end TauCeti
