/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Enumerative.FixedSizeSampling

/-!
# Regression examples: fixed-size sampling against Bernoulli sampling

Take `P = {0, 1}`, rate `1/2` and size `s = 1`, a mode since `3 · 1/2 ∈ [1, 2]`, and the property
of containing `0`. The subsets of `P` with the property are `{0}` and `{0, 1}`, of probability
`1/4` each under independent sampling, so the comparison bounds the number of `1`-subsets with the
property by `(2 + 1) · C(2, 1) · 1/2 = 3`. The true count is `1`.
-/

open Finset TauCeti

-- The comparison bounds the `1`-subsets of `{0, 1}` containing `0` by `3`, with rational rates.
example : (#(({0, 1} : Finset ℕ).powersetCard 1 |>.filter (0 ∈ ·)) : ℚ) ≤ 3 := by
  have h := card_filter_powersetCard_le_mul_sum_pow_mul_pow (P := ({0, 1} : Finset ℕ)) (s := 1)
    (p := (1 / 2 : ℚ)) (by norm_num) (0 ∈ ·)
  have hfam : ({0, 1} : Finset ℕ).powerset.filter (0 ∈ ·) = {{0}, {0, 1}} := by decide
  rw [hfam, sum_pair (by decide)] at h
  norm_num at h
  exact_mod_cast h
