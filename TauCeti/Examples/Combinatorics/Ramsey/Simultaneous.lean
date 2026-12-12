/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Ramsey.Simultaneous
import TauCeti.Combinatorics.Ramsey.Uniformity.One

/-!
# Regression examples: the simultaneous Ramsey bound

For one uniformity (`k = 1`) with `r ≥ 1` colours and `t ≥ 1`, the simultaneous Ramsey bound is
the pigeonhole number `r (t - 1) + 1`: the hypergraph Ramsey number at uniformity one, which is
at least `t`.
-/

open Finset TauCeti

example (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    simultaneousRamseyBound (fun _ ↦ Fin r) 1 t = r * (t - 1) + 1 := by
  rw [simultaneousRamseyBound_succ, simultaneousRamseyBound_zero,
    hypergraphRamseyNumber_one_uniformity fun _ ↦ ht]
  simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  have := Nat.le_mul_of_pos_left (t - 1) hr
  omega

example : simultaneousRamseyBound (fun _ ↦ Fin 2) 1 3 = 5 := by
  rw [simultaneousRamseyBound_succ, simultaneousRamseyBound_zero,
    hypergraphRamseyNumber_one_uniformity (by decide)]
  simp
