/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.HitBefore

/-!
# A hitting probability on a path with unequal conductances

On the path `0 — 1 — 2` with conductances `c(0, 1) = 1` and `c(1, 2) = 2`, the random walk started
at the middle vertex steps to `0` with probability `1/3` and to `2` with probability `2/3`, so it
reaches `2` before `0` with probability `2/3`. The example derives this value from the boundary
values and the mean-value property of `TauCeti.ElectricalNetwork.hitBefore`, without computing any
path probability directly. The value is the harmonic extension of `0` at `0` and `1` at `2`, and it
differs from the value `1/2` of the path with unit conductances.
-/

public section

namespace TauCeti.Examples.ElectricalNetworkHitBefore

open TauCeti ElectricalNetwork

/-- The path `0 — 1 — 2` with conductances `1` and `2`. -/
noncomputable def pathNetwork : ElectricalNetwork (Fin 3) where
  cond i j := ![![0, 1, 0], ![1, 0, 2], ![0, 2, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The conductances of the path with conductances `1` and `2`. -/
theorem pathNetwork_cond (i j : Fin 3) :
    pathNetwork.cond i j = ![![0, 1, 0], ![1, 0, 2], ![0, 2, 0]] i j :=
  (rfl)

/-- Started at the middle vertex, the walk reaches `2` before `0` with probability `2/3`. -/
theorem hitBefore_pathNetwork : pathNetwork.hitBefore {2} {0} 1 = 2 / 3 := by
  have h₀ : pathNetwork.cond 1 0 = 1 := by simp [pathNetwork]
  have h₁ : pathNetwork.cond 1 1 = 0 := by simp [pathNetwork]
  have h₂ : pathNetwork.cond 1 2 = 2 := by simp [pathNetwork]
  have hw : pathNetwork.weight 1 = 3 := by
    rw [weight_eq_sum, Fin.sum_univ_three, h₀, h₁, h₂]
    norm_num
  have h := hitBefore_eq_sum (N := pathNetwork) (A := {2}) (B := {0}) (x := 1)
    (by rw [hw]; norm_num) (by decide) (by decide)
  rw [Fin.sum_univ_three, hitBefore_eq_zero_of_mem (x := 0) (Set.mem_singleton _),
    hitBefore_eq_one_of_mem_of_notMem (x := 2) (Set.mem_singleton _) (by decide), hw, h₀, h₁,
    h₂] at h
  linarith

end TauCeti.Examples.ElectricalNetworkHitBefore
