/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EulerProduct.SymPower
import Mathlib.Tactic.ComputeDegree

/-!
# Checks for Euler factors of symmetric powers

* For the discriminant form `Δ` (weight `12`), the Satake parameters at `2` have sum
  `τ(2) = -24` and product `2 ^ 11`, so `α ^ 2 + α β + β ^ 2 = 576 - 2048 = -1472` and the
  symmetric square factor at `2` is `1 + 1472 x - 2 ^ 11 · 1472 x ^ 2 - 2 ^ 33 x ^ 3`.
* At a prime dividing the level a newform has Satake parameters `{a_p, 0}`, and only the
  factor `j = n` survives: the Euler polynomial then has degree `1`, not `n + 1`.
-/

public section

open TauCeti Polynomial

namespace TauCeti.Examples.NumberTheory.EulerProduct

/-- The symmetric square Euler factor of `Δ` at `2`. -/
example {R : Type*} [CommRing R] (α β x : R) (hs : α + β = -24) (hp : α * β = 2 ^ 11) :
    symPowerEulerFactor 2 α β x = 1 + 1472 * x - 2 ^ 11 * 1472 * x ^ 2 - 2 ^ 33 * x ^ 3 := by
  rw [symPowerEulerFactor_two, hs, hp]
  ring

/-- With a vanishing parameter only one linear factor is nontrivial. -/
example {R : Type*} [CommRing R] (α x : R) :
    symPowerEulerFactor 2 α 0 x = 1 - α ^ 2 * x := by
  simp [symPowerEulerFactor_def, Finset.prod_range_succ]

/-- With a vanishing parameter the Euler polynomial of the symmetric square has degree `1`. -/
example : (symPowerEulerPolynomial 2 (1 : ℚ) 0).natDegree = 1 := by
  rw [symPowerEulerPolynomial_def]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
  norm_num
  compute_degree!

end TauCeti.Examples.NumberTheory.EulerProduct
