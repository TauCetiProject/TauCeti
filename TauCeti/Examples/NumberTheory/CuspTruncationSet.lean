/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.CuspTruncationSet

/-!
# Checks for the cusp counting function

For `(a,b) = (2,3)`: `ℓ(2,3,12) = 1`, from `(i,j) = (3,2)` alone, and `ℓ(2,3,6) = 0`, since
the only representations `6 = 2·3 + 3·0 = 2·0 + 3·2` each have a zero coefficient. The set
`S(2,3,1) = {1,…,10} ∪ {12}` has `11` elements and its coprime part `T(2,3,1) = {1,5,7}` has `3`.
For `(a,b) = (2,5)`, `T(2,5,0) = {1,3}` has `2` elements.
-/

open TauCeti

example : cuspCount 2 3 12 = 1 := by
  simpa using cuspCount_mul_left (a := 2) (b := 3) (by decide) (by decide) (by decide) 6

example : cuspCount 2 3 6 = 0 := by
  simpa using cuspCount_mul_mul (a := 2) (b := 3) (by decide) (by decide) (by decide) 1

example : (cuspTruncationSet 2 3 1 : Set ℕ).ncard = 11 := by
  have := ncard_cuspTruncationSet (a := 2) (b := 3) (by decide) (by decide) (by decide) 1
  omega

example : (cuspCoprimeSet 2 3 1 : Set ℕ).ncard = 3 := by
  have := ncard_cuspCoprimeSet (a := 2) (b := 3) (by decide) (by decide) (by decide) 1
  omega

example : (cuspCoprimeSet 2 5 0 : Set ℕ).ncard = 2 := by
  have := ncard_cuspCoprimeSet (a := 2) (b := 5) (by decide) (by decide) (by decide) 0
  omega
