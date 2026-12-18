/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.WittVector.Big.Identities
import TauCeti.RingTheory.WittVector.Big.Teichmuller

/-!
# Checks for the relations between big Witt Frobenius and Verschiebung

The interchange formula gives `F_4 V_6 = 2 V_3 F_2`. Without coprimality the two operators need
not commute: on `Div(4) = {1, 2, 4}` the vector `F_2 V_2(1) = 2` has first coordinate `2`, whereas
`V_2 F_2(1) = V_2(1)` has first coordinate `0`. On `Div(2) = {1, 2}` the Teichmüller map is not
additive: `τ(-1) = -τ(1) + V_2 τ(1)`.
-/

open TauCeti BigWitt BigWittVector

-- `F_4 V_6 = 2 V_3 F_2`, where `S / 4 / 3` is identified with `S / 6 / 2`.
example {S : TruncationSet} {R : Type*} [CommRing R] (h : S / 4 / 3 ≤ S / 6 / 2)
    (x : BigWittVector (S / 6) R) :
    frobenius 4 (verschiebung 6 x) =
      ((2 : ℕ) : BigWittVector (S / 4) R) * verschiebung 3 (restrict h (frobenius 2 x)) :=
  frobenius_verschiebung_gcd 4 6 x

-- `F_2 V_2 ≠ V_2 F_2` on `W_{Div(4)}(ℤ)`, so coprimality of the indices is needed to commute them.
example : frobenius 2 (verschiebung 2 1 : BigWittVector (TruncationSet.divisors 4) ℤ) ≠
    verschiebung 2 (frobenius 2 1) := by
  intro h
  have h1 : 1 ∈ TruncationSet.divisors 4 / 2 := by simp
  simpa [map_ofNat] using congrArg (ghostMap · ⟨1, h1⟩) h

-- `τ(-1) = -τ(1) + V_2 τ(1)` in `W_{Div(2)}(ℤ)`: both sides have ghost components `(-1, 1)`.
example : teichmuller (TruncationSet.divisors 2) (-1 : ℤ) =
    -teichmuller _ 1 + verschiebung 2 (teichmuller _ 1) := by
  refine ghostMap_injective
    (fun p _ hp ↦ .of_ne_zero (Int.natCast_ne_zero.2 hp.ne_zero)) (funext fun ⟨n, hn⟩ ↦ ?_)
  rcases (Nat.dvd_prime Nat.prime_two).1 (TruncationSet.mem_divisors.1 hn).1 with rfl | rfl
  · simp
  · simp [ghostMap_verschiebung]
