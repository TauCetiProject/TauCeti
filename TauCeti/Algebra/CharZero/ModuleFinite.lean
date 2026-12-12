/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Infinite rings that are finite over the integers have characteristic zero

A ring that is finitely generated as a `ℤ`-module and has positive characteristic `q` is a
finitely generated module over the finite ring `ZMod q`, hence finite. So an infinite ring that is
a finite `ℤ`-module has characteristic zero. This is how the hypotheses `[Infinite S]` and
`[Module.Finite ℤ S]`, under which Mathlib states results on absolute norms such as
`Ideal.pow_inertiaDeg`, give the injectivity of `ℤ → S`.

## Main results

* `TauCeti.charZero_of_infinite_of_moduleFinite_int`: an infinite ring that is a finite
  `ℤ`-module has characteristic zero.
-/

public section

namespace TauCeti

/-- An infinite ring that is finitely generated as a `ℤ`-module has characteristic zero: in
characteristic `q ≠ 0` it would be a finite module over the finite ring `ZMod q`. -/
theorem charZero_of_infinite_of_moduleFinite_int (S : Type*) [Ring S] [Infinite S]
    [Module.Finite ℤ S] : CharZero S := by
  obtain ⟨q, hq⟩ := CharP.exists S
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · exact CharP.charP_to_charZero S
  · have : NeZero q := ⟨hq0.ne'⟩
    let _ : Algebra (ZMod q) S := ZMod.algebra S q
    have : Module.Finite (ZMod q) S := Module.Finite.of_restrictScalars_finite ℤ (ZMod q) S
    have : Finite S := Module.finite_of_finite (ZMod q)
    exact (not_finite S).elim

/-- `ZMod 2` is finite over `ℤ` and has characteristic `2`: infinitude cannot be dropped. -/
example : Module.Finite ℤ (ZMod 2) ∧ ¬CharZero (ZMod 2) :=
  ⟨inferInstance, fun h ↦ absurd (h.cast_injective (a₁ := 2) (a₂ := 0) (by decide)) (by decide)⟩

end TauCeti
