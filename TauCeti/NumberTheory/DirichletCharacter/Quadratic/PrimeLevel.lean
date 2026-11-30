/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# Prime level: primitivity of the Legendre character

For an odd prime `p`, `DirichletCharacter.exists_quadraticChar_ringHomComp_eq_neg_one`
records that the Legendre character takes the value `-1` after transport to a coefficient ring.
If `-1 ≠ 1` there, `DirichletCharacter.conductor_quadraticChar_ringHomComp` uses
`DirichletCharacter.isPrimitive_of_ne_one_of_prime` to show that the conductor is `p`.
-/

public section

namespace DirichletCharacter

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- At an odd prime `p`, the Legendre character takes the value `-1` at some unit,
also after transporting its values from `ℤ` to `R`. -/
theorem exists_quadraticChar_ringHomComp_eq_neg_one (hp : p ≠ 2) :
    ∃ a : (ZMod p)ˣ, (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R) a = -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    simpa only [ZMod.ringChar_zmod_n] using hp
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hchar
  refine ⟨a, ?_⟩
  rw [MulChar.ringHomComp_apply, ha, map_neg, map_one]

/-- At an odd prime `p`, the Legendre character transported to `R` has conductor `p`
provided `-1 ≠ 1` in `R`. In particular it is primitive, as used over `ℤ` by
Bennett and Siksek, “A conjecture of Erdős, supersingular primes and short character sums”
(2020; DOI: 10.4007/annals.2020.191.2.2), in the proof of Proposition 6.1 (p. 372). -/
theorem conductor_quadraticChar_ringHomComp (hp : p ≠ 2) (hR : (-1 : R) ≠ 1) :
    DirichletCharacter.conductor ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R) :
      DirichletCharacter R p) = p := by
  let χ : DirichletCharacter R p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R)
  obtain ⟨a, ha⟩ := exists_quadraticChar_ringHomComp_eq_neg_one (R := R) hp
  have hχ : χ ≠ 1 := MulChar.ne_one_iff.mpr ⟨a, ha.trans_ne hR⟩
  exact (isPrimitive_def χ).mp (isPrimitive_of_ne_one_of_prime Fact.out hχ)

end DirichletCharacter
