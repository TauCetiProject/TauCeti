/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.FrobeniusRiesz.PrimeSide

import TauCeti.NumberTheory.DirichletCharacter.FrobeniusCoset.ChangeLevel

/-!
# Independence of the cyclotomic presentation of Frobenius Riesz sums

The prime side of the Frobenius Riesz expansion is invariant under pulling back the Artin map
along reduction of cyclotomic units. One can therefore compute the sum at a common multiple
of the levels of the characters and fields involved, even when that adds auxiliary primes to
the level.
-/

public section

namespace MonoidHom

/-- Enlarging the cyclotomic level by pullback leaves the Frobenius-restricted Riesz sum
unchanged. Neither positivity of the caps nor surjectivity of the map is needed. -/
@[simp] theorem frobeniusRieszSum_comp_unitsMap {M N : ℕ} [NeZero M] [NeZero N]
    {G : Type*} [Group G] (f : (ZMod M)ˣ →* G) (hMN : M ∣ N) (S : Finset G)
    (w : G → ℝ) (a : ℝ) :
    (f.comp (ZMod.unitsMap hMN)).frobeniusRieszSum S w a = f.frobeniusRieszSum S w a := by
  simp only [frobeniusRieszSum_def, primePowerFrobeniusCoset_comp_unitsMap]

end MonoidHom
