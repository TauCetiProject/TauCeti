/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.RingTheory.Localization.Integral
import TauCeti.Algebra.CharP.RingHom

/-!
# Ring homomorphisms from the field of rational functions over the rationals

For an element `q` of a field `K`, there is a map of fields `ℚ(X) → K` with `X ↦ q` exactly when `q`
is transcendental over `ℤ`. In particular there is none when `K` has positive characteristic, for
example for `K = 𝔽_p(X)`, and none when `q` is an algebraic number, for example for `q = 2` in `ℚ`.

## Main results

* `TauCeti.exists_ratFunc_ringHom_apply_X_eq_iff`: the criterion.
* `TauCeti.isEmpty_ringHom_ratFunc_zmod`: there is no map of fields `ℚ(X) → 𝔽_p(X)`.
* `TauCeti.not_exists_ratFunc_ringHom_apply_X_eq_two`: no map of fields `ℚ(X) → ℚ` sends `X` to `2`.
-/

public section

open Polynomial

namespace TauCeti

/-- For a field `K` and `q ∈ K`, there is a map of fields `ℚ(X) → K` with `X ↦ q` exactly when `q`
is transcendental over `ℤ`. -/
theorem exists_ratFunc_ringHom_apply_X_eq_iff {K : Type*} [Field K] {q : K} :
    (∃ g : RatFunc ℚ →+* K, g RatFunc.X = q) ↔ Transcendental ℤ q := by
  constructor
  · rintro ⟨g, rfl⟩
    -- Of the two algebra structures over `ℚ` and over `ℤ`, take the one which is used by
    -- `RatFunc.transcendental_X` and the one which is used by `RingHom.toIntAlgHom`.
    let : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
    let : Algebra ℤ (RatFunc ℚ) := Ring.toIntAlgebra _
    have hX : Transcendental ℤ (RatFunc.X : RatFunc ℚ) :=
      (RatFunc.transcendental_X (K := ℚ)).restrictScalars (algebraMap ℤ ℚ).injective_int
    exact (isAlgebraic_algHom_iff g.toIntAlgHom g.injective).not.mpr hX
  · intro hq
    have : CharZero K := by
      have : Algebra.Transcendental ℤ K := ⟨⟨q, hq⟩⟩
      exact charZero_of_injective_algebraMap (Algebra.injective_of_transcendental (R := ℤ))
    have hq' : Transcendental ℚ q := fun h => hq ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 h)
    exact ⟨RatFunc.liftRingHom (aeval q : ℚ[X] →ₐ[ℚ] K).toRingHom
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (transcendental_iff_injective.1 hq')), by simp⟩

/-- For a prime `p` there is no map of fields `ℚ(X) → 𝔽_p(X)`. -/
theorem isEmpty_ringHom_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    IsEmpty (RatFunc ℚ →+* RatFunc (ZMod p)) :=
  isEmpty_ringHom_of_charZero_of_charP _ _ p (Fact.out : p.Prime).ne_zero

/-- No map of fields `ℚ(X) → ℚ` sends `X` to `2`. -/
theorem not_exists_ratFunc_ringHom_apply_X_eq_two :
    ¬ ∃ g : RatFunc ℚ →+* ℚ, g RatFunc.X = 2 := by
  rw [exists_ratFunc_ringHom_apply_X_eq_iff]
  exact fun h => h (isAlgebraic_algebraMap (R := ℤ) (2 : ℤ))

end TauCeti
