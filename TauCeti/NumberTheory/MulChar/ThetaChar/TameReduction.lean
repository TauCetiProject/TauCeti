/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv

/-!
# Evaluating a labelled tame exponent using its residue

Adapted from the final character calculation of `New.GaloisRep.IsTameExponent.pow_apply_charName`
in `src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

namespace MulChar

/-- At level `q ^ f - 1`, the tame power of the root attached to a residue-field character
is the value of that character on the Artin residue, when the Kummer root reduces to the
specified residue after taking the norm exponent. -/
theorem pow_apply_thetaCharMulEquiv_eq_of_tame_reduction
    {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
    (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) (χ : MulChar k ℂ)
    {f a : ℕ} (hf : f ≠ 0) {z : K} {u : k}
    (hz : T z = Complex.exp (2 * Real.pi * Complex.I / (Nat.card k ^ f - 1 : ℕ)) ^ a)
    (hres : z ^ (∑ i ∈ Finset.range f, Nat.card k ^ i) = algebraMap k K u) :
    (T ^ a) (algebraMap k K (T.thetaCharMulEquiv hT χ)) = χ u := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hN : Nat.card k ^ f - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hf hq)
  have hsum : Nat.card k ^ f - 1 = (Nat.card k - 1) * ∑ i ∈ Finset.range f, Nat.card k ^ i := by
    rw [mul_comm, geom_sum_mul_of_one_le hq.le]
  let x := T.thetaCharMulEquiv hT χ
  have hx : algebraMap k K (x : k) ^ (Nat.card k - 1) = 1 := by
    rw [← Nat.card_units, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one,
      map_one]
  have hpair := T.thetaChar_apply_pow hx hN hsum hz
  rw [hres, T.thetaChar_thetaCharMulEquiv hT χ u] at hpair
  exact hpair.symm

end MulChar
