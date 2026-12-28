/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Positive.Laurent.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Positive.Translation

/-!
# Inverse-variable transport of the positive factor

Polynomial evaluation at the inverse Hahn monomial transports the translation identity.
The commutator at each integer index is given by the variable derivative of the
positive Laurent factor.
-/

public section

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Oscillator translation transports every integer coefficient with the variable derivative. -/
theorem positiveExponentialLaurent_translation_coeff (B : LinearMap.BilinForm R H)
    (h : H) (p : HeisenbergFockSpace R H) (n : ℤ) :
    translation ((positiveExponentialLaurent B h p).coeff n) -
        (positiveExponentialLaurent B h (translation p)).coeff n =
      (n + 1) • (positiveExponentialLaurent B h p).coeff (n + 1) := by
  by_cases hn : 0 < n
  · have hn1 : ¬ n + 1 ≤ 0 := by omega
    simp [positiveExponentialLaurent_coeff, not_le.mpr hn, hn1]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [positiveExponentialLaurent_coeff_neg_natCast, positiveExponentialLaurent_coeff_neg_natCast]
    have hc := positiveExponential_translation_coeff B h p m
    cases m with
    | zero => simp [positiveExponentialLaurent_coeff]
    | succ m =>
      have hi : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
      rw [hi, positiveExponentialLaurent_coeff_neg_natCast]
      cases m with
      | zero => simpa using hc
      | succ k =>
        have hk : 2 ≤ k + 1 + 1 := by omega
        have he : k + 1 + 1 - 1 = k + 1 := by omega
        simp only [ite_eq_left hk, he] at hc
        rw [hc]
        simp only [zsmul_eq_mul]
        push_cast
        ring

end TauCeti.HeisenbergFockSpace
