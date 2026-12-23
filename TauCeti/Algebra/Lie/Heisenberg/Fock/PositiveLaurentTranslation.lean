/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.PositiveLaurent
public import TauCeti.Algebra.Lie.Heisenberg.Fock.PositiveTranslation

/-!
# Inverse-variable transport of the positive factor

Polynomial evaluation at the inverse Hahn monomial transports every integer coefficient.
The translation commutator retains the two boundary indices.
-/

public section

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

private theorem coeff_laurent_neg (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) (m : ℕ) :
    (positiveExponentialLaurent B h p).coeff (-(m : ℤ)) =
      (positiveExponential B h p).coeff m := by
  simp [positiveExponentialLaurent_coeff]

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
    rw [coeff_laurent_neg, coeff_laurent_neg]
    have hc := positiveExponential_translation_coeff B h p m
    cases m with
    | zero => simp [positiveExponentialLaurent_coeff]
    | succ m =>
      have hi : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
      rw [hi, coeff_laurent_neg]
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
