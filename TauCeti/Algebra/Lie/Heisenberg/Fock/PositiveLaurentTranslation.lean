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
The oscillator translation and zero creation comparisons retain the two boundary indices.
-/

public section

namespace TauCeti.HeisenbergFockSpace

open Polynomial _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

private theorem coeff_eval_inverse {A : Type*} [CommRing A] (f : Polynomial A) (n : ℤ) :
    (f.eval₂ HahnSeries.C (HahnSeries.single (-1) 1)).coeff n =
      if n ≤ 0 then f.coeff (-n).toNat else 0 := by
  classical
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [eval₂_add, HahnSeries.coeff_add, hf, hg, coeff_add]; split <;> simp
  | monomial m a =>
    simp only [eval₂_monomial, HahnSeries.single_pow, one_pow, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one]
    have hm : m • (-1 : ℤ) = -(m : ℤ) := by simp
    rw [hm, HahnSeries.coeff_single]
    by_cases hn : n ≤ 0
    · have he : n = -(m : ℤ) ↔ (-n).toNat = m := by omega
      simp [hn, coeff_monomial, Finsupp.single_apply, he, eq_comm]
    · have he : n ≠ -(m : ℤ) := by omega
      simp [hn, he]

/-- Every Laurent coefficient is the corresponding inverse-variable polynomial coefficient. -/
theorem positiveExponentialLaurent_coeff (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) (n : ℤ) :
    (positiveExponentialLaurent B h p).coeff n =
      if n ≤ 0 then (positiveExponential B h p).coeff (-n).toNat else 0 := by
  rw [positiveExponentialLaurent_apply]
  exact coeff_eval_inverse (positiveExponential B h p) n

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

/-- Zero creation multiplication has the positive inverse-variable boundary on every state. -/
theorem positiveExponentialLaurent_zero_creation_coeff (B : LinearMap.BilinForm R H)
    (h v : H) (p : HeisenbergFockSpace R H) (n : ℤ) :
    ι R (ℕ →₀ H) (Finsupp.single 0 v) * (positiveExponentialLaurent B h p).coeff n -
        (positiveExponentialLaurent B h (ι R (ℕ →₀ H) (Finsupp.single 0 v) * p)).coeff n =
      B h v • (positiveExponentialLaurent B h p).coeff (n + 1) := by
  have he := congrArg
    (fun f : Polynomial (HeisenbergFockSpace R H) ↦
      f.eval₂ HahnSeries.C (HahnSeries.single (-1) 1))
    (positiveExponential_zero_creation_boundary B h v p)
  have heval (q : HeisenbergFockSpace R H) :
      (positiveExponential B h q).eval₂ HahnSeries.C (HahnSeries.single (-1) 1) =
        positiveExponentialLaurent B h q := by
    exact (positiveExponentialLaurent_apply B h q).symm
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, heval] at he
  have hc := congrArg (fun f : HahnSeries ℤ (HeisenbergFockSpace R H) ↦ f.coeff n) he
  simpa [HahnSeries.C_apply, HahnSeries.single_mul_single,
    HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, Algebra.smul_def] using hc

/-- Every state has a finite interval of possibly nonzero Laurent coefficients. -/
theorem positiveExponentialLaurent_finite_interval (B : LinearMap.BilinForm R H)
    (h : H) (p : HeisenbergFockSpace R H) :
    ∃ N : ℕ, ∀ n : ℤ, n < -(N : ℤ) ∨ 0 < n →
      (positiveExponentialLaurent B h p).coeff n = 0 := by
  obtain ⟨N, hN⟩ := positiveExponential_coeff_eq_zero B h p
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [positiveExponentialLaurent_coeff]
  by_cases h0 : n ≤ 0
  · rw [ite_eq_left h0]
    apply hN
    omega
  · exact ite_eq_right h0

/-- The two Laurent comparisons combine on every state with an arbitrary zero creation input. -/
theorem positiveExponentialLaurent_translation_zero_creation_coeff
    (B : LinearMap.BilinForm R H) (h v : H) (p : HeisenbergFockSpace R H) (n : ℤ) :
    translation ((positiveExponentialLaurent B h p).coeff n) +
        ι R (ℕ →₀ H) (Finsupp.single 0 v) * (positiveExponentialLaurent B h p).coeff n -
        (positiveExponentialLaurent B h
          (translation p + ι R (ℕ →₀ H) (Finsupp.single 0 v) * p)).coeff n =
      (n + 1) • (positiveExponentialLaurent B h p).coeff (n + 1) +
        B h v • (positiveExponentialLaurent B h p).coeff (n + 1) := by
  rw [map_add, HahnSeries.coeff_add]
  linear_combination positiveExponentialLaurent_translation_coeff B h p n +
    positiveExponentialLaurent_zero_creation_coeff B h v p n

end TauCeti.HeisenbergFockSpace
