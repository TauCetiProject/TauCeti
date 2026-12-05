/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AbsNorm
public import TauCeti.NumberTheory.NumberField.FractionalIdeal.PiIndex

/-!
# Indices of the scaled lattices in theta Fourier inversion

If `δ` is an algebraic integer in a CM field with `δ * conj δ = N ≠ 0`, the quotients
`δ⁻¹ Iⁿ / Iⁿ` and `Iⁿ / conj(δ) Iⁿ` have order `N ^ (f * n)`, where `f` is the number
of infinite places and `Iⁿ` is the Cartesian power. These quotients index the translations and
the characters used to recover a theta section of the smaller lattice.

This gives the cardinality input `New.card_representatives_idealLattice` of
[lsernau/grh-lean, `Lib/Weil/Construction/FourierInversion.lean`][short-proof].
Here the index is computed using the absolute norm ratio of fractional ideals.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/FourierInversion.lean
-/

public section

open NumberField NumberField.IsCMField
open scoped nonZeroDivisors

namespace FractionalIdeal

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- If `δ * conj δ = N ≠ 0`, the quotient `δ⁻¹ Iⁿ / Iⁿ` has order `N ^ (f * n)`,
where `f` is the number of infinite places. -/
theorem natCard_quotient_pi_spanSingleton_inv_mul (ι : Type*) [Fintype ι]
    (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) {δ : 𝓞 E} {N : ℕ} (hN : N ≠ 0)
    (hδ : (δ : E) * complexConj E (δ : E) = N) :
    Nat.card ((Submodule.pi (ι := ι) Set.univ fun _ ↦
      ((spanSingleton (𝓞 E)⁰ (δ : E)⁻¹ * I : FractionalIdeal (𝓞 E)⁰ E) :
        Submodule (𝓞 E) E)) ⧸
      (Submodule.pi Set.univ fun _ ↦ (I : Submodule (𝓞 E) E)).submoduleOf
        (Submodule.pi Set.univ fun _ ↦
          ((spanSingleton (𝓞 E)⁰ (δ : E)⁻¹ * I : FractionalIdeal (𝓞 E)⁰ E) :
            Submodule (𝓞 E) E))) = N ^ (Fintype.card (InfinitePlace E) * Fintype.card ι) := by
  have hd : (δ : E) ≠ 0 := left_ne_zero_of_mul (hδ.trans_ne (Nat.cast_ne_zero.mpr hN))
  let J := Units.mk0 _ (mul_ne_zero (spanSingleton_ne_zero_iff.mpr (inv_ne_zero hd)) I.ne_zero)
  have hJ : (J : FractionalIdeal (𝓞 E)⁰ E) = spanSingleton (𝓞 E)⁰ (δ : E)⁻¹ * I := by
    simp [J]
  have hle : spanSingleton (𝓞 E)⁰ (δ : E) ≤ 1 := by
    rw [← coeIdeal_span_singleton]
    exact coeIdeal_le_one
  have h₁ : (I : FractionalIdeal (𝓞 E)⁰ E) ≤ J := by
    rw [hJ, ← spanSingleton_inv]
    exact le_mul_of_one_le_left' (by
      simpa only [inv_one] using inv_anti_mono (spanSingleton_ne_zero_iff.mpr hd) hle)
  have hpn : absNorm (spanSingleton (𝓞 E)⁰ (δ : E)) =
      (N : ℚ) ^ Fintype.card (InfinitePlace E) := by
    rw [← coeIdeal_span_singleton, coeIdeal_absNorm,
      Ideal.absNorm_span_singleton_of_mul_complexConj hδ, Nat.cast_pow]
  have hI : absNorm (I : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 :=
    absNorm_eq_zero_iff.not.mpr I.ne_zero
  have hnormJ : absNorm (J : FractionalIdeal (𝓞 E)⁰ E) =
      ((N : ℚ) ^ Fintype.card (InfinitePlace E))⁻¹ * absNorm (I : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [hJ, map_mul, ← spanSingleton_inv, map_inv₀, hpn]
  have H := natCard_quotient_pi_submoduleOf ι h₁
  rw [hnormJ, hJ] at H
  simp only [div_mul_cancel_right₀ hI, inv_inv, ← pow_mul] at H
  exact_mod_cast H

/-- If `δ * conj δ = N ≠ 0`, the quotient `Iⁿ / conj(δ) Iⁿ` has order `N ^ (f * n)`,
where `f` is the number of infinite places. -/
theorem natCard_quotient_pi_spanSingleton_complexConj_mul (ι : Type*) [Fintype ι]
    (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) {δ : 𝓞 E} {N : ℕ} (hN : N ≠ 0)
    (hδ : (δ : E) * complexConj E (δ : E) = N) :
    Nat.card ((Submodule.pi (ι := ι) Set.univ fun _ ↦ (I : Submodule (𝓞 E) E)) ⧸
      (Submodule.pi Set.univ fun _ ↦
        ((spanSingleton (𝓞 E)⁰ (complexConj E (δ : E)) * I : FractionalIdeal (𝓞 E)⁰ E) :
          Submodule (𝓞 E) E)).submoduleOf
        (Submodule.pi Set.univ fun _ ↦ (I : Submodule (𝓞 E) E))) =
      N ^ (Fintype.card (InfinitePlace E) * Fintype.card ι) := by
  have hd : (δ : E) ≠ 0 := left_ne_zero_of_mul (hδ.trans_ne (Nat.cast_ne_zero.mpr hN))
  let ε := ringOfIntegersComplexConj E δ
  have hε : (ε : E) * complexConj E (ε : E) = N := by
    rw [coe_ringOfIntegersComplexConj, complexConj_apply_apply, mul_comm, hδ]
  have hconj : complexConj E (δ : E) ≠ 0 := (complexConj E).map_ne_zero_iff.mpr hd
  let K := Units.mk0 _ (mul_ne_zero (spanSingleton_ne_zero_iff.mpr hconj) I.ne_zero)
  have hK : (K : FractionalIdeal (𝓞 E)⁰ E) = spanSingleton (𝓞 E)⁰ (ε : E) * I := by
    simp [K, ε, coe_ringOfIntegersComplexConj]
  have hle : spanSingleton (𝓞 E)⁰ (ε : E) ≤ 1 := by
    rw [← coeIdeal_span_singleton]
    exact coeIdeal_le_one
  have h₂ : (K : FractionalIdeal (𝓞 E)⁰ E) ≤ I := by
    rw [hK]
    exact mul_le_of_le_one_left' hle
  have hpn : absNorm (spanSingleton (𝓞 E)⁰ (ε : E)) =
      (N : ℚ) ^ Fintype.card (InfinitePlace E) := by
    rw [← coeIdeal_span_singleton, coeIdeal_absNorm,
      Ideal.absNorm_span_singleton_of_mul_complexConj hε, Nat.cast_pow]
  have hI : absNorm (I : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 :=
    absNorm_eq_zero_iff.not.mpr I.ne_zero
  have H := natCard_quotient_pi_submoduleOf ι h₂
  rw [hK, map_mul, hpn] at H
  simp only [mul_div_cancel_right₀ _ hI, ← pow_mul] at H
  exact_mod_cast H

end FractionalIdeal
