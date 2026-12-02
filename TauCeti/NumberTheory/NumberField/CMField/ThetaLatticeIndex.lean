/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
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

namespace Ideal

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- If `δ * conj δ = N` in a CM field, the absolute norm of the ideal `(δ)` is `N` raised
to the number of infinite places. -/
theorem absNorm_span_singleton_of_mul_complexConj {δ : 𝓞 E} {N : ℕ}
    (hδ : (δ : E) * complexConj E (δ : E) = N) :
    absNorm (span {δ}) = N ^ Fintype.card (InfinitePlace E) := by
  have h (v : InfinitePlace E) : v (δ : E) ^ v.mult = (N : ℝ) := by
    calc
      v (δ : E) ^ v.mult = v ((δ : E) * complexConj E (δ : E)) := by
        rw [IsTotallyComplex.mult_eq, pow_two, map_mul, infinitePlace_complexConj]
      _ = (N : ℝ) := by rw [hδ, v.map_natCast]
  have heq := InfinitePlace.prod_eq_abs_norm (δ : E)
  simp only [h, Finset.prod_const, Finset.card_univ, ← Algebra.coe_norm_int] at heq
  rw [absNorm_span_singleton]
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at heq
  exact_mod_cast heq.symm

end Ideal

namespace FractionalIdeal

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The two fractional-ideal lattices in finite theta Fourier inversion have the same
quotient size. Multiplication by a scalar with `δ * conj δ = N ≠ 0` gives both
`[δ⁻¹ Iⁿ : Iⁿ]` and `[Iⁿ : conj(δ) Iⁿ]` equal to `N ^ (f * n)`. -/
theorem natCard_quotient_thetaLattices (ι : Type*) [Fintype ι]
    (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) {δ : 𝓞 E} {N : ℕ} (hN : N ≠ 0)
    (hδ : (δ : E) * complexConj E (δ : E) = N) :
    let L (J : FractionalIdeal (𝓞 E)⁰ E) :=
      Submodule.pi (R := 𝓞 E) (ι := ι) Set.univ fun _ ↦ (J : Submodule (𝓞 E) E)
    let A := L (spanSingleton (𝓞 E)⁰ (δ : E)⁻¹ * I)
    let B := L I
    let C := L (spanSingleton (𝓞 E)⁰ (complexConj E (δ : E)) * I)
    Nat.card (A ⧸ B.submoduleOf A) = N ^ (Fintype.card (InfinitePlace E) * Fintype.card ι) ∧
      Nat.card (B ⧸ C.submoduleOf B) = N ^ (Fintype.card (InfinitePlace E) * Fintype.card ι) := by
  intro L A B C
  have hd : (δ : E) ≠ 0 := by
    exact left_ne_zero_of_mul (hδ.trans_ne (Nat.cast_ne_zero.mpr hN))
  let ε := ringOfIntegersComplexConj E δ
  have hε : (ε : E) * complexConj E (ε : E) = N := by
    rw [coe_ringOfIntegersComplexConj, complexConj_apply_apply, mul_comm, hδ]
  have hpn (b : 𝓞 E) (hb : (b : E) * complexConj E (b : E) = N) :
      absNorm (spanSingleton (𝓞 E)⁰ (b : E)) = (N : ℚ) ^ Fintype.card (InfinitePlace E) := by
    rw [← coeIdeal_span_singleton, coeIdeal_absNorm,
      Ideal.absNorm_span_singleton_of_mul_complexConj hb, Nat.cast_pow]
  have hI : absNorm (I : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 :=
    absNorm_eq_zero_iff.not.mpr I.ne_zero
  have hle (b : 𝓞 E) : spanSingleton (𝓞 E)⁰ (b : E) ≤ 1 := by
    rw [← coeIdeal_span_singleton]
    exact coeIdeal_le_one
  let J := Units.mk0 _ (mul_ne_zero (spanSingleton_ne_zero_iff.mpr (inv_ne_zero hd)) I.ne_zero)
  have hconj : complexConj E (δ : E) ≠ 0 := (complexConj E).map_ne_zero_iff.mpr hd
  let K := Units.mk0 _ (mul_ne_zero (spanSingleton_ne_zero_iff.mpr hconj) I.ne_zero)
  have hJ : (J : FractionalIdeal (𝓞 E)⁰ E) = spanSingleton (𝓞 E)⁰ (δ : E)⁻¹ * I := rfl
  have hK : (K : FractionalIdeal (𝓞 E)⁰ E) = spanSingleton (𝓞 E)⁰ (ε : E) * I := by
    simp [K, ε, coe_ringOfIntegersComplexConj]
  have h₁ : (I : FractionalIdeal (𝓞 E)⁰ E) ≤ J := by
    rw [hJ, ← spanSingleton_inv]
    exact le_mul_of_one_le_left' (by
      simpa only [inv_one] using inv_anti_mono (spanSingleton_ne_zero_iff.mpr hd) (hle δ))
  have h₂ : (K : FractionalIdeal (𝓞 E)⁰ E) ≤ I := by
    rw [hK]
    exact mul_le_of_le_one_left' (hle ε)
  have H₁ := natCard_quotient_pi_submoduleOf ι h₁
  have H₂ := natCard_quotient_pi_submoduleOf ι h₂
  dsimp only at H₁ H₂
  have hnormJ : absNorm (J : FractionalIdeal (𝓞 E)⁰ E) =
      ((N : ℚ) ^ Fintype.card (InfinitePlace E))⁻¹ * absNorm (I : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [hJ, map_mul, ← spanSingleton_inv, map_inv₀, hpn δ hδ]
  rw [hnormJ, mul_comm _ (absNorm (I : FractionalIdeal (𝓞 E)⁰ E)), div_mul_eq_div_div,
    div_self hI, one_div, inv_inv, ← pow_mul] at H₁
  rw [hK, map_mul, hpn ε hε, mul_div_cancel_right₀ _ hI, ← pow_mul] at H₂
  exact ⟨by exact_mod_cast H₁, by exact_mod_cast H₂⟩

end FractionalIdeal
