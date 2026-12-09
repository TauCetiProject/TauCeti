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

open FractionalIdeal NumberField NumberField.IsCMField
open scoped nonZeroDivisors

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

private theorem natCard_quotient_pi_of_eq_spanSingleton_mul (ι : Type*) [Fintype ι]
    (I J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) {ε : 𝓞 E} {N : ℕ}
    (hJ : (J : FractionalIdeal (𝓞 E)⁰ E) = spanSingleton (𝓞 E)⁰ (ε : E) * I)
    (hε : (ε : E) * complexConj E (ε : E) = N) :
    Nat.card ((Submodule.pi (ι := ι) Set.univ fun _ ↦ (I : Submodule (𝓞 E) E)) ⧸
      (Submodule.pi Set.univ fun _ ↦ (J : Submodule (𝓞 E) E)).submoduleOf
        (Submodule.pi Set.univ fun _ ↦ (I : Submodule (𝓞 E) E))) =
      N ^ (Fintype.card (InfinitePlace E) * Fintype.card ι) := by
  have hle : spanSingleton (𝓞 E)⁰ (ε : E) ≤ 1 := by
    rw [← coeIdeal_span_singleton]
    exact coeIdeal_le_one
  have hJI : (J : FractionalIdeal (𝓞 E)⁰ E) ≤ I := by
    rw [hJ]
    exact mul_le_of_le_one_left' hle
  have hnorm : absNorm (spanSingleton (𝓞 E)⁰ (ε : E)) =
      (N : ℚ) ^ Fintype.card (InfinitePlace E) := by
    rw [← coeIdeal_span_singleton, coeIdeal_absNorm,
      absNorm_span_singleton_of_mul_complexConj_eq_natCast hε, Nat.cast_pow]
  have hI : absNorm (I : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 :=
    absNorm_eq_zero_iff.not.mpr I.ne_zero
  have H := natCard_quotient_pi_submoduleOf ι hJI
  rw [hJ]
  rw [hJ, map_mul, hnorm] at H
  simp only [mul_div_cancel_right₀ _ hI, ← pow_mul] at H
  exact_mod_cast H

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
  let J : (FractionalIdeal (𝓞 E)⁰ E)ˣ := Units.mk0 (spanSingleton (𝓞 E)⁰ (δ : E)⁻¹ * I)
    (mul_ne_zero (spanSingleton_ne_zero_iff.mpr (inv_ne_zero hd)) I.ne_zero)
  have hJ : (J : FractionalIdeal (𝓞 E)⁰ E) = spanSingleton (𝓞 E)⁰ (δ : E)⁻¹ * I :=
    Units.val_mk0 _
  -- Scaling the enlarged ideal by `δ` recovers the original ideal `I`.
  have hI : (I : FractionalIdeal (𝓞 E)⁰ E) = spanSingleton (𝓞 E)⁰ (δ : E) * J := by
    rw [hJ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hd, map_one, one_mul]
  have H := natCard_quotient_pi_of_eq_spanSingleton_mul ι J I hI hδ
  rwa [hJ] at H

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
  let ε := ringOfIntegersComplexConj E δ
  have hε : (ε : E) * complexConj E (ε : E) = N := by
    rw [coe_ringOfIntegersComplexConj, complexConj_apply_apply, mul_comm, hδ]
  have hne : (ε : E) ≠ 0 := left_ne_zero_of_mul (hε.trans_ne (Nat.cast_ne_zero.mpr hN))
  let J : (FractionalIdeal (𝓞 E)⁰ E)ˣ := Units.mk0 (spanSingleton (𝓞 E)⁰ (ε : E) * I)
    (mul_ne_zero (spanSingleton_ne_zero_iff.mpr hne) I.ne_zero)
  have hJ : (J : FractionalIdeal (𝓞 E)⁰ E) = spanSingleton (𝓞 E)⁰ (ε : E) * I := Units.val_mk0 _
  simpa only [J, Units.val_mk0, ε, coe_ringOfIntegersComplexConj] using
    natCard_quotient_pi_of_eq_spanSingleton_mul ι I J hJ hε

end TauCeti
