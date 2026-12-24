/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.QExpansion
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The Sturm bound modulo an ideal at level one

Let `f` be a level-one modular form of weight `k` whose `q`-expansion has all its coefficients
in a ring `R ⊆ ℂ`, for instance the ring of integers of a number field embedded in `ℂ`. If the
coefficients of `qⁿ` for `12 n ≤ k` lie in an ideal `J` of `R`, then every coefficient lies in
`J` (`ModularForm.coeff_mem_of_sturm_bound_levelOne`). Equivalently, two such forms of the same
weight whose coefficients are congruent modulo `J` through `⌊k / 12⌋` are congruent modulo `J`
at every coefficient (`ModularForm.coeff_sub_mem_of_sturm_bound_levelOne`). The coefficient of
`q⁰` is part of the hypothesis: in weight `0` the constant forms `1` and `0` differ only there.
The ideal is arbitrary, not necessarily prime or a prime power.

This congruence does not follow from Mathlib's Sturm bound over `ℂ`
(`ModularForm.sturm_bound_levelOne`) applied to `f`, since a form whose first coefficients lie
in `J` need not vanish to high order at `∞`. The general statement is
`ModularForm.map_eq_zero_of_sturm_bound_levelOne`: the image of the coefficients under any ring
homomorphism `ψ : R →+* S` vanishes as soon as it vanishes through `⌊k / 12⌋`.

The proof is by induction on the weight, as in Mathlib's proof that `E₄` and `E₆` generate the
graded ring of level-one forms (`ModularForm.evalE₄E₆_surjective`), but run on coefficients
in `R`. Tracking the coefficients through the induction follows the proof of
`exists_finsupp_E₄_discriminant` in
`TauCeti/NumberTheory/ModularForms/LevelOne/E4Discriminant.lean`, which does so over a field.
In every nonnegative even weight `k ≠ 2` there is a form `E₄ᵃ E₆ᵇ` with integral `q`-expansion and
constant coefficient `1` (`TauCeti.ModularForm.exists_qExpansion_eq_map_intCast`). Subtracting
`a₀(f)` times it from `f` leaves a cusp form whose coefficients have the same images under `ψ`,
since `ψ (a₀(f)) = 0`. That cusp form is `Δ h` with `h` of weight `k - 12`, and `Δ = q u` with `u`
a unit of `ℤ⟦q⟧` (`TauCeti.exists_tateCurve_Δ_eq_X_mul`, the discriminant of the Tate curve). A
unit times `q` shifts the order of vanishing by exactly one over any ring, so `h` satisfies the
hypothesis in weight `k - 12`.
Odd weights, weight `2` and negative weights carry no nonzero form.

The injectivity of `R → ℂ` is needed: the coefficients in `R` must be determined by `f`.

## Main results

* `ModularForm.map_eq_zero_of_sturm_bound_levelOne`: the reduction of a level-one form along any
  ring homomorphism is zero as soon as its coefficients through `⌊k / 12⌋` are.
* `ModularForm.coeff_mem_of_sturm_bound_levelOne`: membership of all coefficients in an ideal
  follows from membership through `⌊k / 12⌋`.
* `ModularForm.coeff_sub_mem_of_sturm_bound_levelOne`: the same for the difference of two forms.

## References

* J. Sturm, *On the congruence of modular forms*, Number theory (New York, 1984–1985), Lecture
  Notes in Math. 1240, Springer, 1987, 275–280.
* W. Stein, *Modular forms, a computational approach*, Graduate Studies in Math. 79, AMS, 2007,
  Theorem 9.18 and its proof.
* A. Kraus, *Majorations effectives pour l'équation de Fermat généralisée*, Canad. J. Math. 49
  (1997), 1139–1161, Appendix II, Proposition 1, of which this is the level-one case.
-/

public section

open UpperHalfPlane PowerSeries
open scoped MatrixGroups

namespace ModularForm

/-- The coefficients of a power series vanish through `⌊k / 12⌋` exactly when it is divisible
by `X ^ (⌊k / 12⌋ + 1)`; for `k < 0` both conditions are empty. -/
private theorem X_pow_dvd_iff_forall_twelve_mul_le {S : Type*} [CommRing S] {k : ℤ} {P : S⟦X⟧} :
    X ^ (k / 12 + 1).toNat ∣ P ↔ ∀ n : ℕ, 12 * (n : ℤ) ≤ k → coeff n P = 0 := by
  rw [X_pow_dvd_iff]
  exact forall_congr' fun n ↦ ⟨fun h hn ↦ h (by omega), fun h hn ↦ h (by omega)⟩

/-- Multiplication by `X` times a unit shifts vanishing through `⌊k / 12⌋` down to vanishing
through `⌊(k - 12) / 12⌋`, over any commutative ring. -/
private theorem coeff_eq_zero_of_X_mul_unit_mul {S : Type*} [CommRing S] {k : ℤ} {U P : S⟦X⟧}
    (hU : IsUnit U) (h : ∀ n : ℕ, 12 * (n : ℤ) ≤ k → coeff n (X * U * P) = 0) (n : ℕ)
    (hn : 12 * (n : ℤ) ≤ k - 12) : coeff n P = 0 := by
  have hUP : X ^ ((k - 12) / 12 + 1).toNat ∣ U * P := by
    refine X_pow_dvd_iff_forall_twelve_mul_le.mpr fun i hi ↦ ?_
    rw [← coeff_succ_X_mul, ← mul_assoc]
    exact h (i + 1) (by push_cast; omega)
  exact X_pow_dvd_iff_forall_twelve_mul_le.mp (hU.dvd_mul_left.mp hUP) n hn

/-- A power series over `R` lifting the `q`-expansion of the zero form along an injective
`φ : R →+* ℂ` is zero, and so is its image along any `ψ`. -/
private theorem map_eq_zero_of_eq_zero {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* ℂ}
    (hφ : Function.Injective φ) (ψ : R →+* S) {k : ℤ} {f : ModularForm 𝒮ℒ k} {F : R⟦X⟧}
    (hF : F.map φ = qExpansion 1 f) (hf : f = 0) : F.map ψ = 0 := by
  have : F = 0 := map_injective φ hφ (by rw [hF, hf, map_zero]; exact qExpansion_zero 1)
  rw [this, map_zero]

/-- Division of a cusp form by `Δ`, over `R`: a lift `G` to `R` of the `q`-expansion of a level-one
cusp form `g` is `X` times an integral unit times a lift `H` of the `q`-expansion of `g / Δ`. -/
private theorem exists_X_mul_unit_mul_eq {R : Type*} [CommRing R] {φ : R →+* ℂ}
    (hφ : Function.Injective φ) {k : ℤ} {g : CuspForm 𝒮ℒ k} {G : R⟦X⟧}
    (hG : G.map φ = qExpansion 1 g) :
    ∃ (U : ℤ⟦X⟧) (H : R⟦X⟧), IsUnit U ∧
      H.map φ = qExpansion 1 (CuspForm.discriminantEquiv g) ∧
      X * U.map (Int.castRingHom R) * H = G := by
  obtain ⟨H, hH⟩ := TauCeti.ModularForm.qExpansion_discriminantEquiv_mem_range φ ⟨G, hG⟩
  obtain ⟨U, -, hU, hΔ⟩ := TauCeti.exists_tateCurve_Δ_eq_X_mul
  have hΔg : qExpansion 1 discriminant * qExpansion 1 (CuspForm.discriminantEquiv g) =
      qExpansion 1 g :=
    (qExpansion_eq_qExpansion_discriminant_mul (ModularFormClass.modularForm g)
      (CuspFormClass.qExpansion_coeff_zero g one_pos one_mem_strictPeriods_SL)).symm
  refine ⟨U, H, hU, hH, map_injective φ hφ ?_⟩
  simp only [map_mul, map_X, map_map_intCastRingHom, hH, hG, ← hΔg,
    ← TauCeti.map_tateCurve_Δ_eq_qExpansion_discriminant, hΔ]

/-- **The Sturm bound for the reduction of a level-one form.** Let `φ : R →+* ℂ` be injective and
let the `q`-expansion of a level-one modular form `f` of weight `k` be the image under `φ` of a
power series `F` over `R`. If a ring homomorphism `ψ : R →+* S` kills the coefficients of `qⁿ` in
`F` for every `n` with `12 n ≤ k`, then it kills every coefficient of `F`. -/
theorem map_eq_zero_of_sturm_bound_levelOne {R S : Type*} [CommRing R] [CommRing S]
    {φ : R →+* ℂ} (hφ : Function.Injective φ) (ψ : R →+* S) {k : ℤ} (f : ModularForm 𝒮ℒ k)
    {F : R⟦X⟧} (hF : F.map φ = qExpansion 1 f)
    (h : ∀ n : ℕ, 12 * (n : ℤ) ≤ k → ψ (coeff n F) = 0) : F.map ψ = 0 := by
  induction k using Int.strongRec (m := 0) generalizing F with
  | lt k hk =>
    exact map_eq_zero_of_eq_zero hφ ψ hF
      (rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero hk) f)
  | ge k hk ih =>
    lift k to ℕ using hk
    by_cases hodd : Odd k
    · exact map_eq_zero_of_eq_zero hφ ψ hF (levelOne_odd_weight_eq_zero hodd.natCast f)
    obtain rfl | h2 := eq_or_ne k 2
    · exact map_eq_zero_of_eq_zero hφ ψ hF
        (rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f)
    -- Subtract `a₀(f)` times a form `m` with integral expansion `M` and constant coefficient `1`;
    -- the result is a cusp form `g`, lifted to `R` by `G`, with `ψ G = ψ F`.
    obtain ⟨m, M, hM, hM0⟩ :=
      TauCeti.ModularForm.exists_qExpansion_eq_map_intCast (Nat.not_odd_iff_even.mp hodd) h2
    obtain ⟨g, hg⟩ := sub_smul_isCuspForm f m (by
      rw [hM, coeff_map, coeff_zero_eq_constantCoeff_apply, hM0, map_one])
    have hgf : ⇑g = ⇑f - (qExpansion 1 f).coeff 0 • ⇑m := by
      ext z
      rw [← CuspForm.toModularFormₗ_apply, hg, FunLike.coe_sub, FunLike.coe_smul]
    have ha₀ : φ (coeff 0 F) = (qExpansion 1 f).coeff 0 := by rw [← hF, coeff_map]
    set G : R⟦X⟧ := F - C (coeff 0 F) * M.map (Int.castRingHom R) with hGdef
    have hG : G.map φ = qExpansion 1 g := by
      simp only [hgf, hGdef, map_sub, map_mul, map_C, hF, map_map_intCastRingHom, ← hM, ha₀]
      simpa [smul_eq_C_mul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL] using
        (ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f
          ((qExpansion 1 f).coeff 0 • m)).symm
    have hψG : G.map ψ = F.map ψ := by
      simp only [hGdef, map_sub, map_mul, map_C, h 0 (by simp), map_zero, zero_mul, sub_zero]
    -- The cusp form `g` is `Δ` times a form of weight `k - 12`, lifted to `R` by `H`.
    obtain ⟨U, H, hU, hH, hDH⟩ := exists_X_mul_unit_mul_eq hφ hG
    have hψDH : X * U.map (Int.castRingHom S) * H.map ψ = F.map ψ := by
      simpa [hψG] using congrArg (PowerSeries.map ψ) hDH
    -- The hypothesis passes to `H` in weight `k - 12`, so `ψ H = 0`, hence `ψ F = 0`.
    have hH0 : H.map ψ = 0 := by
      refine ih (k - 12) (by omega) _ hH fun n hn ↦ ?_
      rw [← coeff_map]
      refine coeff_eq_zero_of_X_mul_unit_mul (hU.map (PowerSeries.map (Int.castRingHom S)))
        (fun i hi ↦ ?_) n hn
      rw [hψDH, coeff_map]
      exact h i hi
    rw [← hψDH, hH0, mul_zero]

/-- **The Sturm bound modulo an ideal at level one.** Let `φ : R →+* ℂ` be injective and let the
`q`-expansion of a level-one modular form `f` of weight `k` be the image under `φ` of a power
series `F` over `R`. If the coefficients of `qⁿ` in `F` lie in an ideal `J` of `R` for every `n`
with `12 n ≤ k`, then every coefficient of `F` lies in `J`. -/
theorem coeff_mem_of_sturm_bound_levelOne {R : Type*} [CommRing R] {φ : R →+* ℂ}
    (hφ : Function.Injective φ) (J : Ideal R) {k : ℤ} (f : ModularForm 𝒮ℒ k) {F : R⟦X⟧}
    (hF : F.map φ = qExpansion 1 f) (h : ∀ n : ℕ, 12 * (n : ℤ) ≤ k → coeff n F ∈ J) (n : ℕ) :
    coeff n F ∈ J := by
  have := map_eq_zero_of_sturm_bound_levelOne hφ (Ideal.Quotient.mk J) f hF fun n hn ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (h n hn)
  simpa [Ideal.Quotient.eq_zero_iff_mem] using congr(coeff n $this)

/-- **Congruences between level-one forms are detected through `⌊k / 12⌋`.** Let `φ : R →+* ℂ` be
injective and let the `q`-expansions of level-one modular forms `f` and `g` of the same weight `k`
be the images under `φ` of power series `F` and `G` over `R`. If the coefficients of `qⁿ` in `F`
and `G` are congruent modulo an ideal `J` for every `n` with `12 n ≤ k`, then they are congruent
modulo `J` for every `n`. -/
theorem coeff_sub_mem_of_sturm_bound_levelOne {R : Type*} [CommRing R] {φ : R →+* ℂ}
    (hφ : Function.Injective φ) (J : Ideal R) {k : ℤ} (f g : ModularForm 𝒮ℒ k) {F G : R⟦X⟧}
    (hF : F.map φ = qExpansion 1 f) (hG : G.map φ = qExpansion 1 g)
    (h : ∀ n : ℕ, 12 * (n : ℤ) ≤ k → coeff n F - coeff n G ∈ J) (n : ℕ) :
    coeff n F - coeff n G ∈ J := by
  have hFG : (F - G).map φ = qExpansion 1 ⇑(f - g) := by
    rw [map_sub, hF, hG, FunLike.coe_sub,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL]
  simpa using
    coeff_mem_of_sturm_bound_levelOne hφ J (f - g) hFG (fun n hn ↦ by simpa using h n hn) n

end ModularForm
