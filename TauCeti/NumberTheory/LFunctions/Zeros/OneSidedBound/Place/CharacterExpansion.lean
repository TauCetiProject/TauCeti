/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.PrimeSum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.DirichletCharacter
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Lipschitz

/-!
# Capped prime sums at cyclotomic places as Riesz sums of characters

Write `λ₁(n) = Λ(n) (1 - (n / d))` and `q₁ = q₁ s`. The capped prime sum at a place `σ` charges
each `n` against the cap `κ` at the place `[-n] σ`. For `n` prime to `q₁` this place is `-u σ`,
with `u` the class of `n` in `(ℤ/q₁)ˣ`; the terms with `n` not prime to `q₁` vanish, because such
an `n` with `Λ(n) ≠ 0` is a power of a prime `p ∣ q₁`, and `(p / d) = 1`. Since
`(y/n - κ)₊ = κ (y/(κ n) - 1)₊` for `κ > 0`, the prime sum is the sum over the classes `u` of
`κ(-u σ)` times the Riesz sum of `λ₁` over the class `u` at the length `y / κ(-u σ)`, as soon as
the cutoff `N` is at least every such length. Orthogonality of the Dirichlet characters modulo
`q₁` then writes `φ(q₁)` times the prime sum through the Riesz sums of `Λ ψ` and of `Λ ψ χ_K`,
with `χ_K = (· / d)`.

## Main results

* `TauCeti.OneSidedBound.Parameters.primeWeight_one_eq_zero_of_not_isUnit`: `λ₁(n) = 0` when `n`
  is not a unit modulo `q₁`.
* `TauCeti.OneSidedBound.Parameters.ofReal_placePrimeSum_eq_sum_mul_rieszSum`: for positive caps
  `κ` and `y ≤ N κ(τ)` at every place `τ`, the prime sum is
  `∑_u κ(-u σ) rieszSum(1_{n ≡ u} λ₁, y / κ(-u σ))`.
* `TauCeti.OneSidedBound.Parameters.totient_mul_placePrimeSum_eq_sum_sum`: under the same
  hypotheses, `φ(q₁)` times the prime sum is
  `∑_u ∑_ψ κ(-u σ) ψ(u⁻¹) (rieszSum(Λ ψ, y / κ(-u σ)) - rieszSum(Λ ψ χ_K, y / κ(-u σ)))`.
* `TauCeti.OneSidedBound.Parameters.ofReal_primeSum_eq_sum_mul_rieszSum`,
  `TauCeti.OneSidedBound.Parameters.totient_mul_primeSum_eq_sum_sum`: the two identities for the
  prime sum of admissible data at every order `y ≤ x b`.

## References

* The prime sums are those of the formal proof in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (`New.Data.primeSum`).
-/

public section

open ArithmeticFunction Finset
open scoped NNReal

namespace TauCeti.OneSidedBound.Parameters

/-- The weight `λ₁(n) = Λ(n) (1 - (n / d))` vanishes at every `n` that is not a unit modulo
`q₁ s`: such an `n` with `Λ(n) ≠ 0` is a power of a prime dividing `q₁ s`, and every prime
dividing `q₁ s` has Legendre symbol `1` at `d`. -/
theorem primeWeight_one_eq_zero_of_not_isUnit (P : Parameters) {s n : ℕ}
    (hn : ¬ IsUnit (n : ZMod (P.q₁ s))) : primeWeight P.d 1 n = 0 := by
  rw [primeWeight_one]
  by_cases hΛ : Λ n = 0
  · rw [hΛ, zero_mul]
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hΛ)
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_left_iff hk] at hn
  have hχ := map_pow (legendreSym.hom P.d) (p : ℤ) k
  simp only [legendreSym.hom_apply,
    P.legendreSym_eq_one_of_dvd_q₁ ((Nat.Prime.dvd_iff_not_coprime hp).mpr hn), one_pow] at hχ
  rw [Nat.cast_pow, hχ, Int.cast_one, sub_self, mul_zero]

/-- For positive caps `κ` and a cutoff `N` with `y ≤ N κ(τ)` at every place `τ`, the capped prime
sum at `σ` is the sum over the classes `u` modulo `q₁ s` of `κ(-u σ)` times the first Riesz sum,
at the length `y / κ(-u σ)`, of the weight `λ₁(n) = Λ(n) (1 - (n / d))` restricted to the
class `u`. -/
theorem ofReal_placePrimeSum_eq_sum_mul_rieszSum (P : Parameters) {s N : ℕ}
    {κ : (ZMod (P.q₁ s))ˣ → ℝ} {y : ℝ} (hκ : ∀ τ, 0 < κ τ) (hy : ∀ τ, y ≤ N * κ τ)
    (σ : (ZMod (P.q₁ s))ˣ) :
    (P.placePrimeSum s N κ y σ : ℂ) = ∑ u : (ZMod (P.q₁ s))ˣ, (κ (-u * σ) : ℂ) *
      rieszSum (fun n ↦ if (n : ZMod (P.q₁ s)) = u then (primeWeight P.d 1 n : ℂ) else 0)
        (y / κ (-u * σ)) := by
  have hN (τ) : ⌊y / κ τ⌋₊ ≤ N := Nat.floor_le_of_le ((div_le_iff₀ (hκ τ)).mpr (hy τ))
  simp_rw [mul_rieszSum_div_eq_sum_max_of_floor_le _ (hκ _) (hN _), ite_mul, zero_mul]
  rw [sum_comm, placePrimeSum_def, Complex.ofReal_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases hn : IsUnit (n : ZMod (P.q₁ s))
  · have hclass (u : (ZMod (P.q₁ s))ˣ) : (n : ZMod (P.q₁ s)) = u ↔ u = hn.unit :=
      ⟨fun h ↦ Units.ext (h.symm.trans hn.unit_spec.symm), fun h ↦ h ▸ hn.unit_spec.symm⟩
    -- the place of `-n` is `-u` for the class `u` of `n`
    have hval : ((-(n : ℤ) : ℤ) : ZMod (P.q₁ s)) = ↑(-hn.unit) := by
      simp only [Int.cast_neg, Int.cast_natCast, Units.val_neg, IsUnit.unit_spec]
    have hplace : P.placeOfInt s (-(n : ℤ)) = -hn.unit := by
      rw [placeOfInt_def, hval, Units.unitOrOne_val]
    simp only [hclass, sum_ite_eq', mem_univ, ite_true, hplace, Complex.ofReal_mul]
  · simp [P.primeWeight_one_eq_zero_of_not_isUnit hn]

/-- For positive caps `κ` and a cutoff `N` with `y ≤ N κ(τ)` at every place `τ`, `φ(q₁ s)` times
the capped prime sum at `σ` is the combination, with coefficients `κ(-u σ) ψ(u⁻¹)`, of the
differences between the first Riesz sums of `Λ ψ` and of `Λ ψ χ_K` at the lengths `y / κ(-u σ)`.
Here `u` runs over the units modulo `q₁ s`, `ψ` over the Dirichlet characters modulo `q₁ s`, and
`ψ χ_K` is the twist of `ψ` by `χ_K = (· / d)`, a character modulo `q₁ s * d`. -/
theorem totient_mul_placePrimeSum_eq_sum_sum (P : Parameters) {s N : ℕ}
    {κ : (ZMod (P.q₁ s))ˣ → ℝ} {y : ℝ} (hκ : ∀ τ, 0 < κ τ) (hy : ∀ τ, y ≤ N * κ τ)
    (σ : (ZMod (P.q₁ s))ˣ) :
    ((P.q₁ s).totient : ℂ) * P.placePrimeSum s N κ y σ =
      ∑ u : (ZMod (P.q₁ s))ˣ, ∑ ψ : DirichletCharacter ℂ (P.q₁ s),
        (κ (-u * σ) : ℂ) * ψ ↑u⁻¹ *
          (rieszSum (fun n ↦ ψ n * Λ n) (y / κ (-u * σ)) -
            rieszSum (fun n ↦ quadraticTwist P.d ψ n * Λ n) (y / κ (-u * σ))) := by
  have : NeZero (P.q₁ s) := ⟨(P.q₁_pos s).ne'⟩
  rw [P.ofReal_placePrimeSum_eq_sum_mul_rieszSum hκ hy σ, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  -- the coefficient `ψ λ₁` is the difference of `ψ Λ` and of its twist by `χ_K`
  have hsplit (ψ : DirichletCharacter ℂ (P.q₁ s)) :
      (fun n : ℕ ↦ ψ n * (primeWeight P.d 1 n : ℂ)) =
        (fun n : ℕ ↦ ψ n * Λ n) - fun n : ℕ ↦ quadraticTwist P.d ψ n * Λ n := by
    funext n
    simp only [primeWeight_one, quadraticTwist_apply_natCast, Pi.sub_apply, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_intCast]
    ring
  rw [mul_left_comm, totient_mul_rieszSum_ite_eq_sum_mul_rieszSum, mul_sum]
  refine sum_congr rfl fun ψ _ ↦ ?_
  rw [hsplit, rieszSum_sub, mul_assoc]

/-- An order `y ≤ x b` is at most the cutoff `x b` times every cutoff weight. -/
private theorem le_mul_cast_cutoffWeight {vacuumBound : ℝ≥0} {x : ℕ} {P : Parameters}
    (D : AdmissibleData P vacuumBound x) {y : ℝ} (hy : y ≤ (x : ℝ) * D.b)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : y ≤ ((x * D.b : ℕ) : ℝ) * D.cutoffWeight τ := by
  rw [Nat.cast_mul]
  exact hy.trans (le_mul_of_one_le_right (by positivity)
    (Nat.one_le_cast.mpr (D.one_le_cutoffWeight τ)))

/-- For admissible data and an order `y ≤ x b`, the prime sum at `σ` is the sum over the classes
`u` modulo `q₁` of the cutoff weight at `-u σ` times the first Riesz sum, at the length `y` over
that weight, of `λ₁(n) = Λ(n) (1 - (n / d))` restricted to the class `u`. -/
theorem ofReal_primeSum_eq_sum_mul_rieszSum (P : Parameters) {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) {y : ℝ} (hy : y ≤ (x : ℝ) * D.b)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (P.primeSum D y σ : ℂ) = ∑ u : (ZMod (P.q₁ (22 * D.e)))ˣ, (D.cutoffWeight (-u * σ) : ℂ) *
      rieszSum (fun n ↦ if (n : ZMod (P.q₁ (22 * D.e))) = u then (primeWeight P.d 1 n : ℂ)
        else 0) (y / D.cutoffWeight (-u * σ)) := by
  have h := P.ofReal_placePrimeSum_eq_sum_mul_rieszSum
    (fun τ ↦ Nat.cast_pos.mpr (D.one_le_cutoffWeight τ))
    (le_mul_cast_cutoffWeight D hy) σ
  simpa only [primeSum_def, Complex.ofReal_natCast] using h

/-- For admissible data and an order `y ≤ x b`, `φ(q₁)` times the prime sum at `σ` is the
combination, with coefficients `w(-u σ) ψ(u⁻¹)` for the cutoff weight `w`, of the differences
between the first Riesz sums of `Λ ψ` and of `Λ ψ χ_K` at the lengths `y / w(-u σ)`, over the
units `u` and the Dirichlet characters `ψ` modulo `q₁`. -/
theorem totient_mul_primeSum_eq_sum_sum (P : Parameters) {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) {y : ℝ} (hy : y ≤ (x : ℝ) * D.b)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    ((P.q₁ (22 * D.e)).totient : ℂ) * P.primeSum D y σ =
      ∑ u : (ZMod (P.q₁ (22 * D.e)))ˣ, ∑ ψ : DirichletCharacter ℂ (P.q₁ (22 * D.e)),
        (D.cutoffWeight (-u * σ) : ℂ) * ψ ↑u⁻¹ *
          (rieszSum (fun n ↦ ψ n * Λ n) (y / D.cutoffWeight (-u * σ)) -
            rieszSum (fun n ↦ quadraticTwist P.d ψ n * Λ n) (y / D.cutoffWeight (-u * σ))) := by
  have h := P.totient_mul_placePrimeSum_eq_sum_sum
    (fun τ ↦ Nat.cast_pos.mpr (D.one_le_cutoffWeight τ))
    (le_mul_cast_cutoffWeight D hy) σ
  simpa only [primeSum_def, Complex.ofReal_natCast] using h

end TauCeti.OneSidedBound.Parameters
