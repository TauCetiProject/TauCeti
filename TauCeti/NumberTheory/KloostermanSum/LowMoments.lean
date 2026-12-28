/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Series
public import TauCeti.NumberTheory.LegendreSymbol.Three
import TauCeti.NumberTheory.HyperKloosterman.OrthogonalSum
import TauCeti.NumberTheory.KloostermanSum.Moment
import TauCeti.Algebra.BigOperators.GroupWithZero.Units

/-!
# Third and fourth symmetric-power Kloosterman moments

For the generating series of Fresán, Sabbah and Yu, *Hodge theory of Kloosterman connections*,
§1.1, the symmetric cube and fourth power admit elementary evaluations.
We compute the moments over every finite field and obtain
`Z₃ = (1 - X)(1 - (p | 3)p²X)` and `Z₄ = (1 - X)(1 - p²X)` (omit the second factor
of `Z₄` at two).

Fix a nontrivial additive character of a field of order `q`. Write `K(c,b)`
for the untwisted sum and `u(z) = 1/(z(1-z))`, with inverse zero at zero.
By `TauCeti.sq_hyperKloosterman_two_sub_card_eq_one_add_sum`, the sum
`S(b) = ∑ z, K(u(z),b)` is `K(1,b)² - q - 1` off zero. Keeping the two exceptional
parameters in this sum lets us apply `TauCeti.sum_kloostermanSum_mul_kloostermanSum`
over the whole field.
Pairing `S` with `K(1,·)` counts roots of the sixth cyclotomic polynomial, while pairing
it with itself counts collisions of `z ↦ z(1-z)`.
-/

public section

open Finset

namespace TauCeti

section Field

variable {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]
  {ψ : AddChar F R}

private noncomputable def squareSum (ψ : AddChar F R) (b : F) : R :=
  ∑ z : F, kloostermanSum 1 ψ (z * (1 - z))⁻¹ b

private theorem squareSum_unit (hψ : ψ ≠ 1) (b : Fˣ) :
    squareSum ψ b = kloostermanSum 1 ψ 1 b ^ 2 - Nat.card F - 1 := by
  classical
  have h (c : F) : kloostermanSum 1 ψ c b = kloostermanSum 1 ψ 1 (c * b) := by
    rw [← kloostermanSum_inv_comm, inv_one, kloostermanSum_unit_left, inv_one,
      MulChar.one_apply_coe, one_mul, mul_comm]
  have hb := kloostermanSum_one_eq_hyperKloosterman ψ 1 b
  rw [Units.val_one, one_mul] at hb
  rw [hb, sq_hyperKloosterman_two_sub_card_eq_one_add_sum hψ, add_sub_cancel_left,
    sum_comm, squareSum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [h, kloostermanSum_def]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [MulChar.one_apply_coe, one_mul, Units.val_inv_eq_inv_val, mul_inv]
  ring_nf

omit [Fintype F] in
private theorem frequency_zero [Finite F] [DecidableEq F] (hψ : ψ ≠ 1) (c : F) :
    kloostermanSum 1 ψ c 0 = (if c = 0 then (Nat.card F : R) else 0) - 1 := by
  split_ifs with hc
  · rw [hc, kloostermanSum_one_zero_zero, Nat.card_units, Nat.cast_sub Nat.card_pos,
      Nat.cast_one]
  · simp [kloostermanSum_one_zero_right hψ hc]

private theorem squareSum_zero (hψ : ψ ≠ 1) : squareSum ψ 0 = Nat.card F := by
  classical
  have he (z : F) : (if (z * (1 - z))⁻¹ = 0 then (Nat.card F : R) else 0) =
      (if z = 0 then (Nat.card F : R) else 0) + (if z = 1 then (Nat.card F : R) else 0) := by
    by_cases hz : z = 0
    · simp [hz]
    simp only [inv_eq_zero, mul_eq_zero, hz, false_or, sub_eq_zero, @eq_comm _ 1 z,
      ite_false, zero_add]
  simp only [squareSum, frequency_zero hψ, he, sum_sub_distrib, sum_add_distrib]
  simp [Nat.card_eq_fintype_card]

private theorem squareSum_pair [DecidableEq F] (hψ : ψ ≠ 1) (c : F) :
    ∑ b : F, squareSum ψ b * kloostermanSum 1 ψ c b =
      (Nat.card F : R) ^ 2 * ((∑ z : F, if (z * (1 - z))⁻¹ = c then (1 : R) else 0) - 1) := by
  simp only [squareSum, sum_mul]
  rw [sum_comm]
  simp only [sum_kloostermanSum_mul_kloostermanSum (AddChar.IsPrimitive.of_ne_one hψ),
    mul_one, MulChar.one_apply isUnit_neg_one, frequency_zero hψ, sub_eq_zero]
  simp only [mul_sub, sum_sub_distrib, mul_sum, sum_const, card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card, mul_one, mul_ite, mul_zero, sq]

private theorem squareSum_pair_one (hψ : ψ ≠ 1) :
    ∑ b : F, squareSum ψ b * kloostermanSum 1 ψ 1 b =
      (Nat.card F : R) ^ 2 * legendreSym 3 (Nat.card F) := by
  classical
  have he (z : F) : (z * (1 - z))⁻¹ = 1 ↔ z ^ 2 - z + 1 = 0 := by
    rw [inv_eq_one]
    constructor <;> intro h <;> linear_combination -h
  have hn := congrArg (Int.castRingHom R) (FiniteField.natCard_sq_sub_self_add_one_eq_zero F)
  simp only [Int.coe_castRingHom, Int.cast_natCast, Int.cast_add, Int.cast_one,
    Nat.card_eq_fintype_card, Fintype.card_subtype] at hn
  rw [squareSum_pair hψ]
  simp only [he, sum_boole, Nat.card_eq_fintype_card, hn, add_sub_cancel_left]

private theorem squareSum_pair_self (hψ : ψ ≠ 1) :
    ∑ b : F, squareSum ψ b ^ 2 =
      (Nat.card F : R) ^ 2 * (Nat.card F - if ringChar F = 2 then 0 else 1) := by
  classical
  -- The fibre above u(w) consists of w and 1-w, which agree exactly when 2w = 1.
  have hf (w : F) : (∑ z : F, if (z * (1 - z))⁻¹ = (w * (1 - w))⁻¹ then (1 : R) else 0) =
      2 - if 2 * w = 1 then 1 else 0 := by
    have he (z : F) : (z * (1 - z))⁻¹ = (w * (1 - w))⁻¹ ↔ z = w ∨ z = 1 - w := by
      rw [inv_inj, ← sub_eq_zero, show z * (1 - z) - w * (1 - w) =
        (z - w) * (1 - w - z) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero, @eq_comm _ _ z]
    by_cases hw : 2 * w = 1
    · have hfix : 1 - w = w := by linear_combination -hw
      simp only [he]
      simp only [hfix, or_self, hw, ite_true, sum_ite_eq', mem_univ]
      ring
    have hi (z : F) : (if z = w ∨ z = 1 - w then (1 : R) else 0) =
        (if z = w then 1 else 0) + (if z = 1 - w then 1 else 0) := by
      have hne : w ≠ 1 - w := fun h ↦ hw (by linear_combination h)
      by_cases hz : z = w <;> simp [hz, hne]
    simp only [he, hi, sum_add_distrib]
    simp [hw, one_add_one_eq_two]
  have hfix : (∑ w : F, if 2 * w = 1 then (1 : R) else 0) =
      if ringChar F = 2 then 0 else 1 := by
    split_ifs with h
    · have h₂ : (2 : F) = 0 := by simpa [h] using CharP.cast_eq_zero F (ringChar F)
      simp [h₂]
    · simp [mul_comm (2 : F), ← eq_div_iff (Ring.two_ne_zero h)]
  calc
    _ = ∑ w : F, ∑ b : F, squareSum ψ b * kloostermanSum 1 ψ (w * (1 - w))⁻¹ b := by
      rw [sum_comm]
      exact sum_congr rfl fun b _ ↦ by rw [← mul_sum, sq, squareSum]
    _ = _ := by
      simp only [squareSum_pair hψ, hf, ← mul_sum, sum_sub_distrib, hfix, sum_const,
        card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      ring

end Field

variable {F R : Type*} [Field F] [Finite F] [CommRing R] [IsDomain R]
  {ψ : AddChar F R}

/-- The third symmetric-power moment over a field of order `q` is `-1 - (q | 3)q²`. -/
theorem symPowerKloostermanMoment_three (hψ : ψ ≠ 1) :
    symPowerKloostermanMoment ψ 3 =
      -1 - (Nat.card F : R) ^ 2 * legendreSym 3 (Nat.card F) := by
  classical
  let := Fintype.ofFinite F
  have h := squareSum_pair_one hψ
  rw [Fintype.sum_eq_add_sum_units, squareSum_zero hψ,
    kloostermanSum_one_zero_right hψ one_ne_zero] at h
  have he (b : Fˣ) : lucasU (-kloostermanSum 1 ψ 1 b) (Nat.card F) (3 + 1) =
      (Nat.card F - 1 : R) * kloostermanSum 1 ψ 1 b -
        squareSum ψ b * kloostermanSum 1 ψ 1 b := by
    rw [lucasU_add_two _ _ 2, lucasU_three, lucasU_two, squareSum_unit hψ]
    ring
  rw [symPowerKloostermanMoment_def]
  simp only [he, sum_sub_distrib, ← mul_sum, sum_kloostermanSum_one_units hψ one_ne_zero]
  linear_combination -h

/-- The fourth symmetric-power moment is `-1` in characteristic two and `-1 - q²` otherwise. -/
theorem symPowerKloostermanMoment_four (hψ : ψ ≠ 1) :
    symPowerKloostermanMoment ψ 4 =
      -1 - (Nat.card F : R) ^ 2 * (if ringChar F = 2 then 0 else 1) := by
  classical
  let := Fintype.ofFinite F
  have h := squareSum_pair_self hψ
  rw [Fintype.sum_eq_add_sum_units, squareSum_zero hψ] at h
  have he (b : Fˣ) : lucasU (-kloostermanSum 1 ψ 1 b) (Nat.card F) (4 + 1) =
      squareSum ψ b ^ 2 + (2 - (Nat.card F : R)) * kloostermanSum 1 ψ 1 b ^ 2 -
        (2 * Nat.card F + 1) := by
    rw [lucasU_two_mul_add_one _ _ 2, lucasU_three, lucasU_two, squareSum_unit hψ]
    ring
  have hs := sum_sq_kloostermanSum_one_units hψ 1
  rw [Units.val_one] at hs
  rw [symPowerKloostermanMoment_def]
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_units, Nat.cast_sub Nat.card_pos,
    Nat.cast_one]
  linear_combination h

open PowerSeries

variable (p : ℕ) [Fact p.Prime]

/-- Over `𝔽_{p^m}` the nonconstant contribution to the third moment is the negative of
the `m`-th power of `(p | 3)p²`. -/
theorem symPowerKloostermanMomentAt_three {m : ℕ} (hm : m ≠ 0) :
    symPowerKloostermanMomentAt p 3 m =
      -1 - ((legendreSym 3 p : ℂ) * p ^ 2) ^ m := by
  rw [symPowerKloostermanMomentAt_def, symPowerKloostermanMoment_three
    (FiniteField.stdAddChar_ne_one _), GaloisField.card p m hm]
  have h := map_pow (legendreSym.hom 3) (p : ℤ) m
  rw [legendreSym.hom_apply, legendreSym.hom_apply] at h
  simp only [Nat.cast_pow, h, Int.cast_pow, mul_pow]
  rw [pow_right_comm, mul_comm]

/-- Over `𝔽_{p^m}` the fourth moment has a second term `-p^(2m)` exactly at odd primes. -/
theorem symPowerKloostermanMomentAt_four {m : ℕ} (hm : m ≠ 0) :
    symPowerKloostermanMomentAt p 4 m =
      -1 - (if p = 2 then 0 else (p : ℂ) ^ 2) ^ m := by
  rw [symPowerKloostermanMomentAt_def, symPowerKloostermanMoment_four
    (FiniteField.stdAddChar_ne_one _), GaloisField.card p m hm,
    ringChar.eq (GaloisField p m) p, Nat.cast_pow, pow_right_comm]
  split <;> simp [hm]

private theorem series_of_two_terms {k : ℕ} {a : ℂ}
    (h : ∀ m : ℕ, m ≠ 0 → symPowerKloostermanMomentAt p k m = -1 - a ^ m) :
    symPowerKloostermanMomentSeries p k = (1 - X) * (1 - C a * X) := by
  have h₁ : logOf (1 - X : ℂ⟦X⟧) = mk fun n ↦ (n : ℚ)⁻¹ • (-1 : ℂ) := by
    simpa using logOf_one_sub_C_mul_X (1 : ℂ)
  rw [← logOf_inj (constantCoeff_symPowerKloostermanMomentSeries p k) (by simp),
    logOf_mul (by simp) (by simp), h₁, logOf_one_sub_C_mul_X,
    logOf_symPowerKloostermanMomentSeries]
  ext (_ | n) <;> simp [h, sub_eq_add_neg, smul_add]

/-- The third moment series has reciprocal roots `1` and `(p | 3)p²`, with the latter
factor absent at three. -/
@[simp]
theorem symPowerKloostermanMomentSeries_three :
    symPowerKloostermanMomentSeries p 3 =
      (1 - X) * (1 - C ((legendreSym 3 p : ℂ) * p ^ 2) * X) :=
  series_of_two_terms p fun _ ↦ symPowerKloostermanMomentAt_three p

/-- The fourth moment series has the single factor `1 - X` at two and an additional
factor `1 - p²X` at every odd prime. -/
@[simp]
theorem symPowerKloostermanMomentSeries_four :
    symPowerKloostermanMomentSeries p 4 =
      (1 - X) * (1 - C (if p = 2 then 0 else (p : ℂ) ^ 2) * X) :=
  series_of_two_terms p fun _ ↦ symPowerKloostermanMomentAt_four p

end TauCeti
