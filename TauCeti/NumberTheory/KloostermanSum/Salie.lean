/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Basic
public import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Analysis.Fourier.FiniteAbelian.GroupRing
import TauCeti.Data.Finset.Basic
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Salié's evaluation of the quadratic Kloosterman sum

Over a finite field of odd characteristic, the Kloosterman sum twisted by the quadratic
character is a quadratic Gauss sum times the sum of an additive character over the square
roots of the discriminant. We compute the additive Fourier expansion of this last sum
by completing the square. For each nonzero Fourier frequency `x`, the substitution
`y = 2b(z + x⁻¹)` leaves the quadratic phase `-bxz²` and the Kloosterman phase
`ax + b/x`. The square of the quadratic Gauss sum supplies the factor `#F` needed by
additive orthogonality. Fourier inversion detects equality in the integral group ring of the
additive group of the field. Evaluating that identity gives the formula in any commutative ring.

The evaluation allows any first frequency and any additive character. When `ab` is a
nonsquare the sum vanishes. A nonzero root `y` gives the two terms at `y` and `-y`.
Over the complex numbers this bounds the absolute value by `2√#F` for all frequencies.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53,
  Lemma 12.4, for the prime field case.
-/

public section

open Finset

namespace TauCeti

variable {F R : Type*} [Field F] [Fintype F] [CommRing R]

/-- Complete the square in the Fourier coefficient of the square-root condition. -/
private theorem salie_complete_square (hF : ringChar F ≠ 2) (ψ : AddChar F R)
    (a : F) (b x : Fˣ) :
    ∑ y : F, ψ (y + x * (a - y ^ 2 / (4 * b))) =
      ψ (a * x + b * ↑x⁻¹) * quadraticExpSum ψ (-(b : F) * x) := by
  have h₂ : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let e := (Equiv.addRight ((x : F)⁻¹)).trans
    (Equiv.mulLeft₀ (2 * (b : F)) (mul_ne_zero h₂ b.ne_zero))
  rw [quadraticExpSum_def, mul_sum]
  refine (Fintype.sum_equiv e.symm _ _ fun y ↦ ?_)
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [Equiv.symm_apply_apply, ← AddChar.map_add_eq_mul]
  congr 1
  rw [Units.val_inv_eq_inv_val]
  have he (t : F) : e t = 2 * (b : F) * (t + (x : F)⁻¹) := rfl
  rw [he]
  field_simp [b.ne_zero, x.ne_zero, Ring.four_ne_zero hF]
  ring

variable [DecidableEq F]

/-- At each nonzero Fourier frequency the two Gauss factors contribute the field size. -/
private theorem salie_frequency (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (a : F) (b x : Fˣ) :
    (quadraticChar F b : ℂ) * quadraticExpSum ψ 1 *
        ∑ y : F, ψ (y + x * (a - y ^ 2 / (4 * b))) =
      Fintype.card F * ((quadraticChar F x : ℂ) * ψ (a * x + b * ↑x⁻¹)) := by
  rw [salie_complete_square hF, quadraticExpSum_eq_quadraticChar_mul hψ
    (mul_ne_zero (neg_ne_zero.mpr b.ne_zero) x.ne_zero)]
  have hχ : quadraticChar F (b : F) * quadraticChar F (-(b : F) * x) *
      quadraticChar F (-1) = quadraticChar F x := by
    have hb : (b : F) * (-b * x) * -1 = b ^ 2 * (x : F) := by ring
    rw [← map_mul, ← map_mul, hb, map_mul, quadraticChar_sq_one' b.ne_zero, one_mul]
  have hs := quadraticExpSum_one_sq hF hψ
  calc
    _ = ((quadraticChar F b : ℂ) * quadraticChar F (-(b : F) * x)) *
        (quadraticExpSum ψ 1 ^ 2) * ψ (a * x + b * ↑x⁻¹) := by ring
    _ = _ := by
      have hr := congrArg (Int.cast : ℤ → ℂ) hχ
      push_cast at hr
      rw [hs]
      linear_combination (Fintype.card F : ℂ) * ψ (a * x + b * ↑x⁻¹) * hr

/-- Additive orthogonality proves the identity for complex-valued characters. -/
private theorem salie_complex (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ)
    (a : F) (b : Fˣ) :
    kloostermanSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ a b =
      (quadraticChar F b : ℂ) * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ *
        ∑ y ∈ univ.filter (fun y : F ↦ y ^ 2 = 4 * a * b), ψ y := by
  rcases eq_or_ne ψ 1 with rfl | hψ
  · have hχ := quadraticChar_ringHomComp_ne_one (R := ℂ) hF (by norm_num)
    rw [kloostermanSum_addChar_one_eq_zero hχ, gaussSum_one_right hχ, mul_zero, zero_mul]
  have hden := mul_ne_zero (Ring.four_ne_zero hF) b.ne_zero
  rw [← quadraticExpSum_one_eq_gaussSum hF hψ, kloostermanSum_def]
  apply mul_left_cancel₀ (AddChar.natCast_card_ne_zero_of_ne_one hψ)
  simp only [mul_sum, MulChar.ringHomComp_apply, eq_intCast]
  simp_rw [← salie_frequency hF hψ]
  let S (x : F) := ∑ y : F, ψ (y + x * (a - y ^ 2 / (4 * b)))
  have hS : S 0 = 0 := by simpa [S] using AddChar.sum_eq_zero_of_ne_one hψ
  -- Fold the inner sum into S to insert its vanishing zero-frequency term.
  change (∑ x : Fˣ, _ * S x) = _
  rw [← mul_sum, ← zero_add (∑ x : Fˣ, S x), ← hS, ← Fintype.sum_eq_add_sum_units]
  simp only [S, AddChar.map_add_eq_mul, sum_comm (γ := F), ← mul_sum,
    AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ)]
  have hcond (y : F) : a - y ^ 2 / (4 * b) = 0 ↔ y ^ 2 = 4 * a * b := by
    rw [sub_eq_zero, eq_div_iff hden]
    constructor <;> intro h <;> linear_combination -h
  simp_rw [hcond]
  rw [sum_filter, mul_left_comm (Fintype.card F : ℂ) _]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp [mul_comm]

/-- Evaluation sends the difference of the two universal expressions to their difference at φ. -/
private theorem liftAddMonoidAlgebra_salie_sub {S : Type*} [CommRing S] (φ : AddChar F S)
    (a : F) (b : Fˣ) :
    let U := AddMonoidAlgebra ℤ F
    let χ := (quadraticChar F).ringHomComp (Int.castRingHom U)
    let Ψ := AddChar.universalChar F
    let roots := univ.filter (fun y : F ↦ y ^ 2 = 4 * a * b)
    φ.liftAddMonoidAlgebra (kloostermanSum χ Ψ a b -
      (quadraticChar F b : U) * gaussSum χ Ψ * ∑ y ∈ roots, Ψ y) =
      kloostermanSum ((quadraticChar F).ringHomComp (Int.castRingHom S)) φ a b -
      (quadraticChar F b : S) * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom S)) φ *
      ∑ y ∈ roots, φ y := by
  dsimp only
  simp only [map_sub, map_mul, map_intCast, kloostermanSum_def, gaussSum, MulChar.ringHomComp_apply,
    Int.coe_castRingHom]
  congr 1
  · exact φ.liftAddMonoidAlgebra_sum_intCast_mul_universalChar univ
      (fun x : Fˣ ↦ quadraticChar F (x : F)) _
  · congr 1
    · congr 1
      exact φ.liftAddMonoidAlgebra_sum_intCast_mul_universalChar univ (quadraticChar F) id
    · rw [map_sum]
      exact sum_congr rfl fun x _ ↦ φ.liftAddMonoidAlgebra_universalChar x

/-- **Salié's evaluation.** Over a finite field of odd characteristic, for a nonzero second
frequency, the quadratic Kloosterman sum is the quadratic Gauss sum times the quadratic character
of the second frequency and the sum of the additive character over the roots of `y² = 4ab`. -/
theorem kloostermanSum_quadraticChar_eq (hF : ringChar F ≠ 2) (ψ : AddChar F R)
    (a : F) (b : Fˣ) :
    kloostermanSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ a b =
      (quadraticChar F b : R) * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ *
        ∑ y ∈ univ.filter (fun y : F ↦ y ^ 2 = 4 * a * b), ψ y := by
  let Ψ := AddChar.universalChar F
  let χ := (quadraticChar F).ringHomComp (Int.castRingHom (AddMonoidAlgebra ℤ F))
  let roots := univ.filter (fun y : F ↦ y ^ 2 = 4 * a * b)
  have hu : kloostermanSum χ Ψ a b - (quadraticChar F b : AddMonoidAlgebra ℤ F) * gaussSum χ Ψ *
      ∑ y ∈ roots, Ψ y = 0 := by
    apply AddMonoidAlgebra.eq_iff_forall_liftAddMonoidAlgebra_eq.mpr
    intro φ
    rw [map_zero, liftAddMonoidAlgebra_salie_sub φ a b, sub_eq_zero]
    exact salie_complex hF φ a b
  have hr := congrArg ψ.liftAddMonoidAlgebra hu
  rw [map_zero, liftAddMonoidAlgebra_salie_sub ψ a b, sub_eq_zero] at hr
  exact hr

/-- The quadratic Kloosterman sum vanishes when the product of the frequencies is a nonsquare. -/
theorem kloostermanSum_quadraticChar_eq_zero_of_not_isSquare
    (ψ : AddChar F R) (a b : F) (hab : ¬IsSquare (a * b)) :
    kloostermanSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ a b = 0 := by
  have hb : b ≠ 0 := by
    rintro rfl
    exact hab (by simp)
  lift b to Fˣ using isUnit_iff_ne_zero.mpr hb
  by_cases hF : ringChar F = 2
  · exact (hab (FiniteField.isSquare_of_char_two hF _)).elim
  rw [kloostermanSum_quadraticChar_eq hF, filter_eq_empty_iff.mpr, sum_empty, mul_zero]
  intro y _ hy
  apply hab
  refine ⟨y / 2, ?_⟩
  field_simp [Ring.two_ne_zero hF]
  linear_combination -hy

/-- A nonzero square root of the discriminant gives the two terms of Salié's formula. -/
theorem kloostermanSum_quadraticChar_eq_of_sq_eq (ψ : AddChar F R)
    (a b : F) {y : F} (hy : y ^ 2 = 4 * a * b) (hy₀ : y ≠ 0) :
    kloostermanSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ a b =
      (quadraticChar F b : R) * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ *
        (ψ y + ψ (-y)) := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp [hy₀] at hy
  lift b to Fˣ using isUnit_iff_ne_zero.mpr hb
  by_cases hF : ringChar F = 2
  · have htwo : (2 : F) = 0 := by simpa [hF] using (ringChar.Nat.cast_ringChar (R := F))
    have hfour : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num1, htwo, zero_mul]
    simp [hfour, hy₀] at hy
  have hne : y ≠ -y := by
    intro h
    apply mul_ne_zero (Ring.two_ne_zero hF) hy₀
    linear_combination h
  rw [kloostermanSum_quadraticChar_eq hF, Finset.filter_sq_eq_pair hy, sum_pair hne]

/-- Over a finite field of odd characteristic, the complex-valued quadratic Kloosterman sum has
absolute value at most twice the square root of the size of the field. -/
theorem norm_kloostermanSum_quadraticChar_le (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ)
    (a b : F) :
    ‖kloostermanSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ a b‖ ≤
      2 * Real.sqrt (Fintype.card F) := by
  have hχ := quadraticChar_ringHomComp_ne_one (R := ℂ) hF (by norm_num)
  rcases eq_or_ne b 0 with rfl | hb₀
  · rw [kloostermanSum_zero_right]
    rcases eq_or_ne (ψ.mulShift a) 1 with h | h
    · rw [h, gaussSum_one_right hχ, norm_zero]
      positivity
    rw [norm_gaussSum hχ (AddChar.IsPrimitive.of_ne_one h)]
    linarith [Real.sqrt_nonneg (Fintype.card F : ℝ)]
  lift b to Fˣ using isUnit_iff_ne_zero.mpr hb₀
  rcases eq_or_ne ψ 1 with rfl | hψ
  · rw [kloostermanSum_addChar_one_eq_zero hχ, norm_zero]
    positivity
  rw [kloostermanSum_quadraticChar_eq hF, norm_mul, norm_mul,
    norm_gaussSum hχ (AddChar.IsPrimitive.of_ne_one hψ)]
  have hb : ‖(quadraticChar F (b : F) : ℂ)‖ = 1 := by
    rcases quadraticChar_dichotomy b.ne_zero with h | h <;> simp [h]
  rw [hb, one_mul, mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  let s := univ.filter fun y : F ↦ y ^ 2 = 4 * a * b
  have hcard : s.card ≤ 2 := by
    rcases s.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · simp [h]
    have hroots : s = {y, -y} := by
      simpa only [s] using Finset.filter_sq_eq_pair (mem_filter.mp hy).2
    rw [hroots]
    exact card_le_two
  calc
    ‖∑ y ∈ s, ψ y‖ ≤ ∑ y ∈ s, ‖ψ y‖ := norm_sum_le _ _
    _ = s.card := by simp [AddChar.norm_apply]
    _ ≤ 2 := by exact_mod_cast hcard

end TauCeti
