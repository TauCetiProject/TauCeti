/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.NumberTheory.Nahm.Datum
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.ZMod.MulCastHom.Sum

/-!
# The Gauss factor of a Nahm sum at a rational point

Let `Q(n) = ½ nᵀ A n + B ⬝ᵥ n + C` be a rational quadratic exponent in `N` variables, and let `D`
be a denominator of `Q` which is also a strong period of `Q`. For an integer `a` and a natural
number `m` prime to `D`, choose `ā` with `ā m ≡ a` modulo `D`. The *Gauss factor* of `Q` at `a / m`
is the average

`G(Q, a/m) = D^(-N) ∑_{r mod D} e(ā Q(r))`, where `e(t) = exp (2πi t)`.

It is the constant that the residues modulo `D` contribute to the asymptotics of the Nahm sum of `Q`
for `q = e(τ)`, when `τ` tends vertically to the rational number `a/m`. It is attached to the
fraction `a/m` and not only to the root of unity `e(a/m)`: for a rational exponent `Q` it depends on
`a` modulo `D`, and not only on `a` modulo `m`. Both conditions on `D` are needed: as `D` is a
strong period, `Q(r)` modulo `ℤ` only depends on `r` modulo `D`, and as `D` is a denominator,
`e(ā Q(r))` only depends on `ā` modulo `D`.

The definition `TauCeti.nahmGaussFactor` writes `e(ā Q(r))` as the value of the standard additive
character of `ZMod D` at `a m⁻¹ (D Q(r))`, so that no representative `ā` is chosen. The main result
is that the factor does not depend on `D`. The factor can be zero; for instance it vanishes for
`Q(n) = n² / 2` and `a / m = 1 / 3`.

## Main definitions

* `TauCeti.nahmGaussFactor A B C D a m`: the Gauss factor `G(Q, a/m)`, computed modulo `D`.

## Main results

* `TauCeti.nahmGaussFactor_eq_sum_exp`: the formula with a representative `ā` and the complex
  exponential function.
* `TauCeti.nahmGaussFactor_eq_of_dvd`: replacing `D` by a multiple prime to `m` does not change the
  factor.
* `TauCeti.nahmGaussFactor_eq`: any two admissible choices of `D` give the same factor.
* `TauCeti.IsQuadraticDenominator.nahmGaussFactor_eq_one`: the factor of an integer-valued
  quadratic exponent is `1`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, arXiv:1812.07690,
  §3, equation (16).
-/

public section

open ZMod

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℚ} {B : ι → ℚ} {C : ℚ}

/-- The *Gauss factor* `G(Q, a/m) = D^(-N) ∑_{r mod D} e(ā Q(r))` of the rational quadratic
exponent `Q = quadraticExponent A B C` in `N` variables, where `ā = a m⁻¹` modulo `D`. The phase
`e(ā Q(r))` is the value of the standard additive character of `ZMod D` at `a m⁻¹ (D Q(r))`. The
definition is meaningful when `D` is a denominator and a strong period of `Q` and `m` is prime to
`D`; then it does not depend on `D` (`TauCeti.nahmGaussFactor_eq`). -/
noncomputable def nahmGaussFactor (A : Matrix ι ι ℚ) (B : ι → ℚ) (C : ℚ) (D : ℕ) [NeZero D]
    (a : ℤ) (m : ℕ) : ℂ :=
  ((D : ℂ) ^ Fintype.card ι)⁻¹ * ∑ r : ι → ZMod D, stdAddChar
    ((a : ZMod D) * (m : ZMod D)⁻¹ *
      ((D * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num : ZMod D))

/-- The defining formula of the Gauss factor. -/
theorem nahmGaussFactor_def (A : Matrix ι ι ℚ) (B : ι → ℚ) (C : ℚ) (D : ℕ) [NeZero D] (a : ℤ)
    (m : ℕ) :
    nahmGaussFactor A B C D a m =
      ((D : ℂ) ^ Fintype.card ι)⁻¹ * ∑ r : ι → ZMod D, stdAddChar
        ((a : ZMod D) * (m : ZMod D)⁻¹ *
          ((D * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num : ZMod D)) :=
  (rfl)

omit [DecidableEq ι] in
/-- If `D` is a strong period of `Q` and `D Q(n)` is the integer `k`, then `D Q(r) ≡ k` modulo `D`
for the tuple `r` of least residues of `n`. -/
private theorem intCast_num_mul_quadraticExponent_val {D : ℕ} [NeZero D]
    (hper : IsQuadraticStrongPeriod A B C D) {n : ι → ℤ} {k : ℤ}
    (hk : (k : ℚ) = D * quadraticExponent A B C (Int.cast ∘ n)) :
    ((D * quadraticExponent A B C fun i ↦ (((n i : ZMod D)).val : ℚ)).num : ZMod D) = k := by
  obtain ⟨l, hl⟩ := hper.exists_intCast_eq n fun i ↦ -(n i / D)
  have hn : (Int.cast ∘ (n + D • fun i ↦ -(n i / D)) : ι → ℚ) =
      fun i ↦ (((n i : ZMod D)).val : ℚ) := by
    ext i
    have h : (((n i : ZMod D)).val : ℤ) = n i + D * -(n i / D) := by
      rw [ZMod.val_intCast, Int.emod_def]
      ring
    simpa using (congrArg (Int.cast : ℤ → ℚ) h).symm
  rw [hn] at hl
  have hQ : (D * quadraticExponent A B C fun i ↦ (((n i : ZMod D)).val : ℚ)) =
      ((k + D * l : ℤ) : ℚ) := by
    push_cast
    rw [hk, hl]
    ring
  rw [hQ, Rat.num_intCast]
  simp

omit [DecidableEq ι] in
/-- If `D` is a denominator of `Q`, then the rational number `D Q(n)` is equal to its numerator. -/
private theorem IsQuadraticDenominator.coe_num_mul_quadraticExponent {D : ℕ}
    (hden : IsQuadraticDenominator A B C D) (n : ι → ℕ) :
    ((D * quadraticExponent A B C fun i ↦ (n i : ℚ)).num : ℚ) =
      D * quadraticExponent A B C fun i ↦ (n i : ℚ) := by
  obtain ⟨k, hk⟩ := hden.exists_intCast_eq fun i ↦ (n i : ℤ)
  have hn : (Int.cast ∘ fun i ↦ (n i : ℤ) : ι → ℚ) = fun i ↦ (n i : ℚ) := by
    ext i
    simp
  rw [hn] at hk
  rw [← hk, Rat.num_intCast]

omit [DecidableEq ι] in
/-- If `D` is a denominator of `Q` and `D' = t D`, then the integer `D' Q(n)` is `t` times the
integer `D Q(n)`. -/
private theorem IsQuadraticDenominator.num_mul_quadraticExponent_of_eq_mul {D D' t : ℕ}
    (hden : IsQuadraticDenominator A B C D) (ht : D' = t * D) (n : ι → ℕ) :
    (D' * quadraticExponent A B C fun i ↦ (n i : ℚ)).num =
      t * (D * quadraticExponent A B C fun i ↦ (n i : ℚ)).num := by
  have h : (D' * quadraticExponent A B C fun i ↦ (n i : ℚ)) =
      ((t * (D * quadraticExponent A B C fun i ↦ (n i : ℚ)).num : ℤ) : ℚ) := by
    rw [Int.cast_mul, hden.coe_num_mul_quadraticExponent, Int.cast_natCast, ht, Nat.cast_mul,
      mul_assoc]
  rw [h, Rat.num_intCast]

/-- If `z m ≡ a` modulo `D` and `m` is prime to `D`, then `z` represents `a m⁻¹` modulo `D`. -/
private theorem intCast_mul_inv_eq_of_mul_eq {D m : ℕ} {a z : ℤ} (hm : m.Coprime D)
    (hz : (z : ZMod D) * m = a) : (a : ZMod D) * (m : ZMod D)⁻¹ = z := by
  rw [← hz, mul_assoc, coe_mul_inv_eq_one m hm, mul_one]

/-- **The Gauss factor as a sum of exponentials.** Let `D` be a denominator of `Q`, let `m` be prime
to `D`, and let `z` be an integer with `z m ≡ a` modulo `D`. Then `G(Q, a/m)` is the average of
`e(z Q(r))` over the residues `r` modulo `D`. -/
theorem nahmGaussFactor_eq_sum_exp {D : ℕ} [NeZero D] (hden : IsQuadraticDenominator A B C D)
    {a z : ℤ} {m : ℕ} (hm : m.Coprime D) (hz : (z : ZMod D) * m = a) :
    nahmGaussFactor A B C D a m =
      ((D : ℂ) ^ Fintype.card ι)⁻¹ * ∑ r : ι → ZMod D, Complex.exp
        (2 * Real.pi * Complex.I *
          (z * (quadraticExponent A B C fun i ↦ ((r i).val : ℚ) : ℚ))) := by
  rw [nahmGaussFactor_def, intCast_mul_inv_eq_of_mul_eq hm hz]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hk : (((D * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num : ℤ) : ℂ) =
      D * ((quadraticExponent A B C fun i ↦ ((r i).val : ℚ) : ℚ) : ℂ) := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ)
      (hden.coe_num_mul_quadraticExponent fun i ↦ (r i).val)
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne D)
  rw [← Int.cast_mul, stdAddChar_coe, Int.cast_mul, hk]
  congr 1
  field_simp

/-- **Refining the modulus.** Let `D` be a denominator and a strong period of `Q`. If `D` divides
`D'` and `m` is prime to `D'`, then the Gauss factors of `Q` at `a / m` computed modulo `D'` and
modulo `D` agree. -/
theorem nahmGaussFactor_eq_of_dvd {D D' : ℕ} [NeZero D] [NeZero D']
    (hden : IsQuadraticDenominator A B C D) (hper : IsQuadraticStrongPeriod A B C D)
    (hD : D ∣ D') (a : ℤ) {m : ℕ} (hm : m.Coprime D') :
    nahmGaussFactor A B C D' a m = nahmGaussFactor A B C D a m := by
  have ⟨t, ht⟩ := hD
  have ht' : D' = t * D := by rw [ht, mul_comm]
  -- An integer `z` which represents `a m⁻¹` modulo `D'` also represents it modulo `D`.
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (z : ZMod D') * m = a :=
    ⟨((a : ZMod D') * (m : ZMod D')⁻¹).cast, by
      rw [intCast_zmod_cast, mul_assoc, mul_comm _ (m : ZMod D'), coe_mul_inv_eq_one m hm, mul_one]⟩
  have hzD : (z : ZMod D) * m = a := by
    simpa only [map_mul, map_intCast, map_natCast] using congrArg (castHom hD (ZMod D)) hz
  have hterm (r : ι → ZMod D') :
      stdAddChar ((a : ZMod D') * (m : ZMod D')⁻¹ *
        ((D' * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num : ZMod D')) =
      stdAddChar ((a : ZMod D) * (m : ZMod D)⁻¹ * ((D * quadraticExponent A B C fun i ↦
        ((castHom hD (ZMod D) (r i)).val : ℚ)).num : ZMod D)) := by
    have hr (i : ι) : castHom hD (ZMod D) (r i) = (((r i).val : ℤ) : ZMod D) := by
      rw [Int.cast_natCast, castHom_apply, natCast_val]
    set k : ℤ := (D * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num with hk
    have hkQ : (k : ℚ) = D * quadraticExponent A B C (Int.cast ∘ fun i ↦ ((r i).val : ℤ)) := by
      simpa only [hk, Function.comp_def, Int.cast_natCast] using
        hden.coe_num_mul_quadraticExponent fun i ↦ (r i).val
    have hk' : (D' * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num = t * k :=
      hden.num_mul_quadraticExponent_of_eq_mul ht' fun i ↦ (r i).val
    calc _ = stdAddChar ((t * (z * k) : ℤ) : ZMod D') := by
          rw [intCast_mul_inv_eq_of_mul_eq hm hz, hk']
          congr 1
          push_cast
          ring
      _ = stdAddChar ((z * k : ℤ) : ZMod D) := stdAddChar_intCast_natCast_mul ht _
      _ = _ := by
          simp only [hr]
          rw [intCast_num_mul_quadraticExponent_val hper hkQ, Int.cast_mul,
            intCast_mul_inv_eq_of_mul_eq (hm.coprime_dvd_right hD) hzD]
  have hsum := sum_comp_castHom (ι := ι) D ht'.symm fun y ↦ stdAddChar
    ((a : ZMod D) * (m : ZMod D)⁻¹ *
      ((D * quadraticExponent A B C fun i ↦ ((y i).val : ℚ)).num : ZMod D))
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne D)
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (ht ▸ NeZero.ne D'))
  rw [nahmGaussFactor_def, nahmGaussFactor_def, Finset.sum_congr rfl fun r _ ↦ hterm r, hsum]
  rw [ht, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The Gauss factor does not depend on the modulus.** If `D₁` and `D₂` are both denominators and
strong periods of `Q`, and `m` is prime to both, then they give the same Gauss factor at `a / m`. -/
theorem nahmGaussFactor_eq {D₁ D₂ : ℕ} [NeZero D₁] [NeZero D₂]
    (hden₁ : IsQuadraticDenominator A B C D₁) (hper₁ : IsQuadraticStrongPeriod A B C D₁)
    (hden₂ : IsQuadraticDenominator A B C D₂) (hper₂ : IsQuadraticStrongPeriod A B C D₂)
    (a : ℤ) {m : ℕ} (hm₁ : m.Coprime D₁) (hm₂ : m.Coprime D₂) :
    nahmGaussFactor A B C D₁ a m = nahmGaussFactor A B C D₂ a m :=
  (nahmGaussFactor_eq_of_dvd hden₁ hper₁ (Nat.dvd_mul_right D₁ D₂) a (hm₁.mul_right hm₂)).symm.trans
    (nahmGaussFactor_eq_of_dvd hden₂ hper₂ (Nat.dvd_mul_left D₂ D₁) a (hm₁.mul_right hm₂))

/-- The Gauss factor of an integer-valued quadratic exponent is `1`, for every modulus `D`. -/
theorem IsQuadraticDenominator.nahmGaussFactor_eq_one (h : IsQuadraticDenominator A B C 1) (D : ℕ)
    [NeZero D] (a : ℤ) (m : ℕ) : nahmGaussFactor A B C D a m = 1 := by
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne D)
  have hterm (r : ι → ZMod D) :
      ((D * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num : ZMod D) = 0 := by
    rw [h.num_mul_quadraticExponent_of_eq_mul (mul_one D).symm fun i ↦ (r i).val]
    simp
  rw [nahmGaussFactor_def, Finset.sum_congr rfl fun r _ ↦ by rw [hterm r]]
  simp [hD]

end TauCeti
