/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.NumberTheory.Nahm.Datum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.ZMod.IntCast
import TauCeti.Data.ZMod.MulCastHom.Sum
import TauCeti.Data.ZMod.Units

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
* `TauCeti.IsQuadraticStrongPeriod.exp_mul_quadraticExponent_add_smul`: a strong period of `Q` is a
  period of the phase `e(z Q(n))` for every integer `z`.
* `TauCeti.NahmDatum.exp_quadraticExponent_toReal_add_smul`: for a rational Nahm datum, the phase
  `e(Q(n) a / m)` has period `2 m d`, where `d` is a denominator of `½ nᵀ A n + B ⬝ᵥ n`.
* `TauCeti.IsQuadraticDenominator.exp_quadraticExponent_mul_div`: if `m` is prime to a denominator,
  then the phase `e(Q(n) a / m)` is the product of a term of the Gauss factor and a power of
  `e(a / m)`.
* `TauCeti.NahmDatum.exp_quadraticExponent_toReal_mul_div`: for a rational Nahm datum, if `d` is a
  denominator and a strong period of `½ nᵀ A n + B ⬝ᵥ n`, and `m` is odd and prime to `d`, then the
  phase is the product of `e(C a / m)`, of a term of the Gauss factor which depends only on `n`
  modulo `d`, and of a power of `e(a / m)` which depends only on `n` modulo `m`.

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

/-! ### Periodicity of the phase -/

omit [DecidableEq ι] in
/-- If `D` is a strong period of `Q`, then the phase `e(z Q(n))` at integer tuples `n` has period
`D` in every coordinate, for every integer `z`. -/
theorem IsQuadraticStrongPeriod.exp_mul_quadraticExponent_add_smul {D : ℕ}
    (h : IsQuadraticStrongPeriod A B C D) (z : ℤ) (n u : ι → ℤ) :
    Complex.exp (2 * Real.pi * Complex.I *
        (z * (quadraticExponent A B C (Int.cast ∘ (n + D • u)) : ℚ))) =
      Complex.exp (2 * Real.pi * Complex.I *
        (z * (quadraticExponent A B C (Int.cast ∘ n) : ℚ))) := by
  obtain ⟨k, hk⟩ := h.exists_intCast_eq n u
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨z * k, ?_⟩
  rw [← sub_add_cancel (quadraticExponent A B C (Int.cast ∘ (n + D • u))), ← hk]
  push_cast
  ring

omit [DecidableEq ι] in
/-- **The phase of a rational Nahm datum at a rational point.** If `d` is a denominator of
`½ nᵀ A n + B ⬝ᵥ n`, then the phase `e(Q(n) a / m)` of the terms of the Nahm sum at `a / m` has
period `2 m d` in every coordinate of `n`. -/
theorem NahmDatum.exp_quadraticExponent_toReal_add_smul (D : NahmDatum ℚ ι) {d : ℕ}
    (hd : IsQuadraticDenominator D.A D.B 0 d) (a : ℤ) (m : ℕ) (r l : ι → ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (quadraticExponent D.toReal.A D.toReal.B D.toReal.C
        fun i ↦ ((r + (2 * (m * d)) • l) i : ℝ) : ℝ) * (a / m : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (quadraticExponent D.toReal.A D.toReal.B D.toReal.C
        fun i ↦ (r i : ℝ) : ℝ) * (a / m : ℝ)) := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  have hQ (n : ι → ℕ) : ((quadraticExponent D.toReal.A D.toReal.B D.toReal.C
      fun i ↦ (n i : ℝ) : ℝ) : ℂ) * (a / m : ℝ) = ((1 : ℤ) : ℂ) * (quadraticExponent
        ((a / m : ℚ) • D.A) ((a / m : ℚ) • D.B) (a / m * D.C) (Int.cast ∘ fun i ↦ (n i : ℤ)) :
          ℚ) := by
    have h := D.quadraticExponent_toReal fun i ↦ (n i : ℚ)
    simp only [Function.comp_def, Rat.cast_natCast] at h
    rw [h, quadraticExponent_smul_smul_mul]
    push_cast [Function.comp_def]
    ring
  have h := ((isQuadraticStrongPeriod_congr_const _).1
    (hd.intCast_div_smul a hm).isQuadraticStrongPeriod_two_mul).exp_mul_quadraticExponent_add_smul
      (C := a / m * D.C) 1 (fun i ↦ (r i : ℤ)) fun i ↦ (l i : ℤ)
  have hrl : ((fun i ↦ (r i : ℤ)) + (2 * (m * d)) • fun i ↦ (l i : ℤ)) =
      fun i ↦ (((r + (2 * (m * d)) • l) i : ℕ) : ℤ) := by
    ext i
    simp
  rw [mul_assoc, mul_assoc (2 * _ * _), hQ, hQ, ← h, hrl]

omit [DecidableEq ι] in
/-- If `D` is a strong period of `Q` and `D ∣ D'`, then the phase `e(z Q(r))` of a residue `r`
modulo `D'` is the phase of its reduction modulo `D`. -/
private theorem exp_mul_quadraticExponent_val_castHom {D D' : ℕ} [NeZero D']
    (hper : IsQuadraticStrongPeriod A B C D) (hD : D ∣ D') (z : ℤ) (r : ι → ZMod D') :
    Complex.exp (2 * Real.pi * Complex.I *
        (z * (quadraticExponent A B C fun i ↦ ((r i).val : ℚ) : ℚ))) =
      Complex.exp (2 * Real.pi * Complex.I *
        (z * (quadraticExponent A B C fun i ↦ ((castHom hD (ZMod D) (r i)).val : ℚ) : ℚ))) := by
  have hl := hper.exp_mul_quadraticExponent_add_smul z
    (fun i ↦ ((castHom hD (ZMod D) (r i)).val : ℤ)) fun i ↦ (((r i).val / D : ℕ) : ℤ)
  have hadd : (Int.cast ∘ ((fun i ↦ ((castHom hD (ZMod D) (r i)).val : ℤ)) +
      D • fun i ↦ (((r i).val / D : ℕ) : ℤ)) : ι → ℚ) = fun i ↦ ((r i).val : ℚ) := by
    ext i
    have h : (castHom hD (ZMod D) (r i)).val + D * ((r i).val / D) = (r i).val := by
      rw [castHom_apply, ← natCast_val, val_natCast, Nat.mod_add_div]
    rw [Function.comp_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    exact_mod_cast h
  have hred : (Int.cast ∘ (fun i ↦ ((castHom hD (ZMod D) (r i)).val : ℤ)) : ι → ℚ) =
      fun i ↦ ((castHom hD (ZMod D) (r i)).val : ℚ) := funext fun i ↦ Int.cast_natCast _
  rwa [hadd, hred] at hl

/-! ### The sum of exponentials and the change of the modulus -/

/-- **The Gauss factor as a sum of exponentials.** Let `D` be a denominator of `Q`, let `m` be prime
to `D`, and let `z` be an integer with `z m ≡ a` modulo `D`. Then `G(Q, a/m)` is the average of
`e(z Q(r))` over the residues `r` modulo `D`. -/
theorem nahmGaussFactor_eq_sum_exp {D : ℕ} [NeZero D] (hden : IsQuadraticDenominator A B C D)
    {a z : ℤ} {m : ℕ} (hm : m.Coprime D) (hz : (z : ZMod D) * m = a) :
    nahmGaussFactor A B C D a m =
      ((D : ℂ) ^ Fintype.card ι)⁻¹ * ∑ r : ι → ZMod D, Complex.exp
        (2 * Real.pi * Complex.I *
          (z * (quadraticExponent A B C fun i ↦ ((r i).val : ℚ) : ℚ))) := by
  rw [nahmGaussFactor_def,
    (mul_inv_eq_iff_eq_mul_of_isUnit ((isUnit_iff_coprime m D).2 hm)).2 hz.symm]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hk : (((D * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num : ℤ) : ℂ) =
      D * ((quadraticExponent A B C fun i ↦ ((r i).val : ℚ) : ℚ) : ℂ) := by
    have h := hden.intCast_num_mul_quadraticExponent fun i ↦ ((r i).val : ℤ)
    simp only [Function.comp_def, Int.cast_natCast] at h
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) h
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
  have hsum := sum_comp_castHom (ι := ι) D ht'.symm fun y ↦ Complex.exp (2 * Real.pi * Complex.I *
    (z * (quadraticExponent A B C fun i ↦ ((y i).val : ℚ) : ℚ)))
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne D)
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (ht ▸ NeZero.ne D'))
  rw [nahmGaussFactor_eq_sum_exp (hden.of_dvd hD (NeZero.pos D')) hm hz,
    nahmGaussFactor_eq_sum_exp hden (hm.coprime_dvd_right hD) hzD,
    Finset.sum_congr rfl fun r _ ↦ exp_mul_quadraticExponent_val_castHom hper hD z r, hsum]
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

/-! ### The phase of a Nahm sum at a rational point -/

omit [DecidableEq ι] in
/-- **The phase of a Nahm sum at a rational point splits.** Let `D` be a denominator of `Q` and let
`m` be prime to `D`. Then `e(Q(n) a / m) = e(ā Q(n)) ζ ^ Q(n)`, where `ā = a m⁻¹` modulo `D` and
`ζ = e(a / m)`. The first factor is the term of the Gauss factor `TauCeti.nahmGaussFactor`. In the
second factor the rational number `Q(n)` is read modulo `m`, by inverting its denominator. -/
theorem IsQuadraticDenominator.exp_quadraticExponent_mul_div {D m : ℕ} [NeZero D] [NeZero m]
    (h : IsQuadraticDenominator A B C D) (hm : m.Coprime D) (a : ℤ) (n : ι → ℤ) :
    Complex.exp (2 * Real.pi * Complex.I *
        ((quadraticExponent A B C (Int.cast ∘ n) : ℚ) * (a / m))) =
      stdAddChar ((a : ZMod D) * (m : ZMod D)⁻¹ *
          ((D * quadraticExponent A B C (Int.cast ∘ n)).num : ZMod D)) *
        stdAddChar ((a : ZMod m) * (((quadraticExponent A B C (Int.cast ∘ n)).num : ZMod m) *
          ((quadraticExponent A B C (Int.cast ∘ n)).den : ZMod m)⁻¹)) := by
  set Q := quadraticExponent A B C (Int.cast ∘ n)
  have hk : ((D * Q).num : ℚ) = D * Q := h.intCast_num_mul_quadraticExponent n
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne D)
  have hk' : ((D * Q).num : ℂ) = D * (Q : ℂ) := by exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) hk
  have hsplit := stdAddChar_eq_mul_of_coprime hm.symm ((a * (D * Q).num : ℤ) : ZMod (D * m))
  rw [stdAddChar_coe] at hsplit
  simp only [map_intCast] at hsplit
  rw [← ZMod.inv_mul_num_natCast_mul hm (h.den_quadraticExponent_dvd n)]
  push_cast at hsplit ⊢
  rw [hk'] at hsplit
  convert hsplit using 2
  · field_simp
  · congr 1; ring
  · congr 1; ring

omit [DecidableEq ι] in
/-- Let `d` be a denominator of `Q` and let `m` be odd and prime to `d`. Then the residue of the
rational number `Q(n)` modulo `m` depends only on `n` modulo `m`. -/
theorem IsQuadraticDenominator.num_mul_inv_den_quadraticExponent_congr {d m : ℕ}
    (h : IsQuadraticDenominator A B C d) (hm : Odd m) (hmd : m.Coprime d) {n n' : ι → ℤ}
    (hn : ∀ i, n i ≡ n' i [ZMOD m]) :
    ((quadraticExponent A B C (Int.cast ∘ n)).num : ZMod m) *
        ((quadraticExponent A B C (Int.cast ∘ n)).den : ZMod m)⁻¹ =
      (quadraticExponent A B C (Int.cast ∘ n')).num *
        ((quadraticExponent A B C (Int.cast ∘ n')).den : ZMod m)⁻¹ := by
  rw [← ZMod.inv_mul_num_natCast_mul hmd (h.den_quadraticExponent_dvd n),
    ← ZMod.inv_mul_num_natCast_mul hmd (h.den_quadraticExponent_dvd n'),
    (intCast_eq_intCast_iff _ _ m).2 (h.num_mul_quadraticExponent_modEq hm hn)]

omit [DecidableEq ι] in
/-- **The Chinese remainder split of the phase.** Let `d` be a denominator and a strong period of
`Q₀(n) = ½ nᵀ A n + B ⬝ᵥ n`, and let `m` be odd and prime to `d`. Then the phase of the term of
index `n` of the Nahm sum at `a / m` is the product of `e(C a / m)`, of the term of the Gauss factor
at the residue of `n` modulo `d`, and of `ζ ^ Q₀(k)`, where `ζ = e(a / m)` and `k` is the residue of
`n` modulo `m`. -/
theorem NahmDatum.exp_quadraticExponent_toReal_mul_div (D : NahmDatum ℚ ι) {d m : ℕ} [NeZero d]
    [NeZero m] (hden : IsQuadraticDenominator D.A D.B 0 d)
    (hper : IsQuadraticStrongPeriod D.A D.B 0 d) (hm : Odd m) (hmd : m.Coprime d) (a : ℤ)
    (n : ι → ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (quadraticExponent D.toReal.A D.toReal.B D.toReal.C
        fun i ↦ (n i : ℝ) : ℝ) * (a / m : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (D.C * (a / m))) *
        (stdAddChar ((a : ZMod m) *
            (((quadraticExponent D.A D.B 0 fun i ↦ ((n i : ZMod m).val : ℚ)).num : ZMod m) *
              ((quadraticExponent D.A D.B 0 fun i ↦ ((n i : ZMod m).val : ℚ)).den : ZMod m)⁻¹)) *
          stdAddChar ((a : ZMod d) * (m : ZMod d)⁻¹ *
            ((d * quadraticExponent D.A D.B 0 fun i ↦ ((n i : ZMod d).val : ℚ)).num :
              ZMod d))) := by
  have hmod (l : ℕ) [NeZero l] (i : ι) : (n i : ℤ) ≡ ((n i : ZMod l).val : ℤ) [ZMOD l] := by
    rw [← intCast_eq_intCast_iff]
    simp
  have hsplit := hden.exp_quadraticExponent_mul_div hmd a fun i ↦ (n i : ℤ)
  rw [hden.num_mul_inv_den_quadraticExponent_congr hm hmd (hmod m),
    (intCast_eq_intCast_iff _ _ d).2 (hper.num_mul_quadraticExponent_modEq d (hmod d))] at hsplit
  simp only [Function.comp_def, Int.cast_natCast] at hsplit
  have hQ : (quadraticExponent D.toReal.A D.toReal.B D.toReal.C fun i ↦ (n i : ℝ)) =
      ((quadraticExponent D.A D.B 0 (fun i ↦ (n i : ℚ)) + D.C : ℚ) : ℝ) := by
    have h := D.quadraticExponent_toReal fun i ↦ (n i : ℚ)
    simp only [Function.comp_def, Rat.cast_natCast] at h
    rw [h, quadraticExponent_def, quadraticExponent_def, add_zero]
  rw [mul_comm (stdAddChar _) (stdAddChar _), ← hsplit, ← Complex.exp_add, hQ]
  congr 1
  push_cast
  ring

/-- The Gauss factor of an integer-valued quadratic exponent is `1`, for every modulus `D`. -/
@[simp]
theorem IsQuadraticDenominator.nahmGaussFactor_eq_one (h : IsQuadraticDenominator A B C 1) (D : ℕ)
    [NeZero D] (a : ℤ) (m : ℕ) : nahmGaussFactor A B C D a m = 1 := by
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne D)
  have hterm (r : ι → ZMod D) :
      ((D * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num : ZMod D) = 0 := by
    obtain ⟨k, hk⟩ := h.exists_intCast_eq fun i ↦ ((r i).val : ℤ)
    simp only [Nat.cast_one, one_mul, Function.comp_def, Int.cast_natCast] at hk
    rw [← hk, ← Int.cast_natCast D, ← Int.cast_mul, Rat.num_intCast]
    simp
  rw [nahmGaussFactor_def, Finset.sum_congr rfl fun r _ ↦ by rw [hterm r]]
  simp [hD]

end TauCeti
