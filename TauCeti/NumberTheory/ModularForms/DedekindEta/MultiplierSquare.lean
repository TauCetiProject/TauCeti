/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Kronecker
import TauCeti.NumberTheory.ModularForms.DedekindEta.Quotient

/-!
# The square of the eta multiplier

The eta multiplier `ε(γ) = TauCeti.ModularForm.etaMultiplier γ` is the 24th root of unity with
`η(γ τ) = ε(γ) √(c τ + d) η(τ)` on the upper half-plane, for `γ = (a b; c d) ∈ SL(2, ℤ)` and the
principal square root. Because of the square root, `ε` itself is not multiplicative. Its square
is: `η²` transforms in weight one with the factor `ε(γ)²` and no square root, and the slash action
is a right action, so `γ ↦ ε(γ)²` is a character of `SL(2, ℤ)`. It takes the values
`ε(S)² = -i`, `ε(T)² = e^{π i / 6}` and `ε(-1)² = -1`.

This file proves that multiplicativity and the explicit values of `ε(γ)²`, free of Dedekind sums:

* `ε(γ)² = e^{π i (b d (1 - c²) + c (a + d - 3)) / 6}` if `c` is odd;
* `ε(γ)² = -i e^{π i (a c (1 - d²) + d (b - c + 3)) / 6}` if `d` is odd.

Since `c` and `d` are coprime, one of them is odd, so the two formulas determine `ε(γ)²`. Both hold
for `c` of either sign and agree when `c` and `d` are both odd. For `c > 0`, respectively `c ≥ 0`,
they are the squares of the Kronecker-symbol forms of `ε`
(`TauCeti.ModularForm.etaMultiplier_eq_kroneckerSym_mul_of_c_pos_of_odd_c`,
`TauCeti.ModularForm.etaMultiplier_eq_kroneckerSym_mul_of_c_nonneg_of_odd_d`), whose symbols square
to `1`; the case `c < 0` passes to `-γ`, as `ε(-γ)² = -ε(γ)²`.

The character `ε²` is the multiplier of the Siegel functions `g_r`, which transform by
`g_r(γ τ) = ε(γ)² g_{r γ}(τ)`; the two formulas above are the root-of-unity factor of that law as
stated by Kubert and Lang and by Shin.

## Main results

* `TauCeti.ModularForm.etaMultiplier_mul_sq`: `ε(γ δ)² = ε(γ)² ε(δ)²`.
* `TauCeti.ModularForm.etaMultiplier_inv_sq`, `TauCeti.ModularForm.etaMultiplier_neg_sq`:
  `ε(γ⁻¹)² = (ε(γ)²)⁻¹` and `ε(-γ)² = -ε(γ)²`.
* `TauCeti.ModularForm.etaMultiplier_S_sq`, `TauCeti.ModularForm.etaMultiplier_T_sq`:
  `ε(S)² = -i` and `ε(T)² = e^{π i / 6}`.
* `TauCeti.ModularForm.etaMultiplier_sq_of_odd_c`: the value of `ε(γ)²` for odd `c`.
* `TauCeti.ModularForm.etaMultiplier_sq_of_odd_d`: the value of `ε(γ)²` for odd `d`.

## References

* D. S. Kubert, S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Chapter 2, §1 (the transformation formula `K 1` of Klein forms and its root of unity).
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, Proposition 2.3(ii).
* F. Strömberg, *Computation of Maass waveforms with non-trivial multiplier systems*,
  arXiv:math/0611146, Remark 2.5, for the Kronecker-symbol forms being squared.
-/

public section

open Complex ModularGroup
open scoped Real ModularForm MatrixGroups

namespace TauCeti.ModularForm

/-! ### The character `ε²` -/

/-- At level one, the multiplier of the eta quotient `η²` is `ε²`. -/
private theorem etaQuotientMultiplier_one_two (γ : SL(2, ℤ)) :
    etaQuotientMultiplier 1 (fun _ ↦ 2) ⟨γ, by simp⟩ = etaMultiplier γ ^ 2 := by
  have h (hδ : 1 ∣ 1) : conjScaleGamma0 hδ ⟨γ, by simp⟩ = γ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [etaQuotientMultiplier_def, Finset.prod_eq_single ⟨1, by simp⟩
    (fun b _ hb ↦ absurd (Subtype.ext (by simpa using b.property)) hb) (by simp), h, zpow_ofNat]

/-- **The square of the eta multiplier is a character**: `ε(γ δ)² = ε(γ)² ε(δ)²`. It is the
multiplier of the eta quotient `η²` of level one, which has integral weight one, so its slash
relation is compatible with the slash action (`TauCeti.ModularForm.etaQuotientMultiplier_mul`). -/
@[simp]
theorem etaMultiplier_mul_sq (γ δ : SL(2, ℤ)) :
    etaMultiplier (γ * δ) ^ 2 = etaMultiplier γ ^ 2 * etaMultiplier δ ^ 2 := by
  simpa [etaQuotientMultiplier_one_two] using
    etaQuotientMultiplier_mul 1 (fun _ ↦ 2) (by simp) ⟨γ, by simp⟩ ⟨δ, by simp⟩

/-- `ε(γ⁻¹)² = (ε(γ)²)⁻¹`, since `ε²` is a character. -/
@[simp]
theorem etaMultiplier_inv_sq (γ : SL(2, ℤ)) :
    etaMultiplier γ⁻¹ ^ 2 = (etaMultiplier γ ^ 2)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← etaMultiplier_mul_sq, inv_mul_cancel, etaMultiplier_one, one_pow]

/-- `ε(-γ)² = -ε(γ)²`, since `ε(-1)² = (-i)² = -1`. -/
@[simp]
theorem etaMultiplier_neg_sq (γ : SL(2, ℤ)) :
    etaMultiplier (-γ) ^ 2 = -etaMultiplier γ ^ 2 := by
  rw [← neg_one_mul γ, etaMultiplier_mul_sq, etaMultiplier_neg_one, neg_sq, I_sq, neg_one_mul]

/-- `ε(S)² = -i` for `S = (0 -1; 1 0)`. -/
theorem etaMultiplier_S_sq : etaMultiplier S ^ 2 = -I := by
  rw [etaMultiplier_S, ← exp_natCast_mul, ← exp_neg_pi_div_two_mul_I]
  congr 1
  push_cast
  ring

/-- `ε(T)² = e^{π i / 6}` for `T = (1 1; 0 1)`. -/
theorem etaMultiplier_T_sq : etaMultiplier T ^ 2 = cexp (π * I / 6) := by
  rw [etaMultiplier_T, ← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-! ### The explicit values -/

/-- The value of `ε(γ)²` for odd `c > 0`: the square of the Kronecker form. -/
private theorem etaMultiplier_sq_of_c_pos_of_odd_c (γ : SL(2, ℤ)) (hc : 0 < γ 1 0)
    (hodd : Odd (γ 1 0)) :
    etaMultiplier γ ^ 2 = cexp (π * I *
      ((γ 0 1 * γ 1 1 * (1 - γ 1 0 ^ 2) + γ 1 0 * (γ 0 0 + γ 1 1 - 3) : ℤ) : ℂ) / 6) := by
  rw [etaMultiplier_eq_kroneckerSym_mul_of_c_pos_of_odd_c γ hc hodd, mul_pow,
    sq_intCast_kroneckerSym_eq_one (Int.isCoprime_iff_gcd_eq_one.1 (γ.isCoprime_row 1).symm),
    one_mul, ← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The value of `ε(γ)²` for `c ≥ 0` and odd `d`: the square of the Kronecker form, whose exponent
agrees with the stated one by `a d - b c = 1`. -/
private theorem etaMultiplier_sq_of_c_nonneg_of_odd_d (γ : SL(2, ℤ)) (hc : 0 ≤ γ 1 0)
    (hodd : Odd (γ 1 1)) :
    etaMultiplier γ ^ 2 = -I * cexp (π * I *
      ((γ 0 0 * γ 1 0 * (1 - γ 1 1 ^ 2) + γ 1 1 * (γ 0 1 - γ 1 0 + 3) : ℤ) : ℂ) / 6) := by
  rw [etaMultiplier_eq_kroneckerSym_mul_of_c_nonneg_of_odd_d γ hc hodd, mul_pow,
    sq_intCast_kroneckerSym_eq_one (Int.isCoprime_iff_gcd_eq_one.1 (γ.isCoprime_row 1)),
    one_mul, ← exp_natCast_mul, ← exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
  have hdet := γ.intCast_fin_two_mul_sub_mul_eq_one (R := ℂ)
  congr 1
  push_cast
  linear_combination (π * I / 6 * (γ 1 0 * γ 1 1 : ℂ)) * hdet

/-- **The square of the eta multiplier for odd `c`** (Shin, Proposition 2.3(ii)):
for `γ = (a b; c d) ∈ SL(2, ℤ)` with `c` odd, of either sign,
`ε(γ)² = e^{π i (b d (1 - c²) + c (a + d - 3)) / 6}`. -/
theorem etaMultiplier_sq_of_odd_c (γ : SL(2, ℤ)) (hodd : Odd (γ 1 0)) :
    etaMultiplier γ ^ 2 = cexp (π * I *
      ((γ 0 1 * γ 1 1 * (1 - γ 1 0 ^ 2) + γ 1 0 * (γ 0 0 + γ 1 1 - 3) : ℤ) : ℂ) / 6) := by
  have hc0 : γ 1 0 ≠ 0 := fun h ↦ Int.not_odd_zero (h ▸ hodd)
  obtain hc | hc := hc0.lt_or_gt.symm
  · exact etaMultiplier_sq_of_c_pos_of_odd_c γ hc hodd
  have h := etaMultiplier_sq_of_c_pos_of_odd_c (-γ) (by simpa using neg_pos.2 hc)
    (by simpa using hodd.neg)
  rw [etaMultiplier_neg_sq, neg_eq_iff_eq_neg] at h
  rw [h]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  rw [← neg_one_mul (cexp _), ← exp_pi_mul_I_mul_intCast_of_odd hodd.neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The square of the eta multiplier for odd `d`** (Shin, Proposition 2.3(ii)):
for `γ = (a b; c d) ∈ SL(2, ℤ)` with `d` odd and `c` of either sign,
`ε(γ)² = -i e^{π i (a c (1 - d²) + d (b - c + 3)) / 6}`. -/
theorem etaMultiplier_sq_of_odd_d (γ : SL(2, ℤ)) (hodd : Odd (γ 1 1)) :
    etaMultiplier γ ^ 2 = -I * cexp (π * I *
      ((γ 0 0 * γ 1 0 * (1 - γ 1 1 ^ 2) + γ 1 1 * (γ 0 1 - γ 1 0 + 3) : ℤ) : ℂ) / 6) := by
  rcases le_or_gt 0 (γ 1 0) with hc | hc
  · exact etaMultiplier_sq_of_c_nonneg_of_odd_d γ hc hodd
  have h := etaMultiplier_sq_of_c_nonneg_of_odd_d (-γ) (by simpa using hc.le)
    (by simpa using hodd.neg)
  rw [etaMultiplier_neg_sq, neg_eq_iff_eq_neg] at h
  rw [h]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  rw [← mul_neg, ← neg_one_mul (cexp _), ← exp_pi_mul_I_mul_intCast_of_odd hodd,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

end TauCeti.ModularForm
