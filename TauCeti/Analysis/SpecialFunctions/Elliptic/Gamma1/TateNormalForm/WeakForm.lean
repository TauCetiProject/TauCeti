/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.WeakForm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.DivisionValues.WeakForm

/-!
# The Tate normal form coefficients are weak forms

For `z ∈ ℍ`, the Tate normal form coefficients `(a(z), b(z))` of `E_z = ℂ / (ℤ z + ℤ)` with the
point `1 / N` are holomorphic and `Γ₁(N)`-invariant on `ℍ`. This file shows that they grow at most
exponentially at every cusp: they are weak forms of weight `0` for `Γ₁(N)`.

With `x = ℘(1 / N)`, `y = ℘'(1 / N)` and `Q = Ψ₃(x)` the value of the `3`-division polynomial,
`a = 2 Q (3 x² - g₂ / 4) / y⁴` and `b = Q³ / y⁸`
(`UpperHalfPlane.tateNormalFormCoeffs_pointedWeierstrassCurve`). The values `x` and `y` are `N²`
and `-2 N³` times Eisenstein series of level `N`, of weight `2` and `3`, and `g₂`, `g₃` are
multiples of `E₄`, `E₆`. So all four are weak forms for `Γ(N)`
(`TauCeti.EisensteinSeries.isWeakForm_weierstrassP_periodPair_div`,
`TauCeti.EisensteinSeries.isWeakForm_derivWeierstrassP_periodPair_div`,
`UpperHalfPlane.isWeakForm_g₂_periodPair`, `UpperHalfPlane.isWeakForm_g₃_periodPair`), and so are
`a` and `b`, of weight `0`: weak forms are closed under sums, products and quotients by weak forms
without zeros on `ℍ`, and `y` has no zeros for `N ≥ 3`. Being `Γ₁(N)`-invariant, `a` and `b` are
weak forms for `Γ₁(N)` (`TauCeti.IsWeakForm.of_slash_eq`). The unit `u = y³ / Q` of the change of
variables to Tate normal form is a weak form of weight `1`, for the same reasons. No
expansion at the cusps is computed. For `N < 3` the coefficients vanish.

## Main results

* `UpperHalfPlane.isWeakForm_fst_tateNormalFormCoeffs_pointedWeierstrassCurve` and
  `UpperHalfPlane.isWeakForm_snd_tateNormalFormCoeffs_pointedWeierstrassCurve`: the Tate
  coefficients `a` and `b` are weak forms of weight `0` for `Γ₁(N)`.
* `UpperHalfPlane.isWeakForm_tateNormalFormScale_pointedWeierstrassCurve`: the unit of the change
  of variables to Tate normal form is a weak form of weight `1` for `Γ₁(N)`.
* `UpperHalfPlane.isWeakForm_tateNormalFormScale_pointedWeierstrassCurve_zpow`: its `k`-th
  power is a weak form of weight `k`, for every integer `k`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5, 2.4 and 4.8.
-/

public section

open CongruenceSubgroup ModularForm PeriodPair TauCeti
open scoped MatrixGroups UpperHalfPlane

namespace UpperHalfPlane

variable {N : ℕ}

/-- `x = ℘(1 / N)` is a weak form of weight `2` for `Γ(N)`. -/
private theorem isWeakForm_weierstrassP_periodPair_one_div :
    IsWeakForm (Gamma N) 2 fun z : ℍ ↦ ℘[z.periodPair] (1 / N) := by
  simpa using EisensteinSeries.isWeakForm_weierstrassP_periodPair_div (N := N) ![0, 1]

/-- `y = ℘'(1 / N)` is a weak form of weight `3` for `Γ(N)`. -/
private theorem isWeakForm_derivWeierstrassP_periodPair_one_div :
    IsWeakForm (Gamma N) 3 fun z : ℍ ↦ ℘'[z.periodPair] (1 / N) := by
  simpa using EisensteinSeries.isWeakForm_derivWeierstrassP_periodPair_div (N := N) ![0, 1]

/-- The value `Q = Ψ₃(℘(1 / N))` of the `3`-division polynomial of `E_z` is a weak form of weight
`8` for `Γ(N)`, being `3 x⁴ - (3 / 2) g₂ x² - 3 g₃ x - g₂² / 16` with `x = ℘(1 / N)`. -/
private theorem isWeakForm_eval_Ψ₃_weierstrassP_periodPair_one_div :
    IsWeakForm (Gamma N) 8 fun z : ℍ ↦
      z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / N)) := by
  have hx := isWeakForm_weierstrassP_periodPair_one_div (N := N)
  have hg₂ := isWeakForm_g₂_periodPair.mono (le_top (a := Gamma N))
  have hg₃ := isWeakForm_g₃_periodPair.mono (le_top (a := Gamma N))
  convert ((((hx.pow 4).smul (3 : ℂ)).sub ((hg₂.mul (hx.pow 2)).smul (3 / 2 : ℂ))).sub
    ((hg₃.mul hx).smul (3 : ℂ))).sub ((hg₂.pow 2).smul (1 / 16 : ℂ)) using 1
  · norm_num
  ext z
  simp only [eval_Ψ₃_weierstrassCurve, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply,
    smul_eq_mul]
  ring

/-- **The Tate coefficient `a` is a weak form.** The first Tate normal form coefficient `a(z)` of
`(E_z, 1 / N)` is a weak form of weight `0` for `Γ₁(N)`: it is meromorphic at every cusp. -/
theorem isWeakForm_fst_tateNormalFormCoeffs_pointedWeierstrassCurve :
    IsWeakForm (Gamma1 N) 0 fun z : ℍ ↦ (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 := by
  obtain hN | hN := lt_or_ge N 3
  · convert isWeakForm_const (Γ := Gamma1 N) 0 using 1
    ext z
    simp [tateNormalFormCoeffs_pointedWeierstrassCurve_of_lt_three hN]
  have : NeZero N := ⟨by omega⟩
  have hx := isWeakForm_weierstrassP_periodPair_one_div (N := N)
  have hQ := isWeakForm_eval_Ψ₃_weierstrassP_periodPair_one_div (N := N)
  have hg₂ := isWeakForm_g₂_periodPair.mono (le_top (a := Gamma N))
  have ha : IsWeakForm (Gamma N) 0 fun z : ℍ ↦
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 := by
    convert ((hQ.smul (2 : ℂ)).mul (((hx.pow 2).smul (3 : ℂ)).sub (hg₂.smul (1 / 4 : ℂ)))).div
      (isWeakForm_derivWeierstrassP_periodPair_one_div.pow 4)
      (fun z ↦ pow_ne_zero 4 (derivWeierstrassP_periodPair_one_div_ne_zero hN z)) using 1
    · norm_num
    ext z
    rw [tateNormalFormCoeffs_pointedWeierstrassCurve]
    simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    ring
  refine ha.of_slash_eq fun γ hγ ↦ ?_
  rw [ModularForm.SL_slash_zero]
  exact funext fun z ↦
    congrArg Prod.fst (tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem hγ z)

/-- **The Tate coefficient `b` is a weak form.** The second Tate normal form coefficient `b(z)` of
`(E_z, 1 / N)` is a weak form of weight `0` for `Γ₁(N)`: it is meromorphic at every cusp. -/
theorem isWeakForm_snd_tateNormalFormCoeffs_pointedWeierstrassCurve :
    IsWeakForm (Gamma1 N) 0 fun z : ℍ ↦ (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 := by
  obtain hN | hN := lt_or_ge N 3
  · convert isWeakForm_const (Γ := Gamma1 N) 0 using 1
    ext z
    simp [tateNormalFormCoeffs_pointedWeierstrassCurve_of_lt_three hN]
  have : NeZero N := ⟨by omega⟩
  have hb : IsWeakForm (Gamma N) 0 fun z : ℍ ↦
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 := by
    convert ((isWeakForm_eval_Ψ₃_weierstrassP_periodPair_one_div (N := N)).pow 3).div
      (isWeakForm_derivWeierstrassP_periodPair_one_div.pow 8)
      (fun z ↦ pow_ne_zero 8 (derivWeierstrassP_periodPair_one_div_ne_zero hN z)) using 1
    · norm_num
    ext z
    rw [tateNormalFormCoeffs_pointedWeierstrassCurve]
    simp only [Pi.div_apply, Pi.pow_apply]
  refine hb.of_slash_eq fun γ hγ ↦ ?_
  rw [ModularForm.SL_slash_zero]
  exact funext fun z ↦
    congrArg Prod.snd (tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem hγ z)

/-- **The scale of the Tate normal form is a weak form of weight one.** The unit `u` of the change
of variables from `(E_z, 1 / N)` to its Tate normal form is a weak form of weight `1` for `Γ₁(N)`.
For `N ≥ 4` it has no zeros on `ℍ`
(`UpperHalfPlane.tateNormalFormScale_pointedWeierstrassCurve_ne_zero`), and for `N < 4` it
vanishes. -/
theorem isWeakForm_tateNormalFormScale_pointedWeierstrassCurve :
    IsWeakForm (Gamma1 N) 1 fun z : ℍ ↦ (z.pointedWeierstrassCurve N).tateNormalFormScale := by
  obtain hN | hN := lt_or_ge N 4
  · simp only [tateNormalFormScale_pointedWeierstrassCurve_of_lt_four hN]
    exact isWeakForm_zero
  have : NeZero N := ⟨by omega⟩
  have hQ₀ (z : ℍ) : z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / N)) ≠ 0 := by
    have h := tateNormalFormScale_pointedWeierstrassCurve_ne_zero hN z
    rw [tateNormalFormScale_pointedWeierstrassCurve] at h
    exact (div_ne_zero_iff.mp h).2
  have ht : IsWeakForm (Gamma N) 1 fun z : ℍ ↦
      (z.pointedWeierstrassCurve N).tateNormalFormScale := by
    convert (isWeakForm_derivWeierstrassP_periodPair_one_div.pow 3).div
      isWeakForm_eval_Ψ₃_weierstrassP_periodPair_one_div hQ₀ using 1
    · norm_num
    ext z
    rw [tateNormalFormScale_pointedWeierstrassCurve]
    simp only [Pi.div_apply, Pi.pow_apply]
  refine ht.of_slash_eq fun γ hγ ↦ funext fun z ↦ ?_
  rw [ModularForm.SL_slash_apply, tateNormalFormScale_pointedWeierstrassCurve_smul_of_mem hγ,
    zpow_neg_one, mul_right_comm, mul_inv_cancel₀ (denom_ne_zero γ z), one_mul]

/-- For every integer `k`, the `k`-th power of the unit `u` of the change of variables from
`(E_z, 1 / N)` to its Tate normal form is a weak form of weight `k` for `Γ₁(N)`. For `N ≥ 4` it has
no zeros on `ℍ` (`UpperHalfPlane.tateNormalFormScale_pointedWeierstrassCurve_ne_zero`), and for
`N < 4` it is `0 ^ k`. -/
theorem isWeakForm_tateNormalFormScale_pointedWeierstrassCurve_zpow (k : ℤ) :
    IsWeakForm (Gamma1 N) k fun z : ℍ ↦ (z.pointedWeierstrassCurve N).tateNormalFormScale ^ k := by
  obtain hN | hN := lt_or_ge N 4
  · simp only [tateNormalFormScale_pointedWeierstrassCurve_of_lt_four hN]
    obtain rfl | hk := eq_or_ne k 0
    · simpa using isWeakForm_const (Γ := Gamma1 N) 1
    · simp only [zero_zpow k hk]
      exact isWeakForm_zero
  have : NeZero N := ⟨by omega⟩
  have hu := isWeakForm_tateNormalFormScale_pointedWeierstrassCurve (N := N)
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa [Pi.pow_def] using hu.pow n
  · simpa [Pi.pow_def, Pi.inv_def] using (hu.pow n).inv fun z ↦
      pow_ne_zero n (tateNormalFormScale_pointedWeierstrassCurve_ne_zero hN z)

end UpperHalfPlane
