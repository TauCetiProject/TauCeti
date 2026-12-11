/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic
public import TauCeti.NumberTheory.ModularForms.WeakForm
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization.WeakForm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.DivisionValues.WeakForm

/-!
# The Tate coordinates on the compactified modular curve `X₁(N)`

For `N ≥ 4`, the point of the fine moduli scheme `Y₁(N)` attached to `z ∈ ℍ` has coordinates the
Tate normal form coefficients `(a(z), b(z))` of `E_z = ℂ / (ℤ z + ℤ)` with the point `1 / N`. The
functions `a` and `b` are holomorphic and `Γ₁(N)`-invariant on `ℍ`. This file shows that they are
meromorphic at the cusps, so that they are meromorphic functions on the compact Riemann surface
`X₁(N) = Γ₁(N) \ ℍ*` (`TauCeti.tateAMeromorphicFunction`, `TauCeti.tateBMeromorphicFunction`).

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
weak forms for `Γ₁(N)` (`TauCeti.IsWeakForm.of_slash_eq`): they grow at most exponentially at every
cusp, which makes them meromorphic there (`TauCeti.IsWeakForm.meromorphicFunction`). No expansion
at the cusps is computed. For `N < 3` the coefficients vanish.

## Main results

* `UpperHalfPlane.isWeakForm_fst_tateNormalFormCoeffs_pointedWeierstrassCurve` and
  `UpperHalfPlane.isWeakForm_snd_tateNormalFormCoeffs_pointedWeierstrassCurve`: the Tate
  coefficients `a` and `b` are weak forms of weight `0` for `Γ₁(N)`.
* `TauCeti.tateAMeromorphicFunction` and `TauCeti.tateBMeromorphicFunction`: `a` and `b` as
  meromorphic functions on `X₁(N)`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5, 2.4 and 4.8.
-/

public noncomputable section

open CongruenceSubgroup ModularForm PeriodPair Subgroup.CompactifiedQuotient TauCeti
open scoped MatrixGroups UpperHalfPlane

/-! ### The Tate coefficients -/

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

end UpperHalfPlane

/-! ### The Tate coordinates as meromorphic functions on `X₁(N)` -/

namespace TauCeti

variable (N : ℕ) [NeZero N]

/-- The first Tate normal form coefficient `a` of `(E_z, 1 / N)`, as a meromorphic function on the
compactified modular curve `X₁(N)`. Its value at the orbit of `z` is `a(z)`
(`TauCeti.tateAMeromorphicFunction_ofQuotient_mk`). -/
def tateAMeromorphicFunction :
    RiemannSurface.MeromorphicFunction ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient :=
  IsWeakForm.meromorphicFunction
    (UpperHalfPlane.isWeakForm_fst_tateNormalFormCoeffs_pointedWeierstrassCurve (N := N))

/-- The value of `TauCeti.tateAMeromorphicFunction N` at the orbit of `z` is `a(z)`. -/
@[simp]
theorem tateAMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    tateAMeromorphicFunction N (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 :=
  IsWeakForm.meromorphicFunction_ofQuotient_mk _ z

/-- The finite part of `TauCeti.tateAMeromorphicFunction N` at the orbit of `z` is `a(z)`. -/
@[simp]
theorem finitePart_tateAMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    (tateAMeromorphicFunction N).finitePart (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 :=
  RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
    (tateAMeromorphicFunction_ofQuotient_mk N z)

/-- The second Tate normal form coefficient `b` of `(E_z, 1 / N)`, as a meromorphic function on
the compactified modular curve `X₁(N)`. Its value at the orbit of `z` is `b(z)`
(`TauCeti.tateBMeromorphicFunction_ofQuotient_mk`). -/
def tateBMeromorphicFunction :
    RiemannSurface.MeromorphicFunction ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient :=
  IsWeakForm.meromorphicFunction
    (UpperHalfPlane.isWeakForm_snd_tateNormalFormCoeffs_pointedWeierstrassCurve (N := N))

/-- The value of `TauCeti.tateBMeromorphicFunction N` at the orbit of `z` is `b(z)`. -/
@[simp]
theorem tateBMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    tateBMeromorphicFunction N (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 :=
  IsWeakForm.meromorphicFunction_ofQuotient_mk _ z

/-- The finite part of `TauCeti.tateBMeromorphicFunction N` at the orbit of `z` is `b(z)`. -/
@[simp]
theorem finitePart_tateBMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    (tateBMeromorphicFunction N).finitePart (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 :=
  RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
    (tateBMeromorphicFunction_ofQuotient_mk N z)

end TauCeti
