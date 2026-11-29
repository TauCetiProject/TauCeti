/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
import TauCeti.NumberTheory.NumberField.DedekindZeta.Basic

/-!
# `3-4-1` nonvanishing for norm-twisted-square ideal weights

Let `K` be a number field and `χ : TauCeti.MultiplicativeIdealWeight K` satisfy
`(χ ^ 2).IsNormTwistOnGood u` (`χ ^ 2` is `I ↦ N(I) ^ (u * I)` on its good ideals). Then `χ` is
unitary (`unitaryOfIsNormTwistOnGoodSq`) and `L(χ ^ 2, ·)` agrees on `Re s > 1` with the
`u * I`-translate of a Dedekind zeta function with finitely many Euler factors removed, so the
`3-4-1` inequality rules out zeros of any continuation `L` differentiable at `s` on
`Re s = 1 \ {1 + (u / 2) * I}`.

## Main results

* `TauCeti.MultiplicativeIdealWeight.ne_zero_of_eqOn_LSeries_of_isNormTwistOnGood_sq`

## References

* H. Davenport, *Multiplicative Number Theory*, Chapter 4; Mathlib's
  `DirichletCharacter.LFunction_ne_zero_of_re_eq_one`
  (`Mathlib/NumberTheory/LSeries/Nonvanishing.lean`).
-/

public section

namespace TauCeti.MultiplicativeIdealWeight

open Complex IsDedekindDomain NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **The `3-4-1` nonvanishing criterion on `Re s = 1` away from `1 + (u / 2) * I`** for a
completely multiplicative ideal weight `χ` whose square is a purely imaginary norm twist
`I ↦ N(I) ^ (u * I)` on its good ideals: if `L` agrees with `L(χ, ·)` on `Re z > 1` and is
complex differentiable at `s` (with `Re s = 1` and `s ≠ 1 + (u / 2) * I`), then `L s ≠ 0`. -/
theorem ne_zero_of_eqOn_LSeries_of_isNormTwistOnGood_sq
    (χ : MultiplicativeIdealWeight K) {u : ℝ} (hχ₂ : (χ ^ 2).IsNormTwistOnGood u)
    {L : ℂ → ℂ} {s : ℂ} (hs : s.re = 1) (hsu : s ≠ 1 + (u : ℂ) / 2 * Complex.I)
    (hLs : DifferentiableAt ℂ L s)
    (hLL : Set.EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {z | 1 < z.re}) :
    L s ≠ 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (χ ^ 2).badPrimes = (S : Set (HeightOneSpectrum (𝓞 K))) :=
    ⟨(χ ^ 2).finite_badPrimes.toFinset, (χ ^ 2).finite_badPrimes.coe_toFinset.symm⟩
  obtain ⟨T, hT, hTL⟩ := exists_differentiableOn_eq_LSeries_ofBadPrimes K S
  set w₀ : ℂ := 2 * s - 1 - (u : ℂ) * Complex.I
  have hcont : ContinuousAt (fun z : ℂ ↦ T (z - (u : ℂ) * Complex.I)) (2 * s - 1) :=
    ((hT.differentiableAt (((isOpen_lt continuous_const Complex.continuous_re).sdiff
      isClosed_singleton).mem_nhds
        ⟨setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K (by norm_num [w₀, hs] :
            1 ≤ w₀.re),
          fun (h : w₀ = 1) ↦ hsu (by linear_combination h / 2)⟩)).continuousAt).comp_of_eq
      (continuousAt_id.sub continuousAt_const) rfl
  refine (unitaryOfIsNormTwistOnGoodSq hχ₂).ne_zero_of_eqOn_LSeries hs hLs ?_ hcont fun z hz ↦ ?_
  · rwa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, val_unitaryOfIsNormTwistOnGoodSq]
  · rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, UnitaryIdealWeight.val_pow,
      val_unitaryOfIsNormTwistOnGoodSq, hχ₂.LSeries_normCoeff hS, hTL (by simpa using hz)]

end TauCeti.MultiplicativeIdealWeight
