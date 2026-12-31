/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LFunction.Period
public import TauCeti.NumberTheory.ModularForms.Twist.Basic
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Period.Basic

import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.Module.LinearMap.Iterate

/-!
# Twisted periods of cusp forms are values of twisted `L`-functions

Let `f` be a cusp form of positive weight on `Γ₁(N)`. The integral of `f(z) (z - x)^j dz` along
the vertical geodesic from a rational cusp `x` to `i∞` is the period from `0` to `i∞` of the
translate `f(z + x)`. Combining these over the residues modulo `m`, the periods of a twist of `f`
by a function `Φ` modulo `m` are finite combinations of vertical periods of `f`.

For a primitive Dirichlet character `χ` modulo `m`, with Gauss sum
`τ(χ) = ∑ₐ χ(a) e^{2πia/m}`,
this gives

`∑_{a mod m} χ(a) · 2πi ∫_{i∞}^{a/m} f(z) (z - a/m)^j dz`
`= τ(χ) · j! / (-2πi)^j · L(f ⊗ χ⁻¹, j + 1)`.

The left side is the value of an explicit differential functional on the period symbol of `f`.
These identities express the twisted critical values of cusp forms through periods.

## Main results

* `TauCeti.cuspIntegral_vadd_mul_pow_zero_infty`: translation of vertical periods.
* `TauCeti.cuspIntegral_twist_mul_pow_zero_infty`: vertical periods of an arbitrary twist.
* `TauCeti.sum_dirichletCharacter_mul_cuspIntegral_eq_L`: the twisted Mellin formula.
* `TauCeti.ModularSymbol.sum_dirichletCharacter_mul_eval_iterate_pderiv_periodSymbol`: the same
  formula written with the period symbol.

## References

* R. Pollack, *Overconvergent modular symbols*, Arizona Winter School 2011 lecture notes, §2.1,
  §2.8.
* Y. I. Manin, *Periods of parabolic forms and p-adic Hecke series*, Mat. Sb. **92** (1973),
  378–401, §1.
-/

public section

open UpperHalfPlane hiding I
open Complex MeasureTheory Set OnePoint CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped ModularForm Nat Real MatrixGroups ZMod

namespace TauCeti

/-! ### Twists by functions modulo `m` -/

variable {N m L : ℕ} [NeZero N] [NeZero m] [NeZero L] {k : ℤ}

private lemma integrableOn_vadd_mul_pow (hk : 0 < k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (j : ℕ) (b : ZMod m) :
    IntegrableOn (resToImagAxis
      (fun z : ℍ ↦ f (((b.val : ℝ) / m) +ᵥ z) * (z : ℂ) ^ j)) (Ioi 0) := by
  have : NeZero (N * m * m) := ⟨by simp [NeZero.ne]⟩
  obtain ⟨Φ, hΦ⟩ := CuspForm.exists_twist_eq_vadd (L := N * m * m) f ⟨m, rfl⟩ ⟨N, by ring⟩ b
  simpa only [hΦ] using
    integrableOn_resToImagAxis_mul_pow hk (CuspForm.twist Φ (L := N * m * m) ⟨m, rfl⟩
      ⟨N, by ring⟩ f) j

omit [NeZero L] in
/-- **Periods of a twist.** For any function `Φ` modulo `m`, the vertical period
`∫₀^{i∞} (f ⊗ Φ)(z) zʲ dz` equals
`m⁻¹ ∑ₐ 𝓕Φ(a) ∫_{a/m}^{i∞} f(z) (z - a/m)ʲ dz`. -/
theorem cuspIntegral_twist_mul_pow_zero_infty (hk : 0 < k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (Φ : ZMod m → ℂ)
    (hNL : N * m ∣ L) (hML : m * m ∣ L) (j : ℕ) :
    cuspIntegral (fun z : ℍ ↦ CuspForm.twist Φ hNL hML f z * (z : ℂ) ^ j)
        ((0 : ℚ) : OnePoint ℚ) ∞ =
      (m : ℂ)⁻¹ * ∑ a : ZMod m, ZMod.dft Φ a *
        cuspIntegral (fun z : ℍ ↦ f z * ((z : ℂ) - (a.val : ℂ) / m) ^ j)
          (((a.val : ℚ) / m : ℚ) : OnePoint ℚ) ∞ := by
  let T : ZMod m → ℍ → ℂ := fun a z ↦ f (((a.val : ℝ) / m) +ᵥ z) * (z : ℂ) ^ j
  have hsplit : (fun z : ℍ ↦ CuspForm.twist Φ hNL hML f z * (z : ℂ) ^ j) =
      (m : ℂ)⁻¹ • ∑ a : ZMod m, ZMod.dft Φ a • T a := by
    funext z
    simp only [CuspForm.twist_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, T,
      mul_assoc, Finset.sum_mul, Finset.mul_sum]
  have hint : ∀ a ∈ (Finset.univ : Finset (ZMod m)),
      IntegrableOn (resToImagAxis ((ZMod.dft Φ a • T a) ∣[(2 : ℤ)] (1 : GL (Fin 2) ℚ)))
        (Ioi 0) := by
    intro a _
    rw [SlashAction.slash_one, resToImagAxis_smul]
    exact (integrableOn_vadd_mul_pow (m := m) hk f j a).const_mul _
  have hsum := cuspIntegral_sum (g := (1 : GL (Fin 2) ℚ)) Finset.univ hint
  simp only [one_smul] at hsum
  rw [hsplit, cuspIntegral_smul, hsum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [cuspIntegral_smul]
  congr 1
  have ht := cuspIntegral_vadd_mul_pow_zero_infty (f : ℍ → ℂ) ((a.val : ℚ) / m) j
  push_cast at ht
  exact ht

/-! ### Primitive Dirichlet characters -/

private lemma gaussSum_mul_dft_inv {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive)
    (a : ZMod m) :
    gaussSum χ ZMod.stdAddChar * ZMod.dft (⇑χ⁻¹) a = m * χ a := by
  have hprod := DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hχ
    (ZMod.isPrimitive_stdAddChar m)
  rw [ZMod.card] at hprod
  rw [hχ.inv.fourierTransform_eq_inv_mul_gaussSum, inv_inv, ← neg_one_mul, map_mul]
  have hneg : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  linear_combination (χ a * χ (-1)) * hprod + ((m : ℂ) * χ a) * hneg

/-- **The twisted Mellin formula.** Let `f` be a cusp form of positive weight on `Γ₁(N)` and `χ`
a primitive Dirichlet character modulo `m`. The combination
`∑ₐ χ(a) · 2πi ∫_{i∞}^{a/m} f(z) (z - a/m)ʲ dz` is
`τ(χ) · j! / (-2πi)ʲ` times the value at
`j + 1` of the `L`-function of the twist of `f` by `χ⁻¹`, taken at any level `L` admissible for
the twist. The identity holds for every natural number `j`, not only at critical values. -/
theorem sum_dirichletCharacter_mul_cuspIntegral_eq_L (hk : 0 < k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hNL : N * m ∣ L) (hML : m * m ∣ L) (j : ℕ) :
    ∑ a : ZMod m, χ a * (2 * π * I) *
        cuspIntegral (fun z : ℍ ↦ f z * ((z : ℂ) - (a.val : ℂ) / m) ^ j)
          ∞ (((a.val : ℚ) / m : ℚ) : OnePoint ℚ) =
      gaussSum χ ZMod.stdAddChar * (j ! / (-2 * π * I) ^ j) *
        ModularForm.L hk (CuspForm.twist (⇑χ⁻¹) hNL hML f) (j + 1) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hL := cuspIntegral_mul_pow_zero_infty_eq_L hk (CuspForm.twist (⇑χ⁻¹) hNL hML f) j
  rw [cuspIntegral_twist_mul_pow_zero_infty hk] at hL
  set P : ZMod m → ℂ := fun a ↦
    cuspIntegral (fun z : ℍ ↦ f z * ((z : ℂ) - (a.val : ℂ) / m) ^ j)
      (((a.val : ℚ) / m : ℚ) : OnePoint ℚ) ∞ with hP
  have hsum : ∑ a : ZMod m, χ a * P a =
      gaussSum χ ZMod.stdAddChar * (j ! / (-2 * π * I) ^ (j + 1) *
        ModularForm.L hk (CuspForm.twist (⇑χ⁻¹) hNL hML f) (j + 1)) := by
    rw [← hL, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hg := gaussSum_mul_dft_inv hχ a
    symm
    calc (m : ℂ)⁻¹ * (gaussSum χ ZMod.stdAddChar * (ZMod.dft (⇑χ⁻¹) a * P a))
        = (m : ℂ)⁻¹ * (m * χ a) * P a := by rw [← mul_assoc (gaussSum χ ZMod.stdAddChar), hg]; ring
      _ = χ a * P a := by field_simp
  calc
    ∑ a : ZMod m, χ a * (2 * π * I) *
        cuspIntegral (fun z : ℍ ↦ f z * ((z : ℂ) - (a.val : ℂ) / m) ^ j)
          ∞ (((a.val : ℚ) / m : ℚ) : OnePoint ℚ)
        = -(2 * π * I) * ∑ a : ZMod m, χ a * P a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [cuspIntegral_symm, hP]
      ring
    _ = _ := by
      rw [hsum, pow_succ]
      field_simp

/-! ### The functional on the period symbol -/

section Symbol

open MvPolynomial

private lemma iterate_pderiv_monomial (c : ℂ) (l r d : ℕ) :
    (MvPolynomial.pderiv (1 : Fin 2))^[d]
        (C c * X 0 ^ l * X 1 ^ r : MvPolynomial (Fin 2) ℂ) =
      C (c * (r.descFactorial d : ℂ)) * X 0 ^ l * X 1 ^ (r - d) := by
  have hmon (c : ℂ) (r : ℕ) : (C c * X 0 ^ l * X 1 ^ r : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single 0 l + Finsupp.single 1 r) c := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial,
      monomial_mul_monomial, mul_one, mul_one]
  have hsub : (Finsupp.single (0 : Fin 2) l + Finsupp.single 1 r) - Finsupp.single 1 d =
      Finsupp.single 0 l + Finsupp.single 1 (r - d) := by
    ext i
    fin_cases i <;> simp
  rw [hmon, hmon, MvPolynomial.iterate_pderiv_monomial, hsub]
  simp

private lemma choose_mul_descFactorial {w j l : ℕ} (hj : j ≤ w) (hl : l ≤ j) :
    j ! * w.choose l * (w - l).descFactorial (w - j) = w ! * j.choose l := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (hl.trans hj)
  have h2 := Nat.choose_mul_factorial_mul_factorial hl
  have h3 := Nat.factorial_mul_descFactorial (n := w - l) (k := w - j) (by omega)
  rw [show w - l - (w - j) = j - l by omega, mul_comm] at h3
  have hpos : 0 < l ! * (j - l)! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc j ! * w.choose l * (w - l).descFactorial (w - j) * (l ! * (j - l)!)
      = j ! * (w.choose l * l ! * ((w - l).descFactorial (w - j) * (j - l)!)) := by ring
    _ = j ! * w ! := by rw [h3, h1]
    _ = w ! * j.choose l * (l ! * (j - l)!) := by rw [← h2]; ring

/-- The differential functional `λ_{j,x}(P) = (j!/w!) (∂_Y^{w-j} P)(1, -x)`, applied to the
period symbol of a cusp form, extracts the period of `f(z) (z - x)ʲ dz`. -/
theorem ModularSymbol.eval_iterate_pderiv_periodSymbol {w j : ℕ} (hk : k = w + 2)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (hj : j ≤ w) (x : ℂ) (a b : OnePoint ℚ) :
    (j ! / w ! : ℂ) *
        eval ![1, -x] ((MvPolynomial.pderiv (1 : Fin 2))^[w - j]
          ((ModularSymbol.periodSymbol (Gamma1 N) hk f).val (ModularSymbols.divisor ℤ a b) :
            MvPolynomial (Fin 2) ℂ)) =
      2 * π * I * cuspIntegral (fun z : ℍ ↦ f z * ((z : ℂ) - x) ^ j) a b := by
  have hexp := ModularSymbols.cuspIntegral_mul_sub_pow_of_le f hk hj x a b
  have hcoe : ((ModularSymbol.periodSymbol (Gamma1 N) hk f).val (ModularSymbols.divisor ℤ a b) :
      MvPolynomial (Fin 2) ℂ) = ModularSymbol.periodValue w f a b := by
    rw [ModularSymbol.coe_periodSymbol_apply]
    exact ModularSymbol.coe_rawPeriodSymbol_divisor (f := f) (hk := hk) a b
  rw [hcoe, ModularSymbol.periodValue_def,
    TauCeti.iterate_map_sum (MvPolynomial.pderiv (1 : Fin 2)) _ _ _]
  simp_rw [iterate_pderiv_monomial]
  simp only [map_sum, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_pow, mul_one]
  rw [hexp, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_subset (s₁ := Finset.range (j + 1)) (s₂ := Finset.range (w + 1))
    (Finset.range_subset_range.mpr (by omega))]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlj : l ≤ j := Finset.mem_range_succ_iff.mp hl
    rw [show w - l - (w - j) = j - l by omega]
    have hcoef : (j ! / w ! : ℂ) * ((w.choose l : ℂ) * ((w - l).descFactorial (w - j) : ℂ)) =
        (j.choose l : ℂ) := by
      have h := choose_mul_descFactorial hj hlj
      have hw : (w ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero w
      field_simp
      exact_mod_cast h
    rw [← hcoef]
    ring
  · intro l hl hnot
    have hlw : l ≤ w := Finset.mem_range_succ_iff.mp hl
    have hjl : j < l := by simp only [Finset.mem_range] at hnot; omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show w - l < w - j by omega)]

/-- **The twisted Mellin formula for the period symbol.** For a primitive Dirichlet character `χ`
modulo `m` and `j ≤ w`, applying `λ_{j,a/m}(P) = (j!/w!) (∂_Y^{w-j} P)(1, -a/m)` to
`ψ_f({a/m} - {∞})` and summing against `χ` gives
`τ(χ) · j! / (-2πi)ʲ · L(f ⊗ χ⁻¹, j + 1)`. -/
theorem ModularSymbol.sum_dirichletCharacter_mul_eval_iterate_pderiv_periodSymbol
    {w j : ℕ} (hk : k = w + 2) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hNL : N * m ∣ L) (hML : m * m ∣ L)
    (hj : j ≤ w) :
    ∑ a : ZMod m, χ a * ((j ! / w ! : ℂ) *
        eval ![1, -((a.val : ℂ) / m)] ((MvPolynomial.pderiv (1 : Fin 2))^[w - j]
          ((ModularSymbol.periodSymbol (Gamma1 N) hk f).val
            (ModularSymbols.divisor ℤ ∞ (((a.val : ℚ) / m : ℚ) : OnePoint ℚ)) :
              MvPolynomial (Fin 2) ℂ))) =
      gaussSum χ ZMod.stdAddChar * (j ! / (-2 * π * I) ^ j) *
        ModularForm.L (show 0 < k by omega) (CuspForm.twist (⇑χ⁻¹) hNL hML f) (j + 1) := by
  rw [← sum_dirichletCharacter_mul_cuspIntegral_eq_L (show 0 < k by omega) f hχ hNL hML j]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ModularSymbol.eval_iterate_pderiv_periodSymbol hk f hj]
  ring

end Symbol

end TauCeti

