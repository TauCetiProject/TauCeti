/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.ModularForms.LFunction
public import TauCeti.NumberTheory.LSeries.EntireExtension
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.LSeries.MeanSquare
import TauCeti.NumberTheory.LSeries.Positivity
import TauCeti.NumberTheory.LSeries.SumCoeff
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean

/-!
# Dirichlet series of modular forms

Mathlib's `Mathlib/NumberTheory/ModularForms/LFunction.lean` defines the completed
L-function `ModularForm.Λ` and the L-function `ModularForm.L` of a modular form for an
arithmetic level, with the Dirichlet-series identities `ModularForm.hasSum_L` and
`CuspForm.hasSum_L` on their convergence half-planes, and — for cusp forms — entire
continuation (`CuspForm.differentiable_L`). This file supplies the interface between that
API and Mathlib's `LSeries` of the `q`-expansion coefficients:

* abscissa-of-absolute-convergence bounds for the coefficient series, and
* the identification of `LSeries` of the coefficients with `ModularForm.L` on the
  convergence half-plane, in both the modular and the cuspidal ranges.

## Main results

* `ModularForm.abscissaOfAbsConv_qExpansion_coeff_eq_bot_of_weight_nonpos`: in weight `k ≤ 0`,
  all positive `q`-expansion coefficients vanish
  (`ModularForm.qExpansion_coeff_eq_zero_of_weight_nonpos`), so the abscissa of absolute
  convergence is `⊥`.
* `ModularForm.abscissaOfAbsConv_qExpansion_coeff_le`: for a modular form of weight
  `k`, the abscissa of absolute convergence of the coefficient series is at most
  `k + 1` (from `aₙ = O(nᵏ)`), with `ModularForm.LSeriesSummable_qExpansion_coeff` giving
  absolute convergence on `Re s > k + 1`.
* `CuspForm.abscissaOfAbsConv_qExpansion_coeff_le`: for a cusp form, at most `(k+1)/2`
  (from Mathlib's mean-square coefficient bound and Cauchy–Schwarz). In weight one this
  gives the bound `1`, which the pointwise estimate `aₙ = O(n^{k/2})` does not give.
  `CuspForm.LSeriesSummable_qExpansion_coeff` is the resulting absolute convergence on
  `Re s > (k+1)/2`.
* `CuspForm.summable_norm_sq_qExpansion_coeff_div_rpow`: the same mean-square bound gives
  convergence of the Rankin–Selberg series `∑ |a(n)|² / n^(k+s-1)` for `s > 1`, and
  `CuspForm.tsum_norm_sq_qExpansion_coeff_div_rpow_isBigO` the bound `O(1 / (s - 1))` for its sum
  as `s → 1⁺`.
* `ModularForm.LSeries_qExpansion_coeff_eq`, `CuspForm.LSeries_qExpansion_coeff_eq`:
  on the respective half-planes, `LSeries` of the coefficients is
  `(Γ.strictWidthInfty : ℂ) ^ (-s) * L hk f s` for Mathlib's `ModularForm.L`.
* `ModularForm.Λ_natCast_add_one`: `Λ(f, n + 1) = n! / (2π)ⁿ⁺¹ · L(f, n + 1)` at the positive
  integers, so that there `Λ` and `L` vanish together (`ModularForm.Λ_natCast_add_one_eq_zero_iff`).
* `CuspForm.hasEntireExtension_qExpansion_coeff`: the coefficient series of a cusp form
  has an entire extension.
* `CuspForm.L_ne_zero_of_qExpansion_coeff_ne_zero`: a nonzero coefficient makes
  the entire L-function nonzero.
* `CuspForm.eq_strictWidthInfty_cpow_mul_L`: uniqueness of the width-normalized entire
  continuation.

The non-cuspidal abscissa bound `k + 1` is weaker than Diamond–Shurman Prop. 5.9.1
(which gives convergence for `Re s > k`). On any level containing `Γ₁(N)`,
`TauCeti.ModularFormClass.abscissaOfAbsConv_qExpansion_coeff_le_of_Gamma1_le` sharpens it to `k`
in all weights (for the period-`1` `q`-expansion), via `aₙ = O(n^{k-1})` in weight `k ≥ 3`,
`aₙ = O(n^{1+ε})` in weight two, and the weight-one cusp–Eisenstein decomposition combined with
the cuspidal mean-square bound in weight one. The entire continuation of the cusp-form series is
`CuspForm.hasEntireExtension_qExpansion_coeff` below.

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/Modularforms/LFunction.lean`), rebuilt to consume Mathlib's
`ModularForm.L` rather than defining a parallel Dirichlet series.
The sharper cuspidal abscissa uses Mathlib's
`CuspFormClass.sum_range_norm_sq_qExpansion_coeff_isBigO`, followed by Cauchy–Schwarz
and Abel summation through `TauCeti.LSeries.abscissaOfAbsConv_le_of_sum_norm_sq_bigO`.

## References

* [DS] Diamond–Shurman, *A First Course in Modular Forms*, §5.9
* [Miy] Miyake, *Modular Forms*, Thm 4.5.16
* The AINTLIB `LeanModularForms` project,
  <https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>
  (`Modularforms/LFunction.lean`)
-/

public section

noncomputable section

open Filter LSeries Topology UpperHalfPlane

variable {k : ℤ} {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F ℍ ℂ] {s : ℂ}

/-- The `HasSum`-to-`LSeries` boundary shared by the identification theorems below:
plain Dirichlet sums at `s ≠ 0` converging to `v` identify `LSeries a s` with `v`. -/
private lemma LSeries_eq_of_hasSum {a : ℕ → ℂ} {v : ℂ} (hs0 : s ≠ 0)
    (h : HasSum (fun n : ℕ ↦ a n / (n : ℂ) ^ s) v) : LSeries a s = v := by
  rw [← funext (LSeries.term_of_ne_zero' hs0 a)] at h
  exact LSeriesHasSum.LSeries_eq h

namespace ModularForm

/-- Bundling a modular form preserves its weak functional-equation pair. -/
@[simp] theorem weakFEPair_modularForm [ModularFormClass F Γ k] (hk : 0 < k) (f : F) :
    weakFEPair hk (ModularFormClass.modularForm f) = weakFEPair hk f := by
  unfold weakFEPair
  simp only [coe_translate, ModularFormClass.coe_modularForm]

/-- Bundling a modular form preserves its completed L-function. -/
@[simp] theorem Λ_modularForm [ModularFormClass F Γ k] (hk : 0 < k) (f : F) :
    Λ hk (ModularFormClass.modularForm f) = Λ hk f :=
  congrArg WeakFEPair.Λ (weakFEPair_modularForm hk f)

/-- Bundling a modular form preserves its ordinary L-function at every argument. -/
@[simp] theorem L_modularForm [ModularFormClass F Γ k] (hk : 0 < k) (f : F) :
    L hk (ModularFormClass.modularForm f) = L hk f := by
  funext s
  by_cases hs : s = 0
  · subst s
    simp only [L_apply_zero, ModularFormClass.coe_modularForm]
  · rw [L_apply_of_ne_zero hk _ hs, L_apply_of_ne_zero hk _ hs, Λ_modularForm]

/-- In nonpositive weight `k ≤ 0`, the `q`-expansion coefficient L-series has abscissa of
absolute convergence `⊥`, for any width `h`. -/
theorem abscissaOfAbsConv_qExpansion_coeff_eq_bot_of_weight_nonpos (hk : k ≤ 0) {h : ℝ}
    [ModularFormClass F Γ k] (f : F) :
    abscissaOfAbsConv (fun n ↦ (qExpansion h f).coeff n) = ⊥ := by
  rw [LSeries.abscissaOfAbsConv_congr (g := 0) fun hn ↦
    qExpansion_coeff_eq_zero_of_weight_nonpos hk f hn]
  exact eq_bot_iff.mpr (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun _ _ ↦
    LSeriesSummable_zero)

/-- **Hecke's abscissa bound for modular forms**: the Dirichlet series of the `q`-expansion
coefficients converges absolutely for `Re s > k + 1` (from `aₙ = O(nᵏ)` for `k ≥ 0`; in negative
weight the form is zero). -/
theorem abscissaOfAbsConv_qExpansion_coeff_le [ModularFormClass F Γ k] (f : F) :
    abscissaOfAbsConv (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) ≤
      ((k : ℝ) : EReal) + 1 := by
  by_cases hk : 0 ≤ k
  · refine LSeries.abscissaOfAbsConv_le_of_isBigO_rpow ?_
    refine (ModularFormClass.qExpansion_isBigO hk f).congr' EventuallyEq.rfl
      (Eventually.of_forall fun n ↦ ?_)
    simp only [Real.rpow_intCast]
  · rw [abscissaOfAbsConv_qExpansion_coeff_eq_bot_of_weight_nonpos (le_of_not_ge hk) f]
    exact bot_le

/-- The Dirichlet series of the `q`-expansion coefficients of a modular form converges absolutely
on the half-plane `Re s > k + 1`. -/
theorem LSeriesSummable_qExpansion_coeff [ModularFormClass F Γ k] (f : F)
    (hs : (k : ℝ) + 1 < s.re) :
    LSeriesSummable (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((abscissaOfAbsConv_qExpansion_coeff_le f).trans_lt (mod_cast hs))

/-- On the half-plane `Re s > k + 1`, the Dirichlet series of the `q`-expansion
coefficients is Mathlib's `ModularForm.L`, up to the width factor. Not `@[simp]`: the
positivity witness `hk` occurs in the right-hand side `L hk f s`, so the rewrite cannot
fire from the left-hand side alone (simpNF rejects it). -/
theorem LSeries_qExpansion_coeff_eq (hk : 0 < k) [ModularFormClass F Γ k] (f : F)
    (hs : k + 1 < s.re) :
    LSeries (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s =
      (Γ.strictWidthInfty : ℂ) ^ (-s) * L hk f s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [Complex.zero_re] at hs
    have hk' : (0 : ℝ) ≤ (k : ℝ) := mod_cast hk.le
    linarith
  exact LSeries_eq_of_hasSum hs0 (hasSum_L hk f hs)

/-- At a positive integer `n + 1` the completed `L`-function of a modular form is
`Λ(f, n + 1) = n! / (2π)ⁿ⁺¹ · L(f, n + 1)`: the archimedean factor `Γ_ℂ(s) / 2 = (2π)⁻ˢ Γ(s)`
at `s = n + 1`. -/
theorem Λ_natCast_add_one (hk : 0 < k) [ModularFormClass F Γ k] (f : F) (n : ℕ) :
    Λ hk f (n + 1) = n.factorial / (2 * Real.pi) ^ (n + 1) * L hk f (n + 1) := by
  have h2π : (2 * Real.pi : ℂ) ^ (n + 1) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne')
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [L_apply_of_ne_zero hk f (by exact_mod_cast n.succ_ne_zero), Complex.Gammaℂ_natCast_add_one]
  field_simp

/-- At a positive integer the completed `L`-function of a modular form vanishes exactly when its
`L`-function does. -/
theorem Λ_natCast_add_one_eq_zero_iff (hk : 0 < k) [ModularFormClass F Γ k] (f : F) (n : ℕ) :
    Λ hk f (n + 1) = 0 ↔ L hk f (n + 1) = 0 := by
  rw [Λ_natCast_add_one, mul_eq_zero, or_iff_right]
  exact div_ne_zero (by exact_mod_cast n.factorial_ne_zero)
    (pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne'))

end ModularForm

namespace CuspForm

/-- **The mean-square abscissa bound for cusp forms**: the Dirichlet series of the
`q`-expansion coefficients converges absolutely for `Re s > (k+1)/2`. In particular its
abscissa is at most one in weight one. -/
theorem abscissaOfAbsConv_qExpansion_coeff_le [CuspFormClass F Γ k] (f : F) :
    abscissaOfAbsConv (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) ≤
      ((((k : ℝ) + 1) / 2 : ℝ) : EReal) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    have hO : (fun n ↦ ∑ j ∈ Finset.Icc 1 n,
        ‖(qExpansion Γ.strictWidthInfty f).coeff j‖ ^ 2) =O[atTop]
        fun n ↦ (n : ℝ) ^ (k : ℝ) :=
      TauCeti.isBigO_sum_Icc_of_sum_range (fun _ ↦ sq_nonneg _)
        (by simpa only [Real.rpow_natCast] using
          CuspFormClass.sum_range_norm_sq_qExpansion_coeff_isBigO f)
    simpa only [Int.cast_natCast] using
      TauCeti.LSeries.abscissaOfAbsConv_le_of_sum_norm_sq_bigO hO
        (le_trans (by norm_num) (Nat.cast_nonneg k))
  · refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y _ ↦ ?_
    rw [qExpansion_eq_zero_of_weight_nonpos (le_of_lt (lt_of_not_ge hk)) f]
    simp only [map_zero]
    exact LSeriesSummable_zero

/-- The Dirichlet series of the `q`-expansion coefficients of a cusp form converges absolutely
on the half-plane `Re s > (k+1)/2`. -/
theorem LSeriesSummable_qExpansion_coeff [CuspFormClass F Γ k] (f : F)
    (hs : ((k : ℝ) + 1) / 2 < s.re) :
    LSeriesSummable (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((abscissaOfAbsConv_qExpansion_coeff_le f).trans_lt (mod_cast hs))

/-- The mean-square bound `∑_{1 ≤ n ≤ M} |a(n)|² = O(M ^ k)`, for the `q`-expansion of any
period. -/
private theorem sum_Icc_norm_sq_qExpansion_coeff_isBigO {k : ℕ} [CuspFormClass F Γ (k : ℤ)] (f : F)
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    (fun n ↦ ∑ j ∈ Finset.Icc 1 n, ‖(qExpansion h f).coeff j‖ ^ 2) =O[atTop]
      fun n ↦ (n : ℝ) ^ (k : ℝ) := by
  obtain ⟨C, hC⟩ :=
    CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods f hh hΓ
  exact TauCeti.isBigO_sum_Icc_of_sum_range (fun _ ↦ sq_nonneg _)
    (Asymptotics.isBigO_of_le' (c := C) _ fun M ↦ by
      simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ k)] using hC M)

/-- For `σ ≠ 0` the terms `|b(n)|² / n ^ σ` are the norms of the terms of an `L`-series. -/
private theorem norm_term_norm_sq (b : ℕ → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (n : ℕ) :
    ‖LSeries.term (fun n ↦ ((‖b n‖ ^ 2 : ℝ) : ℂ)) σ n‖ = ‖b n‖ ^ 2 / (n : ℝ) ^ σ := by
  rw [norm_term_eq, Complex.ofReal_re]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hσ]
  · simp [hn]

/-- **Convergence of the Rankin–Selberg series.** For a cusp form `f` of weight `k`, a strict
period `h` of its arithmetic level and real `s > 1`, the series `∑ |a(n)|² / n^(k+s-1)` of its
squared `q`-expansion coefficients converges. This follows from the mean-square bound
`∑_{n < M} |a(n)|² = O(M^k)` by partial summation; the pointwise Hecke bound
`a(n) = O(n^(k/2))` only gives convergence for `s > 2`. -/
theorem summable_norm_sq_qExpansion_coeff_div_rpow [CuspFormClass F Γ k] (f : F) {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ ↦ ‖(qExpansion h f).coeff n‖ ^ 2 / (n : ℝ) ^ (k + s - 1) := by
  rcases le_or_gt k 0 with hk | hk
  · simp [qExpansion_eq_zero_of_weight_nonpos hk f]
  lift k to ℕ using hk.le
  have hσ : (((k : ℤ) : ℝ) + s - 1) ≠ 0 := by
    have := Nat.cast_nonneg (α := ℝ) k
    push_cast
    linarith
  have hL := LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (s := (((k : ℤ) : ℝ) + s - 1 : ℝ)) (sum_Icc_norm_sq_qExpansion_coeff_isBigO f hh hΓ)
    (fun _ ↦ sq_nonneg _) (Nat.cast_nonneg k) (by simp; linarith)
  exact (summable_norm_iff.mpr hL).congr (norm_term_norm_sq _ hσ)

/-- **The Rankin–Selberg series has at most a simple pole at `s = 1`.** For a cusp form `f` of
weight `k` and a strict period `h` of its arithmetic level, `∑ |a(n)|² / n^(k+s-1)` is
`O(1 / (s - 1))` as `s → 1⁺`. Like the convergence, this follows from the mean-square bound. -/
theorem tsum_norm_sq_qExpansion_coeff_div_rpow_isBigO [CuspFormClass F Γ k] (f : F) {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    (fun s : ℝ ↦ ∑' n : ℕ, ‖(qExpansion h f).coeff n‖ ^ 2 / (n : ℝ) ^ (k + s - 1)) =O[𝓝[>] 1]
      fun s ↦ (s - 1)⁻¹ := by
  rcases le_or_gt k 0 with hk | hk
  · simpa [qExpansion_eq_zero_of_weight_nonpos hk f] using Asymptotics.isBigO_zero _ _
  lift k to ℕ using hk.le
  have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set a : ℕ → ℂ := fun n ↦ ((‖(qExpansion h f).coeff n‖ ^ 2 : ℝ) : ℂ)
  have hO : (fun n ↦ ∑ j ∈ Finset.Icc 1 n, ‖a j‖) =O[atTop] fun n ↦ (n : ℝ) ^ (k : ℝ) :=
    (sum_Icc_norm_sq_qExpansion_coeff_isBigO f hh hΓ).congr_left fun n ↦ by simp [a]
  obtain ⟨C, hC⟩ := TauCeti.LSeries.exists_norm_mul_integral_le_of_isBigO a <|
    .trans (.of_norm_le fun n ↦ norm_sum_le _ _) hO
  refine Asymptotics.IsBigO.of_bound (|C| * (k + 1)) ?_
  filter_upwards [Ioo_mem_nhdsGT (one_lt_two (α := ℝ))] with s hs
  have hs₁ : 0 < s - 1 := sub_pos.mpr hs.1
  have hσ : 0 < ((k : ℤ) : ℝ) + s - 1 := by
    push_cast
    linarith
  have hre : (k : ℝ) < (((k : ℤ) : ℝ) + s - 1 : ℝ) := by simp; linarith [hs.1]
  have hle := hC (((k : ℤ) : ℝ) + s - 1 : ℝ) hre
  rw [← LSeries_eq_mul_integral' a hk₀ hre hO,
    TauCeti.LSeries.LSeries_eq_ofReal_tsum_norm_of_nonneg
      (fun _ ↦ Complex.zero_le_real.mpr (sq_nonneg _)), Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hσ.le, Complex.ofReal_re] at hle
  simp only [norm_term_norm_sq _ hσ.ne'] at hle
  refine hle.trans ?_
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hs₁.le), div_eq_mul_inv]
  have hden : ((k : ℤ) : ℝ) + s - 1 - k = s - 1 := by
    push_cast
    ring
  rw [hden]
  gcongr
  · exact le_abs_self C
  · push_cast
    linarith [hs.2]

/-- On the half-plane `Re s > k/2 + 1`, the Dirichlet series of the `q`-expansion
coefficients of a cusp form is Mathlib's `ModularForm.L`, up to the width factor.
Not `@[simp]`: as with the modular-form version, `hk` occurs in the right-hand side. -/
theorem LSeries_qExpansion_coeff_eq (hk : 0 < k) [CuspFormClass F Γ k] (f : F)
    (hs : k / 2 + 1 < s.re) :
    LSeries (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s =
      (Γ.strictWidthInfty : ℂ) ^ (-s) * ModularForm.L hk f s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [Complex.zero_re] at hs
    have hk' : (0 : ℝ) < (k : ℝ) := mod_cast hk
    linarith
  exact LSeries_eq_of_hasSum hs0 (hasSum_L hk f hs)

/-- **Entire continuation of the L-series of a cusp form**: the Dirichlet series of the
`q`-expansion coefficients of a cusp form has an entire extension, namely
`s ↦ (Γ.strictWidthInfty : ℂ) ^ (-s) * L hk f s` in positive weight (in nonpositive weight the
form is zero). -/
theorem hasEntireExtension_qExpansion_coeff [CuspFormClass F Γ k] (f : F) :
    LSeries.HasEntireExtension (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) := by
  rcases lt_or_ge 0 k with hk | hk
  · refine LSeries.HasEntireExtension.of_extension_of_eq_on_lt_re (c := (k : ℝ) / 2 + 1)
      ?_ ?_ (fun {s} hs ↦ (LSeries_qExpansion_coeff_eq hk f hs).symm)
    · refine (abscissaOfAbsConv_qExpansion_coeff_le f).trans_lt ?_
      exact EReal.coe_lt_top _
    · exact (Differentiable.const_cpow differentiable_neg
        (Or.inl (Complex.ofReal_ne_zero.mpr Γ.strictWidthInfty_pos.ne'))).mul
        (differentiable_L hk f)
  · refine LSeries.hasEntireExtension_of_support_finite ?_
    rw [qExpansion_eq_zero_of_weight_nonpos hk f]
    simp

/-- The entire L-function of a positive-weight cusp form is nonzero if one of its
coefficients is nonzero (the constant coefficient is always zero). This ensures that its
analytic order is finite. -/
theorem L_ne_zero_of_qExpansion_coeff_ne_zero [CuspFormClass F Γ k] (f : F) (hk : 0 < k)
    {n : ℕ} (hcoeff : (qExpansion Γ.strictWidthInfty f).coeff n ≠ 0) :
    ModularForm.L hk f ≠ 0 := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact hcoeff (CuspFormClass.qExpansion_coeff_zero f Γ.strictWidthInfty_pos
      Γ.strictWidthInfty_mem_strictPeriods)
  intro hL
  have hzero :
      (fun x : ℝ ↦ LSeries (fun m ↦ (qExpansion Γ.strictWidthInfty f).coeff m) x)
        =ᶠ[atTop] 0 := by
    filter_upwards [eventually_ge_atTop ((k : ℝ) / 2 + 2)] with x hx
    have hs : (k : ℝ) / 2 + 1 < x := by linarith
    simpa [hL] using CuspForm.LSeries_qExpansion_coeff_eq hk f hs
  rcases LSeries_eventually_eq_zero_iff'.mp hzero with hzero | habscissa
  · exact hcoeff (hzero n hn)
  · have hfinite := (CuspForm.hasEntireExtension_qExpansion_coeff f).abscissa_lt_top
    rw [habscissa] at hfinite
    exact (lt_irrefl ⊤ hfinite).elim

/-- A positive-weight cusp form with a nonzero coefficient has finite analytic
order at every point. -/
theorem analyticOrderAt_L_ne_top_of_qExpansion_coeff_ne_zero [CuspFormClass F Γ k] (f : F)
    (hk : 0 < k) (s : ℂ) {n : ℕ}
    (hcoeff : (qExpansion Γ.strictWidthInfty f).coeff n ≠ 0) :
    analyticOrderAt (ModularForm.L hk f) s ≠ ⊤ := by
  intro htop
  apply L_ne_zero_of_qExpansion_coeff_ne_zero f hk hcoeff
  exact (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s fun _ ↦
    (CuspForm.differentiable_L hk f).analyticAt _).mp htop

/-- Any entire function agreeing with the coefficient Dirichlet series of a positive-weight
cusp form on its convergence half-plane is the width-normalized entire L-function. -/
theorem eq_strictWidthInfty_cpow_mul_L [CuspFormClass F Γ k] (f : F) (hk : 0 < k)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGL : ∀ {s : ℂ}, (k : ℝ) / 2 + 1 < s.re →
      G s = LSeries (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s) :
    G = fun s ↦ (Γ.strictWidthInfty : ℂ) ^ (-s) * ModularForm.L hk f s := by
  exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      ((Differentiable.const_cpow differentiable_neg
        (Or.inl (Complex.ofReal_ne_zero.mpr Γ.strictWidthInfty_pos.ne'))).mul
        (CuspForm.differentiable_L hk f))) (by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{s : ℂ | (k : ℝ) / 2 + 1 < s.re}, ?_, ?_⟩
      · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
          simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
          linarith : (((k : ℝ) / 2 + 2 : ℝ) : ℂ) ∈
            {s : ℂ | (k : ℝ) / 2 + 1 < s.re})
      · intro s hs
        exact (hGL hs).trans (CuspForm.LSeries_qExpansion_coeff_eq hk f hs))

end CuspForm
