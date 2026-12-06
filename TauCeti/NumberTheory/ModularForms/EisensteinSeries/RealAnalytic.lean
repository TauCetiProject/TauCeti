/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Basic
public import TauCeti.NumberTheory.ModularForms.DedekindEta.LimitFormula
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Modular
import TauCeti.Data.Int.GCD
import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient
import TauCeti.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.NumberTheory.LSeries.Moebius
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.Modular.Stabilizer
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index

/-!
# Real-analytic Eisenstein series on `ℍ` for `Γ₀(N)`

For `N : ℕ`, `z ∈ ℍ`, and `s > 1`, the **real-analytic Eisenstein series at `∞` for `Γ₀(N)`** is
$$E_N(z, s) = \sum_{\gamma \in \Gamma_\infty \backslash \overline{\Gamma}_0(N)}
  (\operatorname{Im}(\gamma z))^s,$$
where `\overline{\Gamma}_0(N) = Gamma0Projective N` is the image of `Γ₀(N)` in `PSL(2, ℤ)` and
`Γ_∞ = ⟨T⟩` is the projective stabilizer of `∞`.

By the 2-to-1 bijection between `Γ_∞ \ \overline{\Gamma}_0(N)` and primitive pairs `(c, d) ∈ ℤ²`
with `N ∣ c`, followed by Möbius inversion on `gcd(d, N) = 1`, we express `E_N(z, s)` via rescaled
values of `UpperHalfPlane.epsteinZeta` from `DedekindEta/LimitFormula.lean`:
$$2 \zeta(2 s) \left(\sum_{r \mid N} \mu(r) r^{-2 s}\right) E_N(z, s)
  = \sum_{r \mid N} \mu(r) (N r)^{-s} Z\!\left(\frac{N}{r} z,\, s\right).$$
Letting `s → 1⁺` and using Dedekind's index formula yields
`lim_{s → 1⁺} (s - 1) E_N(z, s) = 3 / (π [SL₂(ℤ) : Γ₀(N)])`.

## Main definitions

* `TauCeti.EisensteinSeries.realAnalyticEisensteinSummand`: the summand `q ↦ (Im (q⁻¹ • z)) ^ s`.
* `TauCeti.EisensteinSeries.realAnalyticEisenstein`: the Eisenstein series `E_N(z, s)`.

## Main results

* `TauCeti.EisensteinSeries.realAnalyticEisenstein_smul`: `Γ₀(N)`-invariance of `E_N(·, s)`.
* `TauCeti.EisensteinSeries.realAnalyticEisenstein_le_realAnalyticEisenstein_one` and
  `TauCeti.EisensteinSeries.realAnalyticEisenstein_one_le_epsteinZeta`:
  `0 ≤ E_N(z, s) ≤ E_1(z, s) ≤ Z(z, s)`.
* `TauCeti.EisensteinSeries.tendsto_sub_one_mul_realAnalyticEisenstein`:
  `lim_{s → 1⁺} (s - 1) E_N(z, s) = 3 / (π * [SL₂(ℤ) : Γ₀(N)])`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms* (2002), Chapter 3.
* D. Bump, *Automorphic Forms and Representations* (1997), §1.6.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Real Complex UpperHalfPlane ModularGroup
open Matrix.SpecialLinearGroup ArithmeticFunction TauCeti.CongruenceSubgroup
open scoped MatrixGroups ArithmeticFunction.Moebius

namespace TauCeti.EisensteinSeries

/-! ### The projective parabolic subgroup `⟨T⟩` and `realAnalyticEisenstein` -/

/-- The summand `q ↦ (Im (q⁻¹ • z)) ^ s` of the level-`N` real-analytic Eisenstein series,
canonically descended to `Gamma0Projective N ⧸ ⟨T⟩`. -/
def realAnalyticEisensteinSummand (N : ℕ) (z : ℍ) (s : ℝ) :
    Gamma0Projective N ⧸ (Subgroup.zpowers (T : PSL(2, ℤ))).subgroupOf (Gamma0Projective N) → ℝ :=
  Quotient.lift (fun g : Gamma0Projective N ↦ (((g : PSL(2, ℤ))⁻¹ • z).im) ^ s)
    fun g₁ g₂ hrel ↦ by
      obtain ⟨n, hn⟩ := (Subgroup.zpowers (T : PSL(2, ℤ))).inv_mem
        (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel))
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hn
      rw [show (g₂ : PSL(2, ℤ))⁻¹ =
          ((g₁ : PSL(2, ℤ))⁻¹ * (g₂ : PSL(2, ℤ)))⁻¹ * (g₁ : PSL(2, ℤ))⁻¹ by group,
        mul_smul, ← hn, ModularGroup.coe_T_zpow_smul, vadd_im]

/-- Evaluation of `realAnalyticEisensteinSummand` on a coset representative `QuotientGroup.mk g`. -/
@[simp]
theorem realAnalyticEisensteinSummand_mk (N : ℕ) (z : ℍ) (s : ℝ) (g : Gamma0Projective N) :
    realAnalyticEisensteinSummand N z s (QuotientGroup.mk g) =
      (((g : PSL(2, ℤ))⁻¹ • z).im) ^ s := (rfl)

/-- Evaluation of `realAnalyticEisensteinSummand` on a coset `q` via `Quotient.out q`. -/
theorem realAnalyticEisensteinSummand_eq_out (N : ℕ) (z : ℍ) (s : ℝ)
    (q : Gamma0Projective N ⧸ (Subgroup.zpowers (T : PSL(2, ℤ))).subgroupOf (Gamma0Projective N)) :
    realAnalyticEisensteinSummand N z s q =
      ((((q.out : Gamma0Projective N) : PSL(2, ℤ))⁻¹ • z).im) ^ s := by
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

/-- Every summand of the real-analytic Eisenstein series is nonnegative. -/
theorem realAnalyticEisensteinSummand_nonneg (N : ℕ) (z : ℍ) (s : ℝ)
    (q : Gamma0Projective N ⧸ (Subgroup.zpowers (T : PSL(2, ℤ))).subgroupOf (Gamma0Projective N)) :
    0 ≤ realAnalyticEisensteinSummand N z s q := by
  rw [realAnalyticEisensteinSummand_eq_out]
  exact rpow_nonneg (UpperHalfPlane.im_pos _).le s

/-- **The real-analytic Eisenstein series at the cusp `∞` for `Γ₀(N)`**:
`E_N(z, s) = ∑' q ∈ Γ₀(N) ⧸ Γ_∞, (Im (q⁻¹ • z)) ^ s`. -/
def realAnalyticEisenstein (N : ℕ) (z : ℍ) (s : ℝ) : ℝ :=
  ∑' q, realAnalyticEisensteinSummand N z s q

/-- Unfolding of `realAnalyticEisenstein` as a `tsum` over `Gamma0Projective N ⧸ ⟨T⟩`. -/
theorem realAnalyticEisenstein_def (N : ℕ) (z : ℍ) (s : ℝ) :
    realAnalyticEisenstein N z s = ∑' q, realAnalyticEisensteinSummand N z s q := (rfl)

/-- The real-analytic Eisenstein series is nonnegative. -/
theorem realAnalyticEisenstein_nonneg (N : ℕ) (z : ℍ) (s : ℝ) :
    0 ≤ realAnalyticEisenstein N z s :=
  tsum_nonneg (realAnalyticEisensteinSummand_nonneg N z s)

/-- **`Γ₀(N)`-invariance of `realAnalyticEisenstein N`**. -/
theorem realAnalyticEisenstein_smul (N : ℕ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) (s : ℝ) :
    realAnalyticEisenstein N (γ • z) s = realAnalyticEisenstein N z s := by
  let g₀ : Gamma0Projective N := ⟨(γ : PSL(2, ℤ)), (mem_Gamma0Projective_mk N γ).mpr hγ⟩
  rw [realAnalyticEisenstein, realAnalyticEisenstein, ← (MulAction.toPerm g₀).tsum_eq]
  refine tsum_congr fun q ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H g =>
    simp only [MulAction.toPerm_apply, MulAction.Quotient.smul_mk, smul_eq_mul]
    simp only [realAnalyticEisensteinSummand_mk, Subgroup.coe_mul, mul_inv_rev, mul_smul, g₀]
    rw [← UpperHalfPlane.pslMk_smul, inv_smul_smul]

/-- Each summand `z ↦ realAnalyticEisensteinSummand N z s q` is continuous on `ℍ`. -/
theorem continuous_realAnalyticEisensteinSummand (N : ℕ) (s : ℝ)
    (q : Gamma0Projective N ⧸ (Subgroup.zpowers (T : PSL(2, ℤ))).subgroupOf (Gamma0Projective N)) :
    Continuous fun z : ℍ ↦ realAnalyticEisensteinSummand N z s q := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    simp only [realAnalyticEisensteinSummand_mk]
    obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (g : PSL(2, ℤ))⁻¹
    rw [← hγ]
    exact (UpperHalfPlane.continuous_im.comp (continuous_const_smul γ)).rpow
      continuous_const fun z ↦ Or.inl (UpperHalfPlane.im_pos _).ne'

/-- Measurability of `z ↦ realAnalyticEisenstein N z s` on `ℍ`. -/
theorem measurable_realAnalyticEisenstein (N : ℕ) (s : ℝ) :
    Measurable fun z : ℍ ↦ realAnalyticEisenstein N z s :=
  Measurable.tsum fun q ↦ (continuous_realAnalyticEisensteinSummand N s q).measurable

/-! ### Bijection with coprime bottom rows and Möbius inversion -/

private abbrev G0Quot (N : ℕ) :=
  Gamma0Projective N ⧸ (Subgroup.zpowers (T : PSL(2, ℤ))).subgroupOf (Gamma0Projective N)

private abbrev CoprimeBottomRow (N : ℕ) := {p : ℤ × ℤ // (N : ℤ) ∣ p.1 ∧ IsCoprime p.1 p.2}

private abbrev epTerm (z : ℍ) (s : ℝ) (p : ℤ × ℤ) : ℝ :=
  z.im ^ s / ‖(p.1 : ℂ) * z + p.2‖ ^ (2 * s)

private abbrev moebSum (N : ℕ) (a : ℝ) : ℝ :=
  ∑ r ∈ N.divisors, (μ r : ℝ) * (r : ℝ) ^ a

private abbrev sgn (b : Bool) : ℤ := if b then -1 else 1

private theorem eq_of_sgn_mul_eq {b c : Bool} {u v : ℤ} (hne : (u, v) ≠ 0)
    (hu : sgn b * u = sgn c * u) (hv : sgn b * v = sgn c * v) : b = c := by
  by_contra hbc
  have hsign : sgn b ≠ sgn c := by cases b <;> cases c <;> simp_all [sgn]
  exact hne (Prod.ext ((mul_eq_mul_right_iff.mp hu).resolve_left hsign)
    ((mul_eq_mul_right_iff.mp hv).resolve_left hsign))

private theorem coprimeBottomRow_ne_zero {N : ℕ} (p : CoprimeBottomRow N) : p.val ≠ 0 := fun h ↦
  not_isUnit_zero (isCoprime_zero_left.mp (h ▸ p.property.2))

private def gamma0CosetRep (N : ℕ) (q : G0Quot N) : SL(2, ℤ) :=
  (((q.out : Gamma0Projective N) : PSL(2, ℤ))⁻¹).out

private theorem gamma0CosetRep_mk (N : ℕ) (q : G0Quot N) :
    (gamma0CosetRep N q : PSL(2, ℤ)) = ((q.out : Gamma0Projective N) : PSL(2, ℤ))⁻¹ :=
  QuotientGroup.out_eq' _

private theorem gamma0CosetRep_mem (N : ℕ) (q : G0Quot N) :
    gamma0CosetRep N q ∈ CongruenceSubgroup.Gamma0 N := by
  apply (mem_Gamma0Projective_mk N _).mp
  rw [gamma0CosetRep_mk]
  exact (Gamma0Projective N).inv_mem q.out.property

private def boolProdQuotToBottomRow (N : ℕ) (x : Bool × G0Quot N) : CoprimeBottomRow N :=
  ⟨(sgn x.1 * gamma0CosetRep N x.2 1 0, sgn x.1 * gamma0CosetRep N x.2 1 1), by
    have hc := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp (gamma0CosetRep_mem N x.2)
    have hcop := ModularGroup.bottom_row_coprime (gamma0CosetRep N x.2)
    refine ⟨dvd_mul_of_dvd_right hc _, ?_⟩
    cases x.1 <;> simp [sgn, hcop, IsCoprime.neg_left_iff, IsCoprime.neg_right_iff]⟩

private def boolProdQuotEquivCoprimeBottomRow (N : ℕ) :
    Bool × G0Quot N ≃ CoprimeBottomRow N := by
  refine Equiv.ofBijective (boolProdQuotToBottomRow N) ⟨?_, ?_⟩
  · rintro ⟨b₁, q₁⟩ ⟨b₂, q₂⟩ heq
    set γ₁ := gamma0CosetRep N q₁; set γ₂ := gamma0CosetRep N q₂
    have hpair := Prod.mk.inj (congrArg Subtype.val heq)
    dsimp only [boolProdQuotToBottomRow] at hpair
    have hmul : γ₁ 1 0 * γ₂ 1 1 - γ₁ 1 1 * γ₂ 1 0 = 0 := by
      have hs1 : sgn b₁ ≠ 0 := by cases b₁ <;> decide
      have h0 : sgn b₁ * (γ₁ 1 0 * γ₂ 1 1 - γ₁ 1 1 * γ₂ 1 0) = 0 := by
        linear_combination γ₂ 1 1 * hpair.1 - γ₂ 1 0 * hpair.2
      exact (mul_eq_zero.mp h0).resolve_left hs1
    have hc0 : (γ₁ * γ₂⁻¹) 1 0 = 0 := by rw [mul_inv_apply_one_zero, hmul]
    have hq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      have h := ModularGroup.coe_mem_zpowers_T_of_apply_one_zero_eq_zero hc0
      rwa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, gamma0CosetRep_mk,
        gamma0CosetRep_mk, inv_inv] at h
    subst hq
    have hne : (gamma0CosetRep N q₁ 1 0, gamma0CosetRep N q₁ 1 1) ≠ 0 :=
      coprimeBottomRow_ne_zero (N := N) ⟨(gamma0CosetRep N q₁ 1 0, gamma0CosetRep N q₁ 1 1),
        CongruenceSubgroup.mem_Gamma0_iff_dvd.mp (gamma0CosetRep_mem N q₁),
        ModularGroup.bottom_row_coprime _⟩
    exact Prod.ext (eq_of_sgn_mul_eq hne hpair.1 hpair.2) rfl
  · intro p
    obtain ⟨a, b, hab⟩ := p.property.2
    let γ : SL(2, ℤ) := ⟨!![b, -a; p.val.1, p.val.2], by rw [Matrix.det_fin_two_of]; linarith⟩
    let q : G0Quot N := QuotientGroup.mk ⟨(γ : PSL(2, ℤ))⁻¹, (Gamma0Projective N).inv_mem
      ((mem_Gamma0Projective_mk N γ).mpr (CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr p.property.1))⟩
    have hc0 : (gamma0CosetRep N q * γ⁻¹) 1 0 = 0 := by
      apply ModularGroup.apply_one_zero_eq_zero_of_coe_mem_zpowers_T
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, gamma0CosetRep_mk]
      exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (Quotient.out_eq q))
    have hmul : gamma0CosetRep N q 1 0 * p.val.2 = gamma0CosetRep N q 1 1 * p.val.1 := by
      exact sub_eq_zero.mp ((mul_inv_apply_one_zero _ _).symm.trans hc0)
    rcases Int.eq_or_eq_neg_of_isCoprime_mul_eq
      (ModularGroup.bottom_row_coprime (gamma0CosetRep N q))
      p.property.2 hmul with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact ⟨(false, q), Subtype.ext (Prod.ext (by simp [boolProdQuotToBottomRow, sgn, hc])
        (by simp [boolProdQuotToBottomRow, sgn, hd]))⟩
    · exact ⟨(true, q), Subtype.ext (Prod.ext (by simp [boolProdQuotToBottomRow, sgn, hc])
        (by simp [boolProdQuotToBottomRow, sgn, hd]))⟩

@[simp] private theorem boolProdQuotEquivCoprimeBottomRow_apply (N : ℕ) (x : Bool × G0Quot N) :
    boolProdQuotEquivCoprimeBottomRow N x = boolProdQuotToBottomRow N x := rfl

private theorem im_smul_rpow_eq_div_norm_rpow (γ : SL(2, ℤ)) (z : ℍ) (s : ℝ) :
    (γ • z).im ^ s = z.im ^ s / ‖(γ 1 0 : ℂ) * z + γ 1 1‖ ^ (2 * s) := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, ← Complex.sq_norm,
    im_div_norm_sq_rpow, neg_mul, rpow_neg (norm_nonneg _), div_eq_mul_inv]

private theorem realAnalyticEisensteinSummand_eq_coprimeBottomRow (N : ℕ) (z : ℍ) (s : ℝ)
    (b : Bool) (q : G0Quot N) :
    epTerm z s (boolProdQuotEquivCoprimeBottomRow N (b, q)).val =
      realAnalyticEisensteinSummand N z s q := by
  set γ : SL(2, ℤ) := gamma0CosetRep N q
  have hrow : (((boolProdQuotEquivCoprimeBottomRow N (b, q)).val.1 : ℂ) * z +
      (boolProdQuotEquivCoprimeBottomRow N (b, q)).val.2) =
      (sgn b : ℂ) * ((γ 1 0 : ℂ) * z + γ 1 1) := by
    simp only [boolProdQuotEquivCoprimeBottomRow_apply]
    cases b <;> simp [boolProdQuotToBottomRow, sgn, γ]
    ring
  rw [epTerm, hrow, norm_mul, show ‖(sgn b : ℂ)‖ = 1 by cases b <;> simp [sgn], one_mul,
    realAnalyticEisensteinSummand_eq_out, ← gamma0CosetRep_mk N q, UpperHalfPlane.pslMk_smul,
    im_smul_rpow_eq_div_norm_rpow]

private theorem summable_coprimeBottomRow (N : ℕ) (z : ℍ) {s : ℝ} (hs : 1 < s) :
    Summable fun p : CoprimeBottomRow N ↦ epTerm z s p.val :=
  ((z.hasSum_epsteinZeta_div hs).summable.subtype _).congr fun p ↦ by
    simp [coprimeBottomRow_ne_zero p]

/-- Summability of the real-analytic Eisenstein series summand for `s > 1`. -/
theorem summable_realAnalyticEisensteinSummand (N : ℕ) (z : ℍ) {s : ℝ} (hs : 1 < s) :
    Summable (realAnalyticEisensteinSummand N z s) :=
  (((boolProdQuotEquivCoprimeBottomRow N).summable_iff.mpr
    (summable_coprimeBottomRow N z hs)).prod_factor false).congr fun q ↦
      realAnalyticEisensteinSummand_eq_coprimeBottomRow N z s false q

private theorem two_mul_realAnalyticEisenstein_eq_tsum_coprime (N : ℕ) (z : ℍ) {s : ℝ}
    (hs : 1 < s) :
    2 * realAnalyticEisenstein N z s = ∑' p : CoprimeBottomRow N, epTerm z s p.val := by
  have hval := fun b q ↦ realAnalyticEisensteinSummand_eq_coprimeBottomRow N z s b q
  have hprod : Summable fun c : Bool × G0Quot N ↦
      epTerm z s (boolProdQuotEquivCoprimeBottomRow N c).val :=
    (boolProdQuotEquivCoprimeBottomRow N).summable_iff.mpr (summable_coprimeBottomRow N z hs)
  have hsum := summable_realAnalyticEisensteinSummand N z hs
  rw [← (boolProdQuotEquivCoprimeBottomRow N).tsum_eq,
    hprod.tsum_prod' fun b ↦ hsum.congr fun q ↦ (hval b q).symm]
  simp_rw [hval, tsum_bool, ← two_mul, realAnalyticEisenstein]

/-- **Comparison across levels**: `E_N(z, s) ≤ E_1(z, s)` for all `N` and `s > 1`. -/
theorem realAnalyticEisenstein_le_realAnalyticEisenstein_one (N : ℕ) (z : ℍ) {s : ℝ} (hs : 1 < s) :
    realAnalyticEisenstein N z s ≤ realAnalyticEisenstein 1 z s := by
  have h2 : 2 * realAnalyticEisenstein N z s ≤ 2 * realAnalyticEisenstein 1 z s := by
    rw [two_mul_realAnalyticEisenstein_eq_tsum_coprime N z hs,
      two_mul_realAnalyticEisenstein_eq_tsum_coprime 1 z hs]
    exact (summable_coprimeBottomRow N z hs).tsum_le_tsum_of_inj
      (fun p : CoprimeBottomRow N ↦ (⟨p.val, ⟨one_dvd _, p.property.2⟩⟩ : CoprimeBottomRow 1))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) (summable_coprimeBottomRow 1 z hs)
  linarith

/-- **Comparison with Epstein zeta**: `E_1(z, s) ≤ Z(z, s)` for all `z ∈ ℍ` and `s > 1`. -/
theorem realAnalyticEisenstein_one_le_epsteinZeta (z : ℍ) {s : ℝ} (hs : 1 < s) :
    realAnalyticEisenstein 1 z s ≤ epsteinZeta z s := by
  have h2 : 2 * realAnalyticEisenstein 1 z s ≤ epsteinZeta z s := by
    rw [two_mul_realAnalyticEisenstein_eq_tsum_coprime 1 z hs,
      ← (z.hasSum_epsteinZeta_div hs).tsum_eq]
    exact (summable_coprimeBottomRow 1 z hs).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ ↦ by split_ifs <;> positivity) (fun p ↦ by simp [coprimeBottomRow_ne_zero p])
      ((z.hasSum_epsteinZeta_div hs).summable)
  linarith [realAnalyticEisenstein_nonneg 1 z s]

private def divisorRatio {N : ℕ} (r : N.divisors) : {x : ℝ // 0 < x} :=
  ⟨((N / r.val : ℕ) : ℝ), Nat.cast_pos.mpr <| Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors r.property))
      (Nat.dvd_of_mem_divisors r.property)) (Nat.pos_of_mem_divisors r.property)⟩

private def coprimeMulEquivBottomRow (N : ℕ) :
    {m : ℕ // 0 < m ∧ m.Coprime N} × CoprimeBottomRow N ≃
      {p : ℤ × ℤ // p ≠ 0 ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime (N : ℤ) p.2} where
  toFun x := ⟨((x.1.val : ℤ) * x.2.val.1, (x.1.val : ℤ) * x.2.val.2), by
    have hm0 : (x.1.val : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr x.1.property.1.ne'
    refine ⟨fun h ↦ coprimeBottomRow_ne_zero x.2 (Prod.ext
      ((mul_eq_zero.mp (Prod.ext_iff.mp h).1).resolve_left hm0)
      ((mul_eq_zero.mp (Prod.ext_iff.mp h).2).resolve_left hm0)),
      dvd_mul_of_dvd_right x.2.property.1 _, ?_⟩
    obtain ⟨k, hk⟩ := x.2.property.1; obtain ⟨a, b, hab⟩ := x.2.property.2
    exact (Int.isCoprime_iff_gcd_eq_one.mpr
      (by simpa [Int.gcd] using x.1.property.2.symm)).mul_right
      ⟨a * k, b, by rw [hk] at hab; linarith⟩⟩
  invFun p :=
    let g := Int.gcd p.val.1 p.val.2
    have hg0 : 0 < g := Nat.pos_of_ne_zero fun h ↦
      p.property.1 (Prod.ext (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2)
    have hg_cop : g.Coprime N := by
      obtain ⟨k, hk⟩ := Int.gcd_dvd_right (a := p.val.1) (b := p.val.2)
      obtain ⟨a, b, hab⟩ := p.property.2.2
      exact (Nat.isCoprime_iff_coprime.mp ⟨a, b * k, by rw [hk] at hab; linarith⟩).symm
    have hc_mul : (g : ℤ) * (p.val.1 / g) = p.val.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)
    have hd_mul : (g : ℤ) * (p.val.2 / g) = p.val.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
    have hcop_cd : IsCoprime (p.val.1 / g) (p.val.2 / g) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h : Int.gcd ((g : ℤ) * (p.val.1 / g)) ((g : ℤ) * (p.val.2 / g)) = g := by
        rw [hc_mul, hd_mul]
      rw [Int.gcd_mul_left, Int.natAbs_natCast] at h
      exact Nat.eq_of_mul_eq_mul_left hg0 (by simpa using h)
    have hN_dvd : (N : ℤ) ∣ p.val.1 / g :=
      (Int.isCoprime_iff_gcd_eq_one.mpr
        (by rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]; exact hg_cop.symm)
        ).dvd_of_dvd_mul_left (hc_mul.symm ▸ p.property.2.1)
    (⟨g, hg0, hg_cop⟩, ⟨(p.val.1 / g, p.val.2 / g), hN_dvd, hcop_cd⟩)
  left_inv x := by
    have hgcd : Int.gcd ((x.1.val : ℤ) * x.2.val.1) ((x.1.val : ℤ) * x.2.val.2) = x.1.val := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast,
        Int.isCoprime_iff_gcd_eq_one.mp x.2.property.2, mul_one]
    have hm0 : (x.1.val : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr x.1.property.1.ne'
    exact Prod.ext (Subtype.ext hgcd) (Subtype.ext (Prod.ext
      (by simp only [hgcd]; exact Int.mul_ediv_cancel_left _ hm0)
      (by simp only [hgcd]; exact Int.mul_ediv_cancel_left _ hm0)))
  right_inv p := Subtype.ext (Prod.ext
    (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)) (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)))

private theorem tsum_sublattice_eq_epsteinZeta {N r : ℕ} (hr : r ∈ N.divisors)
    (z : ℍ) {s : ℝ} (hs : 1 < s) :
    (∑' p : ℤ × ℤ, if p = 0 then 0 else if (N : ℤ) ∣ p.1 ∧ (r : ℤ) ∣ p.2 then epTerm z s p else 0) =
      ((N * r : ℕ) : ℝ) ^ (-s) * epsteinZeta (divisorRatio ⟨r, hr⟩ • z) s := by
  have hN := Nat.ne_zero_of_mem_divisors hr
  have hr0 : 0 < r := Nat.pos_of_mem_divisors hr
  have hrdvd : r ∣ N := Nat.dvd_of_mem_divisors hr
  let e : ℤ × ℤ ≃ ({p : ℤ × ℤ | (N : ℤ) ∣ p.1 ∧ (r : ℤ) ∣ p.2} : Set (ℤ × ℤ)) :=
    ⟨fun q ↦ ⟨((N : ℤ) * q.1, (r : ℤ) * q.2), dvd_mul_right _ _, dvd_mul_right _ _⟩,
      fun p ↦ (p.val.1 / N, p.val.2 / r),
      fun q ↦ Prod.ext (Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hN))
        (Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hr0.ne')),
      fun p ↦ Subtype.ext (Prod.ext (Int.mul_ediv_cancel' p.property.1)
        (Int.mul_ediv_cancel' p.property.2))⟩
  rw [← tsum_subtype_eq_of_support_subset (s := {p : ℤ × ℤ | (N : ℤ) ∣ p.1 ∧ (r : ℤ) ∣ p.2})
    (fun p hp ↦ by
      simp only [Function.mem_support, ne_eq] at hp
      by_contra hnd; exact hp (by simp [show ¬ ((N : ℤ) ∣ p.1 ∧ (r : ℤ) ∣ p.2) from hnd])),
    ← e.tsum_eq, ← ((divisorRatio ⟨r, hr⟩ • z).hasSum_epsteinZeta_div hs).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  by_cases hq : q = 0
  · subst hq; simp [e]
  · have hne : ((N : ℤ) * q.1, (r : ℤ) * q.2) ≠ 0 := fun h ↦ hq (Prod.ext
      ((mul_eq_zero.mp (Prod.ext_iff.mp h).1).resolve_left (Int.natCast_ne_zero.mpr hN))
      ((mul_eq_zero.mp (Prod.ext_iff.mp h).2).resolve_left (Int.natCast_ne_zero.mpr hr0.ne')))
    simp only [e, Equiv.coe_fn_mk, hne, hq, ↓reduceIte, dvd_mul_right, and_self, epTerm]
    have hN_eq : (N : ℂ) = (r : ℂ) * ((N / r : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hrdvd).symm
    rw [show (((N : ℤ) * q.1 : ℤ) : ℂ) * z + ((r : ℤ) * q.2 : ℤ) =
        (r : ℂ) * ((q.1 : ℂ) * ↑(divisorRatio ⟨r, hr⟩ • z) + q.2) by
          simp only [coe_pos_real_smul, Complex.real_smul, divisorRatio]
          push_cast
          rw [hN_eq]
          ring,
      norm_mul, Complex.norm_natCast, mul_rpow (Nat.cast_nonneg r) (norm_nonneg _),
      pos_real_im, mul_rpow (divisorRatio ⟨r, hr⟩).property.le z.im_pos.le]
    have hfac : ((N * r : ℕ) : ℝ) ^ (-s) * ((N / r : ℕ) : ℝ) ^ s = ((r : ℝ) ^ (2 * s))⁻¹ := by
      have hcast : ((N / r : ℕ) : ℝ) = (N : ℝ) / r := Nat.cast_div hrdvd (by positivity)
      rw [hcast, Nat.cast_mul, mul_rpow (by positivity) (by positivity),
        div_rpow (by positivity) (by positivity), mul_comm 2 s, rpow_mul (Nat.cast_nonneg r),
        rpow_two]
      simp only [rpow_neg (Nat.cast_nonneg _)]
      field_simp
    calc z.im ^ s / ((r : ℝ) ^ (2 * s) *
          ‖(q.1 : ℂ) * ↑(divisorRatio ⟨r, hr⟩ • z) + ↑q.2‖ ^ (2 * s))
        = ((r : ℝ) ^ (2 * s))⁻¹ *
            (z.im ^ s / ‖(q.1 : ℂ) * ↑(divisorRatio ⟨r, hr⟩ • z) + ↑q.2‖ ^ (2 * s)) := by ring
      _ = ((N * r : ℕ) : ℝ) ^ (-s) * (((N / r : ℕ) : ℝ) ^ s * z.im ^ s /
            ‖(q.1 : ℂ) * ↑(divisorRatio ⟨r, hr⟩ • z) + ↑q.2‖ ^ (2 * s)) := by rw [← hfac]; ring

private theorem epTerm_coprimeMulEquivBottomRow {N : ℕ} (z : ℍ) (s : ℝ)
    (x : {m : ℕ // 0 < m ∧ m.Coprime N} × CoprimeBottomRow N) :
    (x.1.val : ℝ) ^ (-(2 * s)) * epTerm z s x.2.val =
      epTerm z s (coprimeMulEquivBottomRow N x).val := by
  obtain ⟨m, p⟩ := x
  simp only [coprimeMulEquivBottomRow, Equiv.coe_fn_mk, epTerm]
  rw [show (((m.val : ℤ) * p.val.1 : ℤ) : ℂ) * z + ((m.val : ℤ) * p.val.2 : ℤ) =
      (m.val : ℂ) * ((p.val.1 : ℂ) * z + p.val.2) by push_cast; ring,
    norm_mul, Complex.norm_natCast, mul_rpow (Nat.cast_nonneg m.val) (norm_nonneg _),
    rpow_neg (Nat.cast_nonneg m.val)]
  ring

private theorem two_mul_moebius_mul_realAnalyticEisenstein {N : ℕ} (hN : N ≠ 0) (z : ℍ)
    {s : ℝ} (hs : 1 < s) :
    2 * (moebSum N (-(2 * s)) * (∑' n : ℕ, (n : ℝ) ^ (-(2 * s)))) * realAnalyticEisenstein N z s =
      ∑ r ∈ N.divisors.attach, (μ r.val : ℝ) * ((N * r.val : ℕ) : ℝ) ^ (-s) *
        epsteinZeta (divisorRatio r • z) s := by
  -- Separate the common positive factor from the primitive bottom row.
  have hsum_m : Summable fun m : {m : ℕ // 0 < m ∧ m.Coprime N} ↦ (m.val : ℝ) ^ (-(2 * s)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).subtype _
  rw [show 2 * (moebSum N (-(2 * s)) * (∑' n : ℕ, (n : ℝ) ^ (-(2 * s)))) *
        realAnalyticEisenstein N z s =
      (moebSum N (-(2 * s)) * (∑' n : ℕ, (n : ℝ) ^ (-(2 * s)))) *
        (2 * realAnalyticEisenstein N z s) by ring,
    ← tsum_coprime_nat_rpow_eq hN (by linarith : 1 < 2 * s),
    two_mul_realAnalyticEisenstein_eq_tsum_coprime N z hs,
    tsum_mul_tsum_of_summable_norm hsum_m.norm (summable_coprimeBottomRow N z hs).norm]
  rw [tsum_congr (epTerm_coprimeMulEquivBottomRow (N := N) z s)]
  rw [(coprimeMulEquivBottomRow N).tsum_eq
    (fun p : {p : ℤ × ℤ // p ≠ 0 ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime (N : ℤ) p.2} ↦ epTerm z s p.val)]
  -- Extend the sublattice sum by zero on the full integer lattice.
  rw [show (∑' p : {p : ℤ × ℤ // p ≠ 0 ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime (N : ℤ) p.2}, epTerm z s p.val) =
      ∑' p : ℤ × ℤ, if p = 0 then 0 else if (N : ℤ) ∣ p.1 then
        (if IsCoprime (N : ℤ) p.2 then (1 : ℝ) else 0) * epTerm z s p else 0 by
    rw [← tsum_subtype_eq_of_support_subset
      (s := {p : ℤ × ℤ | p ≠ 0 ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime (N : ℤ) p.2})]
    · exact tsum_congr fun p ↦ by simp [p.property.1, p.property.2.1, p.property.2.2]
    · intro p hp; simp only [Function.mem_support, ne_eq] at hp
      exact ⟨fun h ↦ by simp [h] at hp, by by_contra h; simp [h] at hp,
        by by_contra h; simp [h] at hp⟩]
  -- Expand the coprimality indicator and sum each rectangular sublattice.
  simp_rw [show ∀ p : ℤ × ℤ, (if p = 0 then 0 else if (N : ℤ) ∣ p.1 then
        (if IsCoprime (N : ℤ) p.2 then (1 : ℝ) else 0) * epTerm z s p else 0) =
      ∑ r ∈ N.divisors, (μ r : ℝ) * (if p = 0 then 0 else
        if (N : ℤ) ∣ p.1 ∧ (r : ℤ) ∣ p.2 then epTerm z s p else 0) from fun p ↦ by
    by_cases hp0 : p = 0
    · simp [hp0]
    · by_cases hNd : (N : ℤ) ∣ p.1
      · simp only [hp0, hNd, true_and, ↓reduceIte, ← sum_moebius_divisors_ite_dvd hN p.2,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
      · simp [hp0, hNd]]
  rw [Summable.tsum_finsetSum fun (r : ℕ) _ ↦
    (((z.hasSum_epsteinZeta_div hs).summable.indicator
      {p | (N : ℤ) ∣ p.1 ∧ (r : ℤ) ∣ p.2}).mul_left (μ r : ℝ)).congr fun p ↦ by
        by_cases hp : p = 0 <;> simp [Set.indicator_apply, hp, epTerm]]
  rw [← Finset.sum_attach N.divisors (fun r ↦ ∑' p : ℤ × ℤ, (μ r : ℝ) *
    (if p = 0 then 0 else if (N : ℤ) ∣ p.1 ∧ (r : ℤ) ∣ p.2 then epTerm z s p else 0))]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [tsum_mul_left, tsum_sublattice_eq_epsteinZeta r.property z hs, mul_assoc]

private theorem moebius_ratio_eq_inv_Gamma0_index {N : ℕ} (hN : N ≠ 0) :
    0 < moebSum N (-2) ∧
      (∑ r ∈ N.divisors, (μ r : ℝ) * ((N * r : ℕ) : ℝ) ^ (-(1 : ℝ))) / moebSum N (-2) =
        ((CongruenceSubgroup.Gamma0 N).index : ℝ)⁻¹ := by
  have hsum1 : (∑ r ∈ N.divisors, (μ r : ℝ) * ((N * r : ℕ) : ℝ) ^ (-(1 : ℝ))) =
      (N : ℝ)⁻¹ * ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h1 := sum_moebius_divisors_mul_inv_pow_eq_prod_one_sub (K := ℝ) hN 1
    simp only [pow_one] at h1
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [rpow_neg_one, Nat.cast_mul, mul_inv_rev]; ring
  have hsum2 : moebSum N (-2) = ∏ p ∈ N.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) := by
    rw [← sum_moebius_divisors_mul_inv_pow_eq_prod_one_sub hN 2]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [rpow_neg (Nat.cast_nonneg r), rpow_two]
  have hpos (k : ℕ) (hk : k ≠ 0) : 0 < ∏ p ∈ N.primeFactors, (1 - ((p : ℝ) ^ k)⁻¹) := by
    apply pos_of_mul_pos_right (a := (N : ℝ) ^ k) _ (by positivity)
    rw [← jordanTotient_eq_prod k hN]
    exact_mod_cast jordanTotient_pos hk hN
  have hpos1 : 0 < ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹) := by simpa using hpos 1 one_ne_zero
  have hprod_fact : (∏ p ∈ N.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) =
      (∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ N.primeFactors, (1 + (p : ℝ)⁻¹) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun p _ ↦ by ring
  refine ⟨hsum2.symm ▸ hpos 2 (by omega), ?_⟩
  rw [hsum1, hsum2, hprod_fact, CongruenceSubgroup.Gamma0_index_eq_mul_prod_one_add_inv N,
    mul_comm (N : ℝ)⁻¹, mul_div_mul_left _ _ hpos1.ne',
    div_eq_mul_inv, mul_comm (N : ℝ)⁻¹, ← mul_inv_rev]

private theorem tendsto_const_rpow_mul_nhdsGT_one {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    Tendsto (fun s : ℝ ↦ c ^ (a * s)) (𝓝[>] 1) (𝓝 (c ^ a)) := by
  have h : Continuous fun s : ℝ ↦ c ^ (a * s) :=
    continuous_const.rpow (continuous_const.mul continuous_id) fun _ ↦ Or.inl hc
  simpa using (h.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- **Residue of the level-`N` real-analytic Eisenstein series**: for `N ≠ 0` and every `z ∈ ℍ`,
`lim_{s → 1⁺} (s - 1) E_N(z, s) = 3 / (π * [SL(2, ℤ) : Γ₀(N)])`. -/
theorem tendsto_sub_one_mul_realAnalyticEisenstein (N : ℕ) [NeZero N] (z : ℍ) :
    Tendsto (fun s : ℝ ↦ (s - 1) * realAnalyticEisenstein N z s) (𝓝[>] 1)
      (𝓝 (3 / (π * ((CongruenceSubgroup.Gamma0 N).index : ℝ)))) := by
  have hN : N ≠ 0 := NeZero.ne N
  let D : ℝ → ℝ := fun s ↦ 2 * (moebSum N (-(2 * s)) * ∑' n : ℕ, (n : ℝ) ^ (-(2 * s)))
  let A : ℝ := moebSum N (-2)
  let B : ℝ := ∑ r ∈ N.divisors, (μ r : ℝ) * ((N * r : ℕ) : ℝ) ^ (-(1 : ℝ))
  obtain ⟨hApos, hratio⟩ := moebius_ratio_eq_inv_Gamma0_index hN
  have hD_tendsto : Tendsto D (𝓝[>] 1) (𝓝 (2 * (A * (π ^ 2 / 6)))) :=
    tendsto_const_nhds.mul ((tendsto_finsetSum _ fun r hr ↦ by
      simpa only [neg_mul] using tendsto_const_nhds.mul
        (tendsto_const_rpow_mul_nhdsGT_one
          (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hr).ne') (-2))).mul
      (tendsto_tsum_nat_rpow_neg_two_mul.mono_left nhdsWithin_le_nhds))
  have hnum_tendsto : Tendsto (fun s : ℝ ↦ (s - 1) * ∑ r ∈ N.divisors.attach,
      (μ r.val : ℝ) * ((N * r.val : ℕ) : ℝ) ^ (-s) * epsteinZeta (divisorRatio r • z) s)
      (𝓝[>] 1) (𝓝 (B * π)) := by
    rw [show (fun s : ℝ ↦ (s - 1) * ∑ r ∈ N.divisors.attach,
        (μ r.val : ℝ) * ((N * r.val : ℕ) : ℝ) ^ (-s) *
          epsteinZeta (divisorRatio r • z) s) = fun s : ℝ ↦ ∑ r ∈ N.divisors.attach,
        ((μ r.val : ℝ) * ((N * r.val : ℕ) : ℝ) ^ (-s)) *
          ((s - 1) * epsteinZeta (divisorRatio r • z) s) by
      ext s; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring,
      show B * π = ∑ r ∈ N.divisors.attach,
          ((μ r.val : ℝ) * ((N * r.val : ℕ) : ℝ) ^ (-(1 : ℝ))) * π by
        rw [← Finset.sum_mul, Finset.sum_attach N.divisors
          (fun r ↦ (μ r : ℝ) * ((N * r : ℕ) : ℝ) ^ (-(1 : ℝ)))]]
    refine tendsto_finsetSum _ fun r _ ↦ ?_
    have hpow := tendsto_const_rpow_mul_nhdsGT_one
      (Nat.cast_ne_zero.mpr (mul_ne_zero hN (Nat.pos_of_mem_divisors r.property).ne')) (-1)
    simpa only [neg_one_mul] using (tendsto_const_nhds.mul hpow).mul
      (tendsto_sub_one_mul_epsteinZeta (divisorRatio r • z))
  have hD_pos : 0 < 2 * (A * (π ^ 2 / 6)) := by positivity
  have hdiv := hnum_tendsto.div hD_tendsto hD_pos.ne'
  rw [show (B * π) / (2 * (A * (π ^ 2 / 6))) =
      3 / (π * ((CongruenceSubgroup.Gamma0 N).index : ℝ)) by
    have : (B * π) / (2 * (A * (π ^ 2 / 6))) = (B / A) * (3 / π) := by
      field_simp [hApos.ne', Real.pi_pos.ne']; ring
    rw [this, hratio]; ring] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hD_tendsto.eventually (Ioi_mem_nhds hD_pos)] with s hs hDs
  have hDs_ne : D s ≠ 0 := (Set.mem_Ioi.mp hDs).ne'
  have hid : D s * realAnalyticEisenstein N z s = _ :=
    two_mul_moebius_mul_realAnalyticEisenstein hN z (Set.mem_Ioi.mp hs)
  rw [Pi.div_apply, ← hid]
  field_simp [hDs_ne]

end TauCeti.EisensteinSeries
