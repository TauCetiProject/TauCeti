/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.SpecialFunctions.Log.GrowthScale
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.DerivBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.LogDeriv
import TauCeti.NumberTheory.LSeries.Quadratic.LandauSiegel
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# The classical zero-free region without an exceptional zero

Let `χ` be a nonprincipal Dirichlet character modulo `q`, primitive or not, and write
`ℒ(s) = log (q (|Im s| + 3))`. The classical zero-free region
(`TauCeti.LFunctions.exists_norm_logDeriv_entireLFunction_le`) excludes every zero of `L(s, χ)`
from the region `Re s ≥ 1 - c₀ / ℒ(s)` except possibly one, a simple real zero of a real
character. The uniform exclusion of Landau–Siegel zeros
(`TauCeti.exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero`) puts every real zero `β` of a real
nonprincipal character at distance at least `c / log q` from `1`, so this exception does not occur
once the width is shrunk: there is one absolute constant `c > 0` such that every zero `ρ` of every
`L(s, χ)` satisfies `Re ρ ≤ 1 - c / ℒ(ρ)`
(`TauCeti.LFunctions.exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero`).

On the real segment `1 ≤ σ ≤ 1 + 1 / log q` this keeps every zero `ρ` of bounded height at
distance `≫ 1 / log q` to the left of `σ`, and so bounds the logarithmic derivative from above,
`Re L′/L(σ, χ) ≤ B log q` with an absolute `B`
(`TauCeti.LFunctions.exists_re_logDeriv_LFunction_le_mul_log`). Together with the lower bound
`-Re L′/L(s, χ) ≪ log q` on `Re s ≥ 1` (`TauCeti.exists_neg_re_logDeriv_LFunction_le`) this gives
`|Re L′/L(σ, χ)| ≪ log q` on the segment.

## Implementation notes

The upper bound compares the level-uniform local expansions
`L′/L(s, χ) = Σ_ρ m(ρ) / (s - ρ) + O(log q)`, over the zeros `ρ` with `‖ρ - 2‖ ≤ 3 / 2`
(`TauCeti.entireLFunction_local_logDeriv`), at `σ` and at `σ' = 1 + 1 / log q`. Each zero
satisfies `σ - Re ρ ≫ 1 / log q ≥ σ' - σ`, so `Re (σ - ρ)⁻¹ ≤ k ^ 2 Re (σ' - ρ)⁻¹` for an absolute
`k`, and every term is nonnegative. The zero sum at `σ'` is at most `Re L′/L(σ', χ) + O(log q)`,
and `‖L′/L(σ', χ)‖ ≤ -ζ′/ζ(σ') = log q + O(1)`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapters 14 and 16.
* OpenAI, *Uniform exclusion of Landau–Siegel zeros*, OpenAI mathematics release of
  1 October 2026, Theorem 1 and §1.
-/

public section

open Complex Metric DirichletCharacter

namespace TauCeti.LFunctions

/-- **The classical zero-free region without an exceptional zero.** There is an absolute constant
`c > 0` such that every zero `ρ` of `L(s, χ)`, for every nonprincipal Dirichlet character `χ` of
every level `q`, primitive or not, satisfies `Re ρ ≤ 1 - c / log (q (|Im ρ| + 3))`. -/
theorem exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → ρ.re ≤ 1 - c / Real.log (q * (|ρ.im| + 3)) := by
  obtain ⟨c₀, c₁, -, hc₁, hc₁₀, -, -, hzero, -⟩ := exists_norm_logDeriv_entireLFunction_le
  obtain ⟨c, hc, hexcl⟩ := exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero
  have hc₀ : 0 < c₀ := by linarith
  refine ⟨min c₀ c, lt_min hc₀ hc, fun q _ χ hχ ρ hρ ↦ ?_⟩
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  set ℒ := Real.log (q * (|ρ.im| + 3))
  have hℒ : 1 ≤ ℒ := Real.one_le_log_mul_add_three hq (abs_nonneg ρ.im)
  by_contra! hlt
  -- `ρ` lies in the classical region, so it is the real zero of a real character
  have hreg : 1 - c₀ / ℒ ≤ ρ.re :=
    (sub_le_sub_left (div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)) 1).trans hlt.le
  obtain ⟨him, hsq, -⟩ := hzero q χ ρ hreg (by rwa [entireLFunction_of_ne_one hχ])
  have hρre : ((ρ.re : ℝ) : ℂ) = ρ := Complex.ext (by simp) (by simp [him])
  have h := hexcl q χ (MulChar.isQuadratic_iff_sq_eq_one.mpr hsq) hχ ρ.re (by rwa [hρre])
  -- and the exclusion puts it at distance at least `c / log q ≥ c / ℒ` from `1`
  have hlogq : 1 < Real.log q := one_lt_log_level_of_ne_one hχ
  have hlog : Real.log q ≤ ℒ := Real.log_le_log (by linarith) (by nlinarith [abs_nonneg ρ.im])
  have : 0 ≤ 1 - ρ.re := by nlinarith
  have h2 : c / ℒ ≤ 1 - ρ.re := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : min c₀ c / ℒ ≤ c / ℒ := div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
  linarith

/-- Moving a real point `σ`, at distance at least `δ > 0` right of `Re ρ`, further right by at
most `κ δ`, to `σ'`, decreases `Re (σ - ρ)⁻¹` by at most the factor `(1 + κ) ^ 2`. -/
private lemma re_inv_sub_le_sq_mul_re_inv_sub {δ κ σ σ' : ℝ} {ρ : ℂ} (hδ : 0 < δ)
    (hgap : δ ≤ σ - ρ.re) (hσσ' : σ ≤ σ') (hσ' : σ' - σ ≤ κ * δ) :
    (((σ : ℂ) - ρ)⁻¹).re ≤ (1 + κ) ^ 2 * (((σ' : ℂ) - ρ)⁻¹).re := by
  have key (t : ℝ) : (((t : ℂ) - ρ)⁻¹).re = (t - ρ.re) / ((t - ρ.re) ^ 2 + ρ.im ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  rw [key, key]
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ κ * δ) hδ
  have hu : σ - ρ.re ≤ σ' - ρ.re := by linarith
  have hA : 0 < (σ - ρ.re) ^ 2 + ρ.im ^ 2 := by nlinarith [sq_nonneg ρ.im]
  have hA' : 0 < (σ' - ρ.re) ^ 2 + ρ.im ^ 2 := by nlinarith [sq_nonneg ρ.im]
  rw [mul_div_assoc', div_le_div_iff₀ hA hA']
  have h₀ : σ' - ρ.re ≤ (1 + κ) * (σ - ρ.re) := by nlinarith
  have h₁ : (σ' - ρ.re) ^ 2 ≤ ((1 + κ) * (σ - ρ.re)) ^ 2 := pow_le_pow_left₀ (by linarith) h₀ 2
  have h₂ : ρ.im ^ 2 ≤ (1 + κ) ^ 2 * ρ.im ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
  have hsq : (σ' - ρ.re) ^ 2 + ρ.im ^ 2 ≤ (1 + κ) ^ 2 * ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by
    rw [mul_pow] at h₁
    linarith
  calc (σ - ρ.re) * ((σ' - ρ.re) ^ 2 + ρ.im ^ 2)
      ≤ (σ' - ρ.re) * ((1 + κ) ^ 2 * ((σ - ρ.re) ^ 2 + ρ.im ^ 2)) :=
        mul_le_mul hu hsq hA'.le (by linarith)
    _ = (1 + κ) ^ 2 * (σ' - ρ.re) * ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by ring

/-- A zero `ρ` of height at most `3 / 2` in the exception-free region of width `c`, for a level
`q ≥ 3`, lies at distance at least `c / (3 log q)` to the left of `1`. -/
private lemma div_three_mul_log_le_one_sub {c : ℝ} (hc : 0 < c) {q : ℕ} (hq : (3 : ℝ) ≤ q)
    {ρ : ℂ} (him : |ρ.im| ≤ 3 / 2) (hρ : ρ.re ≤ 1 - c / Real.log (q * (|ρ.im| + 3))) :
    c / (3 * Real.log q) ≤ 1 - ρ.re := by
  have hlog : Real.log (q * (|ρ.im| + 3)) ≤ 3 * Real.log q := by
    rw [← Real.log_rpow (by linarith), Real.rpow_ofNat]
    refine Real.log_le_log (by positivity) ?_
    calc (q : ℝ) * (|ρ.im| + 3) ≤ q * q ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = q ^ 3 := by ring
  have hlog₀ : 0 < Real.log (q * (|ρ.im| + 3)) := Real.log_pos (by nlinarith [abs_nonneg ρ.im])
  linarith [div_le_div_of_nonneg_left hc.le hlog₀ hlog]

/-- The level-uniform local expansion of `L′/L` about `2`, on the real segment `[1, 2]`: up to
`A log q`, the real part of `L′/L(t, χ)` is the sum of `m(ρ) Re (t - ρ)⁻¹` over the zeros `ρ` with
`‖ρ - 2‖ ≤ 3 / 2`, counted with multiplicity. -/
private lemma exists_abs_re_logDeriv_LFunction_sub_finsum_le :
    ∃ A : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ t : ℝ, 1 ≤ t → t ≤ 2 →
      |(logDeriv χ.LFunction t).re - ∑ᶠ ρ, (MeromorphicOn.divisor χ.LFunction
        (closedBall (2 : ℂ) (3 / 2)) ρ : ℝ) * (((t : ℂ) - ρ)⁻¹).re| ≤ A * Real.log q := by
  obtain ⟨C, hC⟩ := entireLFunction_local_logDeriv (σ₀ := 2) (r := 1) (r' := 3 / 2) one_lt_two
    (by norm_num)
  refine ⟨2 * |C|, fun q _ χ hχ t ht₁ ht₂ ↦ ?_⟩
  have hE : χ.entireLFunction = χ.LFunction := entireLFunction_of_ne_one hχ
  have hL : 1 < Real.log q := one_lt_log_level_of_ne_one hχ
  have hball : ‖(t : ℂ) - 2‖ ≤ 1 := by
    rw [show (t : ℂ) - 2 = ((t - 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hne : χ.entireLFunction t ≠ 0 := by
    rw [hE]
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simpa using ht₁)
  have h := hC χ (s₀ := 2) (s := t) (by simp) hball hne
  rw [hE, show (2 : ℂ).im = 0 by simp, abs_zero, zero_add,
    Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne q)) two_ne_zero] at h
  -- the real part of the zero sum, a finite sum over the support of the divisor
  set D := MeromorphicOn.divisor χ.LFunction (closedBall (2 : ℂ) (3 / 2))
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hre : (∑ᶠ ρ, (D ρ : ℂ) / (t - ρ)).re = ∑ᶠ ρ, (D ρ : ℝ) * (((t : ℂ) - ρ)⁻¹).re := by
    rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun ρ hρ ↦ ?_,
      finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun ρ hρ ↦ ?_, Complex.re_sum]
    · refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [div_eq_mul_inv, show ((D ρ : ℤ) : ℂ) = ((D ρ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    · exact hfin.mem_toFinset.mpr fun h0 ↦ hρ (by simp [h0])
    · exact hfin.mem_toFinset.mpr fun h0 ↦ hρ (by simp [h0])
  rw [← hre, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
  have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog₀ : 0 ≤ Real.log q + Real.log 2 := by positivity
  nlinarith [le_abs_self C, abs_nonneg C]

/-- Right of `1`, `Re L′/L(1 + η, χ) ≤ ‖L′/L(1 + η, χ)‖ ≤ -ζ′/ζ(1 + η) ≤ η⁻¹ + C` for every
Dirichlet character `χ` and `0 < η ≤ 1`, with an absolute `C ≥ 0`. -/
private lemma exists_re_logDeriv_LFunction_one_add_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η : ℝ}, 0 < η → η ≤ 1 →
      (logDeriv χ.LFunction ((1 + η : ℝ) : ℂ)).re ≤ η⁻¹ + C := by
  obtain ⟨C, hC, hζ⟩ := exists_neg_re_logDeriv_riemannZeta_one_add_le
  refine ⟨C, hC, fun χ η hη hη₁ ↦ ?_⟩
  have h₁ := χ.norm_logDeriv_LFunction_le (s := ((1 + η : ℝ) : ℂ)) (by simpa using hη)
  rw [ofReal_re] at h₁
  push_cast at h₁ ⊢
  linarith [Complex.re_le_norm (logDeriv χ.LFunction (1 + η)), hζ hη hη₁]

/-- **The logarithmic derivative near `1` without an exceptional zero.** There is an absolute
constant `B` such that `Re L′/L(σ, χ) ≤ B log q` for every nonprincipal Dirichlet character `χ`
of every level `q`, primitive or not, and every real `σ` with `1 ≤ σ ≤ 1 + 1 / log q`. -/
theorem exists_re_logDeriv_LFunction_le_mul_log :
    ∃ B : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ σ : ℝ, 1 ≤ σ → σ ≤ 1 + (Real.log q)⁻¹ →
        (logDeriv χ.LFunction σ).re ≤ B * Real.log q := by
  obtain ⟨c, hc, hzf⟩ := exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero
  obtain ⟨A, hA⟩ := exists_abs_re_logDeriv_LFunction_sub_finsum_le
  obtain ⟨Cζ, hCζ, hζ⟩ := exists_re_logDeriv_LFunction_one_add_le
  set k : ℝ := (1 + 3 / c) ^ 2
  refine ⟨A + k * (1 + Cζ + A), fun q _ χ hχ σ hσ₁ hσ₂ ↦ ?_⟩
  have hq : (3 : ℝ) ≤ q := by exact_mod_cast three_le_level_of_ne_one hχ
  set L := Real.log q
  have hL : 1 < L := one_lt_log_level_of_ne_one hχ
  have hLinv : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL
  have hLpos : 0 < L⁻¹ := inv_pos.mpr (by linarith)
  set σ' : ℝ := 1 + L⁻¹
  set D := MeromorphicOn.divisor χ.LFunction (closedBall (2 : ℂ) (3 / 2))
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  set Z : ℝ → ℝ := fun t ↦ ∑ᶠ ρ, (D ρ : ℝ) * (((t : ℂ) - ρ)⁻¹).re
  have hZfin (t : ℝ) : (Function.support fun ρ ↦ (D ρ : ℝ) * (((t : ℂ) - ρ)⁻¹).re).Finite :=
    hfin.subset fun ρ hρ h0 ↦ hρ (by simp [h0])
  -- every zero in the disc lies at distance at least `c / (3 L)` to the left of `1`
  have hcmp : Z σ ≤ k * Z σ' := by
    rw [mul_finsum]
    refine finsum_le_finsum (hZfin σ) ((hZfin σ').subset (Function.support_mul_subset_right _ _))
      fun ρ ↦ ?_
    by_cases hDρ : D ρ = 0
    · simp [hDρ]
    have hρ0 : χ.LFunction ρ = 0 :=
      ((differentiable_LFunction hχ).analyticAt ρ).apply_eq_zero_of_divisor_ne_zero hDρ
    have him : |ρ.im| ≤ 3 / 2 := by
      simpa using (abs_im_le_norm (ρ - 2)).trans
        (mem_closedBall_iff_norm.mp (D.supportWithinDomain hDρ))
    have hgap := div_three_mul_log_le_one_sub hc hq him (hzf q χ hχ ρ hρ0)
    have hκ : σ' - σ ≤ 3 / c * (c / (3 * L)) := by
      rw [show 3 / c * (c / (3 * L)) = L⁻¹ by field_simp]
      linarith
    have := re_inv_sub_le_sq_mul_re_inv_sub (by positivity) (hgap.trans (by linarith)) hσ₂ hκ
    have hD : (0 : ℝ) ≤ D ρ := by
      exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (fun w _ ↦ (differentiable_LFunction hχ).analyticAt w) ρ
    calc (D ρ : ℝ) * (((σ : ℂ) - ρ)⁻¹).re ≤ (D ρ : ℝ) * (k * (((σ' : ℂ) - ρ)⁻¹).re) :=
          mul_le_mul_of_nonneg_left this hD
      _ = k * ((D ρ : ℝ) * (((σ' : ℂ) - ρ)⁻¹).re) := by ring
  -- the expansions at `σ` and `σ'`, and `Re L′/L(σ') ≤ -ζ′/ζ(σ') ≤ L + Cζ`
  have hσ_le := (le_abs_self _).trans (hA q χ hχ σ hσ₁ (by linarith))
  have hσ'_le := (neg_le_abs _).trans (hA q χ hχ σ' (by linarith) (by linarith))
  have hζ' : (logDeriv χ.LFunction σ').re ≤ L + Cζ := by
    simpa only [inv_inv] using hζ χ hLpos hLinv.le
  have hZ : k * Z σ' ≤ k * ((1 + Cζ + A) * L) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hL.le hCζ]
  linarith

end TauCeti.LFunctions
