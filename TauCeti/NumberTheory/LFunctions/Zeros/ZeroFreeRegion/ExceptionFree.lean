/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Modulus.Refinement
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.GrowthScale
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.DerivBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.LogDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.RiemannZeta
import TauCeti.NumberTheory.LSeries.Quadratic.LandauSiegel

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
(`TauCeti.LFunctions.exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero`). On the real axis,
comparing `log (3 q)` with a power via `Real.log_le_rpow_div` gives the uniform power separation
`c_ε q ^ (-ε) ≤ 1 - β` for every `ε > 0`
(`TauCeti.LFunctions.exists_pos_mul_rpow_neg_le_one_sub_of_LFunction_eq_zero`).

At bounded height this is the Landau–Page theorem with no exceptional zero: there is an absolute
`c > 0` such that for every `T ≥ 2`, no primitive Dirichlet character of modulus `q ≤ T` has a
zero `ρ` with `|Im ρ| ≤ T` and `Re ρ > 1 - c / log T`
(`TauCeti.LFunctions.landau_page_bounded_height`). The principal character modulo `1` is the one
primitive principal character, and its `L`-function is `ζ`, which has the classical zero-free
region. The classical statement allows one exceptional zero, a simple real zero of a real
character; here there is none.

The uniform exclusion also empties the exceptional-zero predicate: at every small enough width,
`DirichletCharacter.IsExceptionalPair` holds for no character and no zero
(`TauCeti.LFunctions.exists_pos_forall_not_isExceptionalPair`), so a hypothesis or an alternative
that refers to an exceptional pair can be discharged at that width. At height `0` the region keeps
every real zero `β` at distance `≫ 1 / log q` from `1`, and since `ε log q ≤ q ^ ε` this gives the
gap `1 - β ≥ c ε q ^ (-ε)` for every `ε > 0`, with one absolute `c` for all `ε`
(`TauCeti.LFunctions.exists_pos_mul_mul_rpow_neg_le_one_sub_of_LFunction_eq_zero`).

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
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, Theorem 5.26 (the Landau–Page theorem,
  with its possible exceptional zero).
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

/-- **Uniform `q ^ (-ε)` real-zero gap for nonprincipal Dirichlet characters.** For every `ε > 0`,
there is a constant `c_ε > 0` such that every real zero `β` of `L(s, χ)`, for every nonprincipal
Dirichlet character `χ` of every nonzero level `q` (primitive or not), satisfies
`c_ε q ^ (-ε) ≤ 1 - β`. For a primitive character the level `q` is its conductor. -/
theorem exists_pos_mul_rpow_neg_le_one_sub_of_LFunction_eq_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ β : ℝ, χ.LFunction β = 0 → c * (q : ℝ) ^ (-ε) ≤ 1 - β := by
  obtain ⟨c₀, hc₀, hzf⟩ := exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero
  refine ⟨c₀ * ε / (3 : ℝ) ^ ε, by positivity, fun q _ χ hχ β hβ ↦ ?_⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq3 : (0 : ℝ) < (q : ℝ) * 3 := by positivity
  have hlog3 : 0 < Real.log ((q : ℝ) * 3) :=
    Real.log_pos (by have : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le; linarith)
  have hre := hzf q χ hχ (β : ℂ) hβ
  simp only [ofReal_re, ofReal_im, abs_zero, zero_add] at hre
  have hgap : c₀ / Real.log ((q : ℝ) * 3) ≤ 1 - β := by linarith
  have hpow : c₀ * ε / (3 : ℝ) ^ ε * (q : ℝ) ^ (-ε) ≤ c₀ / Real.log ((q : ℝ) * 3) := by
    rw [Real.rpow_neg hq0.le, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) hlog3]
    have hlog := Real.log_le_rpow_div hq3.le hε
    rw [Real.mul_rpow hq0.le (by norm_num), le_div_iff₀ hε] at hlog
    calc c₀ * ε * Real.log ((q : ℝ) * 3)
        = c₀ * (Real.log ((q : ℝ) * 3) * ε) := by ring
      _ ≤ c₀ * ((q : ℝ) ^ ε * (3 : ℝ) ^ ε) := mul_le_mul_of_nonneg_left hlog hc₀.le
      _ = c₀ * ((3 : ℝ) ^ ε * (q : ℝ) ^ ε) := by ring
  exact hpow.trans hgap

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

/-- **The logarithmic derivative near `1` without an exceptional zero.** There is an absolute
constant `B` such that `Re L′/L(σ, χ) ≤ B log q` for every nonprincipal Dirichlet character `χ`
of every level `q`, primitive or not, and every real `σ` with `1 ≤ σ ≤ 1 + 1 / log q`. -/
theorem exists_re_logDeriv_LFunction_le_mul_log :
    ∃ B : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ σ : ℝ, 1 ≤ σ → σ ≤ 1 + (Real.log q)⁻¹ →
        (logDeriv χ.LFunction σ).re ≤ B * Real.log q := by
  obtain ⟨c, hc, hzf⟩ := exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero
  obtain ⟨A, hA⟩ := exists_abs_re_logDeriv_LFunction_sub_finsum_le
  obtain ⟨Cζ, hCζ, hζ⟩ := exists_norm_logDeriv_LFunction_one_add_le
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
    have := RCLike.re_sub_inv_le_sq_mul_re_sub_inv (z := ρ) (by positivity)
      (hgap.trans (by linarith : 1 - ρ.re ≤ σ - ρ.re)) hσ₂ hκ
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
    exact (Complex.re_le_norm _).trans (by simpa [σ'] using hζ q χ hLpos hLinv.le)
  have hZ : k * Z σ' ≤ k * ((1 + Cζ + A) * L) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hL.le hCζ]
  linarith

/-- **The bounded-height Landau–Page theorem, without an exceptional zero.** There is an absolute
constant `c > 0` such that, for every `T ≥ 2`, every zero `ρ` of `L(s, χ)` with `|Im ρ| ≤ T`, for
every primitive Dirichlet character `χ` of modulus `q ≤ T`, satisfies `Re ρ ≤ 1 - c / log T`. The
principal character modulo `1`, whose `L`-function is `ζ`, is included. -/
theorem landau_page_bounded_height :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 2 ≤ T → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ T →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ ρ : ℂ, χ.LFunction ρ = 0 → |ρ.im| ≤ T → ρ.re ≤ 1 - c / Real.log T := by
  obtain ⟨c₀, hc₀, hfree⟩ := exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero
  obtain ⟨cζ, hcζ, hζ⟩ := riemannZeta_zeroFreeRegion
  refine ⟨min c₀ cζ / 4, by positivity, fun T hT q _ hqT χ hχ ρ hρ hρT ↦ ?_⟩
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have hℒ : 0 < Real.log (q * (|ρ.im| + 3)) :=
    Real.log_pos (by nlinarith [abs_nonneg ρ.im])
  -- the zero lies left of `1 - min c₀ cζ / log (q (|Im ρ| + 3))`, for `ζ` and for `χ ≠ 1` alike
  have hzero : ρ.re ≤ 1 - min c₀ cζ / Real.log (q * (|ρ.im| + 3)) := by
    by_cases hχ₁ : χ = 1
    · -- a primitive principal character has level `1`, and its `L`-function is `ζ`
      have hq₁ : q = 1 := by
        rw [isPrimitive_def, hχ₁, conductor_one] at hχ
        exact hχ.symm
      subst hq₁
      rw [LFunction_modOne_eq] at hρ
      have hρ₁ : ρ ≠ 1 := by
        rintro rfl
        exact riemannZeta_one_ne_zero hρ
      rw [Nat.cast_one, one_mul] at hℒ ⊢
      by_contra! hlt
      exact hζ ρ hρ₁ ((sub_le_sub_left (div_le_div_of_nonneg_right (min_le_right _ _)
        hℒ.le) 1).trans hlt.le) hρ
    · exact (hfree q χ hχ₁ ρ hρ).trans
        (sub_le_sub_left (div_le_div_of_nonneg_right (min_le_left _ _) hℒ.le) 1)
  -- and `log (q (|Im ρ| + 3)) ≤ log (T (T + 3)) ≤ 4 log T`
  have hlog : Real.log (q * (|ρ.im| + 3)) ≤ 4 * Real.log T := by
    rw [← Real.log_rpow (by linarith), Real.rpow_ofNat]
    refine Real.log_le_log (by positivity) ?_
    calc (q : ℝ) * (|ρ.im| + 3) ≤ T * (T + 3) :=
          mul_le_mul hqT (by linarith) (by positivity) (by linarith)
      _ ≤ T * T ^ 3 := by gcongr; nlinarith [mul_le_mul hT hT (by norm_num) (by linarith)]
      _ = T ^ 4 := by ring
  have hc : min c₀ cζ / 4 / Real.log T ≤ min c₀ cζ / Real.log (q * (|ρ.im| + 3)) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) hℒ hlog
  linarith

/-- **There is no exceptional zero.** There is an absolute constant `c > 0` such that, at every
width `c' ≤ c`, no nonprincipal quadratic Dirichlet character `χ` of any nonzero level `q`,
primitive or not, has a real zero `β` with `1 - c' / log q < β`: the exceptional-zero predicate
`DirichletCharacter.IsExceptionalPair` holds for no `χ`, `q` and `β`. -/
theorem exists_pos_forall_not_isExceptionalPair :
    ∃ c : ℝ, 0 < c ∧ ∀ c' ≤ c, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
      ¬ χ.IsExceptionalPair c' β := by
  obtain ⟨c, hc, h⟩ := exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero
  refine ⟨c, hc, fun c' hc' q _ χ β hβ ↦ ?_⟩
  -- the exclusion gives `c ≤ (1 - β) log q`, the window `(1 - β) log q < c' ≤ c`
  have hgap := h q χ (MulChar.isQuadratic_iff_sq_eq_one.mpr hβ.sq_eq_one) hβ.ne_one β
    hβ.LFunction_eq_zero
  have hcut := hβ.cutoff_lt
  rw [sub_lt_comm, lt_div_iff₀ (zero_lt_one.trans (one_lt_log_level_of_ne_one hβ.ne_one))] at hcut
  linarith

/-- **The uniform real-zero gap in power form.** There is an absolute constant `c > 0` such that
`c ε N ^ (-ε) ≤ 1 - β` for every real `ε`, every real zero `β` of `L(s, χ)` and every
nonprincipal Dirichlet character `χ` of nonzero level `N`, primitive or not. For `ε > 0` this is
the gap `1 - β ≥ c(ε) N ^ (-ε)`, where `c(ε) = c ε` depends on `ε` only through the factor `ε`;
for `ε ≤ 0` the left side is not positive. -/
theorem exists_pos_mul_mul_rpow_neg_le_one_sub_of_LFunction_eq_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ β : ℝ, χ.LFunction β = 0 → c * ε * (N : ℝ) ^ (-ε) ≤ 1 - β := by
  obtain ⟨c, hc, h⟩ := exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero
  refine ⟨c / 3, by positivity, fun ε N _ χ hne β hzero ↦ ?_⟩
  have hN3 : (3 : ℝ) ≤ N := mod_cast χ.three_le_level_of_ne_one hne
  have hL : 0 < Real.log N := zero_lt_one.trans (one_lt_log_level_of_ne_one hne)
  -- at height `0` the zero-free region keeps `β` at distance `c / (3 log N)` from `1`
  have hgap : c / 3 ≤ (1 - β) * Real.log N := by
    have := div_three_mul_log_le_one_sub hc hN3 (by norm_num) (h N χ hne β hzero)
    rwa [ofReal_re, ← div_div, div_le_iff₀ hL] at this
  -- `ε log N N ^ (-ε) ≤ 1`, so `(c / 3) ε N ^ (-ε) log N ≤ c / 3 ≤ (1 - β) log N`
  refine le_of_mul_le_mul_right ?_ hL
  calc c / 3 * ε * (N : ℝ) ^ (-ε) * Real.log N =
        c / 3 * (ε * Real.log N * (N : ℝ) ^ (-ε)) := by ring
    _ ≤ c / 3 * 1 := mul_le_mul_of_nonneg_left
        (Real.mul_log_mul_rpow_neg_le_one ε (Nat.cast_nonneg N)) (by positivity)
    _ = c / 3 := mul_one _
    _ ≤ (1 - β) * Real.log N := hgap

end TauCeti.LFunctions
