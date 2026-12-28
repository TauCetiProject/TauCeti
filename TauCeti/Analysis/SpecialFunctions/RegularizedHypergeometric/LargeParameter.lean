/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Bornology.BoundedOperation

/-!
# Regularized hypergeometric functions with large lower parameters

For fixed complex `c` and `w`, the regularized function
`₀F₁(; c + n; w) = ∑ₖ wᵏ / (k! Γ(c + n + k))` (`Complex.regularizedHGFun 0 {c + n} w`)
satisfies `Γ(c + n) ₀F₁(; c + n; w) → 1` as the natural number `n` tends to infinity: the lower
parameter eventually has real part at least `1`, the terms after the first are then bounded by
`‖w‖ᵏ / k!` and tend to `0`, and Tannery's theorem applies. No restriction on `c` is needed.
Consequently `₀F₁(; c + n; w)` is eventually nonzero and the ratio
`₀F₁(; c + n + 1; w) / ₀F₁(; c + n; w)` tends to `0`. Through
`J_ν(z) = (z / 2)^ν ₀F₁(; ν + 1; -z² / 4)` this is the behaviour of the Bessel functions for large
order.

For `₁F₂` with lower parameters `b/2 ± ν/2`, the Gamma-normalized factor at `-z²/4` differs
from one by at most `2|z|² exp(|z|²/ε)/|ν|²` when `2|b|² ≤ |ν|²` and `ν` stays at distance
at least `ε > 0` from every `±(b + 2j)`, `j ∈ ℕ`. This combines the two series estimates from
B. Braams, `lean-DLMF`, `DLMF/Struve/Asymptotics/BinomialAndAnger.lean` and
`DLMF/Struve/Asymptotics/AngerWeberExpansions.lean`.

## Main results

* `Complex.tendsto_Gamma_mul_regularizedHGFun_zero_singleton_add_natCast`:
  `Γ(c + n) ₀F₁(; c + n; w) → 1`.
* `Complex.eventually_regularizedHGFun_zero_singleton_add_natCast_ne_zero`:
  `₀F₁(; c + n; w)` is eventually nonzero.
* `Complex.tendsto_regularizedHGFun_zero_singleton_add_natCast_add_one_div`:
  `₀F₁(; c + n + 1; w) / ₀F₁(; c + n; w) → 0`.

## References

* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §13.3.

The argument follows `tendsto_Gamma_mul_regularized0F1` of B. Braams, `lean-DLMF`, file
`DLMF/Bessel/LargeOrder.lean` (<https://github.com/bjbraams/lean-DLMF>), there for a real
parameter tending to infinity, and the structure of
`Complex.tendsto_Gamma_mul_regularizedHGFun_nhds_exp_div_two`.
-/

public section

open Filter
open scoped Nat Topology

namespace Complex

/-- The lower parameter `c + n` eventually has real part at least `1`. -/
private theorem eventually_one_le_re_add_natCast (c : ℂ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (c + n).re := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 - c.re))]
    with n hn
  simp only [add_re, natCast_re]
  linarith

/-- The consecutive coefficients of `Γ(s) ₀F₁(; s; ·)`. Where `Γ(s)` is the junk value `0` both
sides vanish. -/
private theorem Gamma_mul_regularizedHGFunCoeff_zero_singleton_succ (s : ℂ) (k : ℕ) :
    Gamma s * regularizedHGFunCoeff 0 {s} (k + 1) =
      Gamma s * regularizedHGFunCoeff 0 {s} k / ((s + k) * (k + 1)) := by
  rcases eq_or_ne (Gamma s) 0 with hG0 | hG0
  · simp [hG0]
  -- Since `s` is not a pole, neither is `s + k`.
  have hG : Gamma (s + k) ≠ 0 := Gamma_ne_zero fun m h => hG0 <|
    (Gamma_eq_zero_iff s).2 ⟨m + k, by push_cast; linear_combination h⟩
  have hsk : s + k ≠ 0 := fun h => hG (by rw [h, Gamma_zero])
  rw [regularizedHGFunCoeff_add_one (a := 0) (b := {s})
    (by simpa [eq_neg_iff_add_eq_zero] using hsk)]
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton]
  ring

/-- The coefficients of `Γ(s) ₀F₁(; s; ·)` are bounded by `1 / k!` when `Re s ≥ 1`. -/
private theorem norm_Gamma_mul_regularizedHGFunCoeff_zero_singleton_le {s : ℂ} (hs : 1 ≤ s.re)
    (k : ℕ) : ‖Gamma s * regularizedHGFunCoeff 0 {s} k‖ ≤ (k ! : ℝ)⁻¹ := by
  induction k with
  | zero => simp [Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re)]
  | succ k ih =>
    have h1 : 1 ≤ ‖s + k‖ := by
      refine le_trans ?_ (re_le_norm _)
      simp only [add_re, natCast_re]
      linarith [k.cast_nonneg (α := ℝ)]
    have h2 : ‖(k : ℂ) + 1‖ = k + 1 := by exact_mod_cast norm_natCast (k + 1)
    rw [Gamma_mul_regularizedHGFunCoeff_zero_singleton_succ s k]
    rw [norm_div, norm_mul (s + k)]
    rw [h2, Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_add_one]
    calc _ ≤ ‖Gamma s * regularizedHGFunCoeff 0 {s} k‖ / (1 * ((k : ℝ) + 1)) := by gcongr
      _ ≤ (k ! : ℝ)⁻¹ / (1 * ((k : ℝ) + 1)) := by gcongr
      _ = _ := by ring

/-- For fixed `k`, the `k`-th coefficient of `Γ(c + n) ₀F₁(; c + n; ·)` tends to `1` for `k = 0`
and to `0` otherwise. -/
private theorem tendsto_Gamma_mul_regularizedHGFunCoeff_zero_singleton_add_natCast (c : ℂ)
    (k : ℕ) :
    Tendsto (fun n : ℕ => Gamma (c + n) * regularizedHGFunCoeff 0 {c + n} k) atTop
      (𝓝 (if k = 0 then 1 else 0)) := by
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_one_le_re_add_natCast c] with n hn
    simp [Gamma_ne_zero_of_re_pos (by linarith : 0 < (c + n).re)]
  | succ k ih =>
    have hinv : Tendsto (fun n : ℕ => ((c + n + k) * (k + 1))⁻¹) atTop (𝓝 0) := by
      refine (tendsto_inv₀_cobounded.comp ((tendsto_mul_right_cobounded
        (Nat.cast_add_one_ne_zero k)).comp ((tendsto_const_add_cobounded (c + k)).comp
          tendsto_natCast_atTop_cobounded))).congr fun n => ?_
      simp only [Function.comp_apply]
      ring
    have hlim := ih.mul hinv
    rw [mul_zero] at hlim
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    refine hlim.congr fun n => ?_
    rw [Gamma_mul_regularizedHGFunCoeff_zero_singleton_succ _ k, div_eq_mul_inv]

/-- For fixed `c` and `w`, `Γ(c + n) ₀F₁(; c + n; w) → 1` as the natural number `n` tends to
infinity. -/
theorem tendsto_Gamma_mul_regularizedHGFun_zero_singleton_add_natCast (c w : ℂ) :
    Tendsto (fun n : ℕ => Gamma (c + n) * regularizedHGFun 0 {c + n} w) atTop (𝓝 1) := by
  have hlim := tendsto_tsum_of_dominated_convergence
    (f := fun (n k : ℕ) => (Gamma (c + n) * regularizedHGFunCoeff 0 {c + n} k) * w ^ k)
    (g := fun k => (if k = 0 then 1 else 0 : ℂ) * w ^ k)
    (Real.summable_pow_div_factorial ‖w‖)
    (fun k => (tendsto_Gamma_mul_regularizedHGFunCoeff_zero_singleton_add_natCast c k).mul_const
      (w ^ k)) ?_
  · rw [tsum_eq_single 0 fun k hk => by simp [hk]] at hlim
    simp only [↓reduceIte, pow_zero, mul_one] at hlim
    refine hlim.congr fun n => ?_
    simpa only [mul_assoc] using ((hasSum_regularizedHGFun (a := 0) (b := {c + n}) (by simp)
      w).mul_left (Gamma (c + n))).tsum_eq
  · filter_upwards [eventually_one_le_re_add_natCast c] with n hn k
    rw [norm_mul, norm_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_Gamma_mul_regularizedHGFunCoeff_zero_singleton_le hn k) (by positivity)

/-- For fixed `c` and `w`, `₀F₁(; c + n; w)` is nonzero for all large natural numbers `n`. -/
theorem eventually_regularizedHGFun_zero_singleton_add_natCast_ne_zero (c w : ℂ) :
    ∀ᶠ n : ℕ in atTop, regularizedHGFun 0 {c + n} w ≠ 0 :=
  ((tendsto_Gamma_mul_regularizedHGFun_zero_singleton_add_natCast c w).eventually_ne
    one_ne_zero).mono fun _ hn => right_ne_zero_of_mul hn

/-- For fixed `c` and `w`, `₀F₁(; c + n + 1; w) / ₀F₁(; c + n; w) → 0` as the natural number `n`
tends to infinity. -/
theorem tendsto_regularizedHGFun_zero_singleton_add_natCast_add_one_div (c w : ℂ) :
    Tendsto (fun n : ℕ => regularizedHGFun 0 {c + n + 1} w / regularizedHGFun 0 {c + n} w)
      atTop (𝓝 0) := by
  have hG := tendsto_Gamma_mul_regularizedHGFun_zero_singleton_add_natCast c w
  have hG1 : Tendsto (fun n : ℕ => Gamma (c + n + 1) * regularizedHGFun 0 {c + n + 1} w) atTop
      (𝓝 1) :=
    (hG.comp (tendsto_add_atTop_nat 1)).congr fun n => by
      simp only [Function.comp_apply, Nat.cast_add_one, add_assoc]
  have hinv : Tendsto (fun n : ℕ => (c + n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp ((tendsto_const_add_cobounded c).comp
      tendsto_natCast_atTop_cobounded)
  have hlim := (hG1.div hG one_ne_zero).mul hinv
  rw [div_one, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_one_le_re_add_natCast c] with n hn
  have hs : c + n ≠ 0 := fun h => by
    rw [h, zero_re] at hn
    linarith
  have hG0 : Gamma (c + n) ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  simp only [Pi.div_apply]
  rw [Gamma_add_one _ hs]
  rcases eq_or_ne (regularizedHGFun 0 {c + n} w) 0 with h0 | h0
  · simp [h0]
  · field_simp

open Asymptotics Bornology

/-! ### The normalized entire factor -/

/-- If `ε > 0` and `ν` keeps distance at least `ε` from `-(b + 2m)` and from `b + 2m` for every
`m ∈ ℕ`, then `b/2 + ν/2` and `b/2 - ν/2` are not poles of `Γ`. -/
theorem ne_neg_natCast_of_forall_le_norm (b : ℂ) {ε : ℝ} (hε : 0 < ε) {ν : ℂ}
    (hν : ∀ j : ℕ, ε ≤ ‖(b + 2 * j : ℂ) + ν‖ ∧ ε ≤ ‖(b + 2 * j : ℂ) - ν‖) :
    (∀ m : ℕ, (b / 2 + ν / 2 : ℂ) ≠ -m) ∧ ∀ m : ℕ, (b / 2 - ν / 2 : ℂ) ≠ -m := by
  refine ⟨fun m h => ?_, fun m h => ?_⟩
  · have h' := (hν m).1
    rw [show (b + 2 * (m : ℂ)) + ν = 2 * (b / 2 + ν / 2 + m) by ring, h, neg_add_cancel,
      mul_zero, norm_zero] at h'
    linarith
  · have h' := (hν m).2
    rw [show (b + 2 * (m : ℂ)) - ν = 2 * (b / 2 - ν / 2 + m) by ring, h, neg_add_cancel,
      mul_zero, norm_zero] at h'
    linarith

/-- **A bound for the normalized entire factor of `𝐅₁₂(b/2 + ν/2, b/2 - ν/2; -z²/4)`**, where
`𝐅₁₂(b₁, b₂; x) = Complex.regularizedHGFun {1} {b₁, b₂} x`. If `ε > 0`, `ν` keeps distance at least
`ε` from `b + 2j` and from `-(b + 2j)` for every `j ∈ ℕ`, and `2|b|² ≤ |ν|²`, then
`|Γ(b/2 + ν/2) Γ(b/2 - ν/2) 𝐅₁₂(b/2 + ν/2, b/2 - ν/2; -z²/4) - 1| ≤ 2|z|² e^{|z|²/ε} / |ν|²`. -/
theorem norm_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one_le (b : ℂ) {ε : ℝ} (hε : 0 < ε)
    {ν : ℂ} (hν : ∀ j : ℕ, ε ≤ ‖(b + 2 * j : ℂ) + ν‖ ∧ ε ≤ ‖(b + 2 * j : ℂ) - ν‖)
    (hνb : 2 * ‖b‖ ^ 2 ≤ ‖ν‖ ^ 2) (z : ℂ) :
    ‖Gamma (b / 2 + ν / 2) * Gamma (b / 2 - ν / 2) *
        regularizedHGFun {1} {b / 2 + ν / 2, b / 2 - ν / 2} (-z ^ 2 / 4) - 1‖ ≤
      2 * ‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / ε) / ‖ν‖ ^ 2 := by
  obtain ⟨ha, hc⟩ := ne_neg_natCast_of_forall_le_norm b hε hν
  have hx : ‖(-z ^ 2 / 4 : ℂ)‖ = ‖z‖ ^ 2 / 4 := by
    rw [norm_div, norm_neg, norm_pow, RCLike.norm_ofNat]
  have hsum : HasSum (fun k : ℕ => (-z ^ 2 / 4) ^ (k + 1) /
      ((ascPochhammer ℂ (k + 1)).eval (b / 2 + ν / 2 : ℂ) *
        (ascPochhammer ℂ (k + 1)).eval (b / 2 - ν / 2 : ℂ)))
      (Gamma (b / 2 + ν / 2) * Gamma (b / 2 - ν / 2) *
        regularizedHGFun {1} {b / 2 + ν / 2, b / 2 - ν / 2} (-z ^ 2 / 4) - 1) := by
    have hreg : ∀ d ∈ ({b / 2 + ν / 2, b / 2 - ν / 2} : Multiset ℂ), ∀ m : ℕ, d ≠ -m := by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      rintro d (rfl | rfl)
      exacts [ha, hc]
    simpa using (hasSum_nat_add_iff' 1).mpr
      (hasSum_prod_Gamma_mul_regularizedHGFun_one_left (by simp) hreg (-z ^ 2 / 4))
  -- The first factor `(b² - ν²)/4` has modulus at least `|ν|²/8`.
  have hac : ‖ν‖ ^ 2 / 8 ≤ ‖(b / 2 + ν / 2 : ℂ) * (b / 2 - ν / 2)‖ := by
    have h := norm_sub_norm_le (ν ^ 2) ((b : ℂ) ^ 2)
    rw [show (b / 2 + ν / 2 : ℂ) * (b / 2 - ν / 2) = -(ν ^ 2 - (b : ℂ) ^ 2) / 4 by ring,
      norm_div, norm_neg, RCLike.norm_ofNat]
    rw [norm_pow, norm_pow] at h
    linarith
  have hν₀ : 0 < ‖ν‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have h' := (hν 0).1
    simp [h0] at h' hνb
    nlinarith
  have hle : ‖b‖ ≤ ‖ν‖ := by nlinarith [norm_nonneg b]
  have hb (k : ℕ) : ‖(-z ^ 2 / 4) ^ (k + 1) /
      ((ascPochhammer ℂ (k + 1)).eval (b / 2 + ν / 2 : ℂ) *
        (ascPochhammer ℂ (k + 1)).eval (b / 2 - ν / 2 : ℂ))‖ ≤
      2 * ‖z‖ ^ 2 / ‖ν‖ ^ 2 * ((‖z‖ ^ 2 / ε) ^ k / k !) := by
    have hP := (mul_le_mul_of_nonneg_right hac (by positivity)).trans
      (mul_pow_mul_factorial_le_norm_ascPochhammer_pair hε.le hle hν k)
    rw [norm_div, norm_pow, hx]
    calc _ ≤ (‖z‖ ^ 2 / 4) ^ (k + 1) / (‖ν‖ ^ 2 / 8 * ((ε / 4) ^ k * k !)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hP
      _ = _ := by
          simp only [div_pow]
          field_simp
          ring
  have hE : HasSum (fun k : ℕ => (‖z‖ ^ 2 / ε) ^ k / (k ! : ℝ)) (Real.exp (‖z‖ ^ 2 / ε)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine (hsum.norm_le_of_bounded (hE.mul_left _) hb).trans_eq ?_
  ring

/-- The asymptotic form of `Complex.norm_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one_le`: as
`ν → ∞` keeping distance at least `ε > 0` from all the numbers `±(b + 2j)`, `j ∈ ℕ`,
`Γ(b/2 + ν/2) Γ(b/2 - ν/2) 𝐅₁₂(b/2 + ν/2, b/2 - ν/2; -z²/4) = 1 + O(ν⁻²)`. -/
theorem isBigO_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one (b : ℂ) {ε : ℝ} (hε : 0 < ε)
    (z : ℂ) :
    (fun ν : ℂ => Gamma (b / 2 + ν / 2) * Gamma (b / 2 - ν / 2) *
        regularizedHGFun {1} {b / 2 + ν / 2, b / 2 - ν / 2} (-z ^ 2 / 4) - 1)
      =O[cobounded ℂ ⊓ 𝓟 {ν | ∀ j : ℕ, ε ≤ ‖(b + 2 * j : ℂ) + ν‖ ∧ ε ≤ ‖(b + 2 * j : ℂ) - ν‖}]
        fun ν => ν ^ (-2 : ℤ) := by
  refine IsBigO.of_bound (2 * ‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / ε)) ?_
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (2 * ‖b‖ + 1 : ℝ)] with ν hνb hν
  have h2 : 2 * ‖b‖ ^ 2 ≤ ‖ν‖ ^ 2 := by nlinarith [norm_nonneg b]
  refine (norm_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one_le b hε hν h2 z).trans_eq ?_
  rw [norm_zpow, zpow_neg, zpow_ofNat, div_eq_mul_inv]

/-- Composed with a function tending to infinity while keeping distance at least `ε > 0` from the
numbers `±(b + 2j)`, the normalized factor tends to `1`. -/
theorem tendsto_Gamma_mul_Gamma_mul_regularizedHGFun_pair {α : Type*} {L : Filter α}
    {f : α → ℂ} (b : ℂ) {ε : ℝ} (hε : 0 < ε) (z : ℂ)
    (hf : Tendsto f L (cobounded ℂ))
    (hS : ∀ᶠ x in L, ∀ j : ℕ, ε ≤ ‖(b + 2 * j : ℂ) + f x‖ ∧ ε ≤ ‖(b + 2 * j : ℂ) - f x‖) :
    Tendsto (fun x => Gamma (b / 2 + f x / 2) * Gamma (b / 2 - f x / 2) *
      regularizedHGFun {1} {b / 2 + f x / 2, b / 2 - f x / 2} (-z ^ 2 / 4)) L (𝓝 1) := by
  have h0 : Tendsto (fun ν : ℂ => ν ^ (-2 : ℤ)) (cobounded ℂ) (𝓝 0) := by
    have := tendsto_inv₀_cobounded.pow 2 (M := ℂ)
    simpa only [zpow_neg, zpow_ofNat, inv_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using this
  have h := ((isBigO_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one b hε z).comp_tendsto
    (tendsto_inf.2 ⟨hf, tendsto_principal.2 hS⟩)).trans_tendsto (h0.comp hf)
  exact tendsto_sub_nhds_zero_iff.1 h

end Complex
