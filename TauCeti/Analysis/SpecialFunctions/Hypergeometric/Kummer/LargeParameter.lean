/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.M
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Kummer and Whittaker functions for a large parameter

For fixed `a`, `z` and `δ > 0`, as `b → ∞` in `{b | ∀ k : ℕ, δ ≤ ‖b + k‖}`, the truncations of the
Kummer series approximate `M(a, b, z) = Γ(b) 𝐌(a, b, z)` (DLMF 13.8.1):
`M(a, b, z) = ∑_{s < n} (a)ₛ zˢ / ((b)ₛ s!) + O(|b|⁻ⁿ)`.
The proof bounds the tail of the series. On the region, `(b)ₛ = (b)ₙ (b + n)ₛ₋ₙ` with
`‖(b)ₙ‖ ≥ (‖b‖ / 2)ⁿ` once `‖b‖ ≥ 2n`, and the factors of `(b + n)ₛ₋ₙ` have norm at least `δ`,
all but at most `2L` of them even at least `L`, for every natural `L ≥ δ`.

For fixed `κ` and `R`, the Whittaker function satisfies `M_{κ,μ}(z) = z^{1/2 + μ} (1 + O(μ⁻¹))` as
`μ → ∞` with `0 ≤ re μ`, uniformly for `‖z‖ ≤ R` (DLMF 13.20.1, there in the smaller sector
`|ph μ| ≤ π/2 - δ`). With `a = 1/2 + μ - κ` and `b = 1 + 2μ`, each ratio `(a + k)/(b + k)` differs
from `1/2` by `(k - 2κ)/(2(b + k))`, so `(a)ₛ/(b)ₛ - 2⁻ˢ = O(Cˢ/μ)` and
`M(a, b, z) - e^{z/2} = O(μ⁻¹)`.

## Main results

* `Complex.div_pow_mul_pow_le_norm_ascPochhammer_eval`: if every factor `c + k` has norm at
  least `δ > 0`, then `(δ / L) ^ (2L) Lᵐ ≤ ‖(c)ₘ‖` for every natural `L ≥ δ`.
* `Complex.isBigO_regularizedHGFun_sub_sum_cobounded`: DLMF 13.8.1.
* `Complex.exists_norm_mul_norm_whittakerM_sub_cpow_le`: DLMF 13.20.1, with an explicit uniform
  bound `‖μ‖ ‖M_{κ,μ}(z) - z^{1/2 + μ}‖ ≤ C ‖z^{1/2 + μ}‖`.

## References

* *NIST Digital Library of Mathematical Functions*, [§13.8](https://dlmf.nist.gov/13.8) and
  [§13.20](https://dlmf.nist.gov/13.20).
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, §6.8.3 and §7.6.2.

The tail estimate is adapted from `kummerM_large_b` in the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>, file `DLMF/Confluent/Asymptotics/LargeArgument.lean`),
which treats real `b → +∞`.
-/

public section

noncomputable section

open Asymptotics Filter Bornology Polynomial
open scoped Nat Topology

namespace Complex

/-- If every factor `c + k`, `k : ℕ`, of the rising factorial `(c)ₘ = c (c + 1) ⋯ (c + m - 1)`
has norm at least `δ ≥ 0`, then `(δ / L) ^ (2L) Lᵐ ≤ ‖(c)ₘ‖` for every natural `L ≥ δ`: at most
`2L` of the factors have norm below `L`. -/
theorem div_pow_mul_pow_le_norm_ascPochhammer_eval {c : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ k : ℕ, δ ≤ ‖c + k‖) {L : ℕ} (hL : δ ≤ L) (m : ℕ) :
    (δ / L) ^ (2 * L) * (L : ℝ) ^ m ≤ ‖(ascPochhammer ℂ m).eval c‖ := by
  classical
  obtain rfl | hδ := hδ.eq_or_lt
  · rcases L.eq_zero_or_pos with rfl | hL'
    · rcases m.eq_zero_or_pos with rfl | hm
      · simp
      · simp [zero_pow hm.ne']
    · simp [zero_pow (by omega : 2 * L ≠ 0)]
  have hL0 : (0 : ℝ) < L := hδ.trans_le hL
  set B := (Finset.range m).filter fun k : ℕ => ‖c + k‖ < L
  -- Factors of norm below `L` have `|re c + k| < L`, so `k` lies in an interval of `2L` integers.
  have hB : B.card ≤ 2 * L := by
    have hmaps : Set.MapsTo (fun k : ℕ => (k : ℤ)) B
        (Finset.Icc (⌊-c.re⌋ - L + 1) (⌊-c.re⌋ + L)) := by
      intro k hk
      have h0 : |c.re + k| ≤ ‖c + k‖ := by simpa using abs_re_le_norm (c + k)
      have hk' : |c.re + k| < L := h0.trans_lt (Finset.mem_filter.1 hk).2
      rw [abs_lt] at hk'
      have h1 := Int.floor_le (-c.re)
      have h2 := Int.lt_floor_add_one (-c.re)
      have h3 : ((⌊-c.re⌋ - L : ℤ) : ℝ) < k := by push_cast; linarith
      have h4 : (k : ℝ) < ((⌊-c.re⌋ + L + 1 : ℤ) : ℝ) := by push_cast; linarith
      have h3' : ⌊-c.re⌋ - L < (k : ℤ) := by exact_mod_cast h3
      have h4' : (k : ℤ) < ⌊-c.re⌋ + L + 1 := by exact_mod_cast h4
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    calc B.card ≤ (Finset.Icc (⌊-c.re⌋ - L + 1) (⌊-c.re⌋ + L)).card :=
          Finset.card_le_card_of_injOn _ hmaps fun _ _ _ _ h => by exact_mod_cast h
      _ = 2 * L := by rw [Int.card_Icc]; omega
  have hprod : δ ^ B.card * (L : ℝ) ^ ((Finset.range m).filter fun k : ℕ => ¬‖c + k‖ < L).card ≤
      ‖(ascPochhammer ℂ m).eval c‖ := by
    rw [TauCeti.ascPochhammer_eval_eq_prod_range, norm_prod, ← Finset.prod_const,
      ← Finset.prod_const, ← Finset.prod_ite]
    refine Finset.prod_le_prod₀ (fun k _ => by split_ifs <;> positivity) fun k _ => ?_
    split_ifs with h
    · exact hc k
    · exact not_lt.1 h
  refine le_trans ?_ hprod
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.range m)
    (fun k : ℕ => ‖c + k‖ < L)
  rw [Finset.card_range] at hcard
  have hpow : (L : ℝ) ^ m = (L : ℝ) ^ B.card *
      (L : ℝ) ^ ((Finset.range m).filter fun k : ℕ => ¬‖c + k‖ < L).card := by
    rw [← pow_add, hcard]
  calc (δ / L) ^ (2 * L) * (L : ℝ) ^ m ≤ (δ / L) ^ B.card * (L : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
          ((div_le_one hL0).2 hL) hB) (by positivity)
    _ = _ := by
      rw [hpow, div_pow]
      field_simp

/-- On the region `∀ k, δ ≤ ‖b + k‖`, the `s`-th term of `Γ(b) 𝐌(a, b, z)` is the `s`-th term
`(a)ₛ zˢ / ((b)ₛ s!)` of Kummer's series `M(a, b, z)`. -/
private theorem Gamma_mul_regularizedHGFunCoeff_mul_pow {a b : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ k : ℕ, δ ≤ ‖b + k‖) (z : ℂ) (s : ℕ) :
    Gamma b * (regularizedHGFunCoeff {a} {b} s * z ^ s) =
      (ascPochhammer ℂ s).eval a / ((ascPochhammer ℂ s).eval b * (s ! : ℂ)) * z ^ s := by
  have hΓ : Gamma b ≠ 0 := Gamma_ne_zero fun m hm => by
    have := hb m
    rw [hm, neg_add_cancel, norm_zero] at this
    exact this.not_gt hδ
  have hp : (ascPochhammer ℂ s).eval b ≠ 0 := norm_pos_iff.1 <| (pow_pos hδ s).trans_le <|
    TauCeti.pow_le_norm_ascPochhammer_eval hδ.le fun k _ => hb k
  have h := inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast b s
  have h' : (Gamma (b + s))⁻¹ = (Gamma b)⁻¹ / (ascPochhammer ℂ s).eval b := by
    rw [h, mul_div_cancel_left₀ _ hp]
  rw [regularizedHGFunCoeff_singleton, div_eq_mul_inv _ (_ * _), mul_inv, h']
  field_simp

/-- The tail terms of Kummer's series on the region `∀ k, δ ≤ ‖b + k‖` with `‖b‖ ≥ 2n`:
the `(m + n)`-th term is at most `C ‖b‖⁻ⁿ 2⁻ᵐ` for a constant `C` independent of `b` and `m`. -/
private theorem norm_kummer_term_add_le {a b z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hbS : ∀ k : ℕ, δ ≤ ‖b + k‖) {n L : ℕ} (hδL : δ ≤ L) (hzL : 4 * ‖z‖ ≤ L)
    (hb : (2 * n : ℝ) ≤ ‖b‖) (m : ℕ) :
    ‖(ascPochhammer ℂ (m + n)).eval a / ((ascPochhammer ℂ (m + n)).eval b * ((m + n) ! : ℂ)) *
        z ^ (m + n)‖ ≤
      2 ^ (⌈‖a‖⌉₊ + 2 * n) * ‖z‖ ^ n * (L / δ) ^ (2 * L) / ‖b‖ ^ n * (1 / 2) ^ m := by
  have hL0 : (0 : ℝ) < L := hδ.trans_le hδL
  have hb0 : 0 < ‖b‖ := hδ.trans_le (by simpa using hbS 0)
  have ha : ‖(ascPochhammer ℂ (m + n)).eval a‖ ≤ ((m + n) ! : ℝ) * 2 ^ (⌈‖a‖⌉₊ + (m + n)) := by
    refine (TauCeti.norm_ascPochhammer_eval_le_ascFactorial _ (Nat.le_ceil _)).trans ?_
    rw [Nat.ascFactorial_eq_factorial_mul_choose']
    exact_mod_cast Nat.mul_le_mul_left _ ((Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right two_pos (by omega)))
  have hbn : (‖b‖ / 2) ^ n ≤ ‖(ascPochhammer ℂ n).eval b‖ :=
    TauCeti.pow_le_norm_ascPochhammer_eval (by positivity) fun k hk => by
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk.le
      have : ‖b‖ ≤ ‖b + k‖ + k := by
        simpa using norm_sub_le (b + k) (k : ℂ)
      linarith
  have hbm := div_pow_mul_pow_le_norm_ascPochhammer_eval hδ.le
    (c := b + n) (fun k => by simpa [add_assoc] using hbS (n + k)) hδL m
  have hsplit : (ascPochhammer ℂ (m + n)).eval b =
      (ascPochhammer ℂ n).eval b * (ascPochhammer ℂ m).eval (b + n) := by
    rw [add_comm m n, ← ascPochhammer_mul, eval_mul, eval_comp]
    simp
  have hz : 2 * ‖z‖ / L ≤ 1 / 2 := by
    rw [div_le_iff₀ hL0]
    linarith
  calc _ = ‖(ascPochhammer ℂ (m + n)).eval a‖ / (‖(ascPochhammer ℂ n).eval b‖ *
        ‖(ascPochhammer ℂ m).eval (b + n)‖ * ((m + n) ! : ℝ)) * ‖z‖ ^ (m + n) := by
        simp only [hsplit, norm_mul, norm_div, norm_pow, RCLike.norm_natCast]
    _ ≤ ((m + n) ! : ℝ) * 2 ^ (⌈‖a‖⌉₊ + (m + n)) / ((‖b‖ / 2) ^ n *
        ((δ / L) ^ (2 * L) * (L : ℝ) ^ m) * ((m + n) ! : ℝ)) * ‖z‖ ^ (m + n) := by
        gcongr
    _ = 2 ^ (⌈‖a‖⌉₊ + 2 * n) * ‖z‖ ^ n * (L / δ) ^ (2 * L) / ‖b‖ ^ n *
        (2 * ‖z‖ / L) ^ m := by
        simp only [div_pow, mul_pow, pow_add, pow_mul]
        field_simp [hδ.ne', hL0.ne']
        rw [← pow_mul, ← pow_mul, mul_comm n 2]
        ring
    _ ≤ _ := by
        gcongr

/-- DLMF 13.8.1: for fixed `a`, `z` and `δ > 0`, as `b → ∞` in `{b | ∀ k : ℕ, δ ≤ ‖b + k‖}`,
`M(a, b, z) = Γ(b) 𝐌(a, b, z) = ∑_{s < n} (a)ₛ zˢ / ((b)ₛ s!) + O(|b|⁻ⁿ)`. -/
theorem isBigO_regularizedHGFun_sub_sum_cobounded (a z : ℂ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (fun b => Gamma b * regularizedHGFun {a} {b} z -
        ∑ s ∈ Finset.range n,
          (ascPochhammer ℂ s).eval a / ((ascPochhammer ℂ s).eval b * (s ! : ℂ)) * z ^ s) =O[
      cobounded ℂ ⊓ 𝓟 {b : ℂ | ∀ k : ℕ, δ ≤ ‖b + k‖}] fun b => (b ^ n)⁻¹ := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, max δ (4 * ‖z‖) ≤ L := exists_nat_ge _
  have hδL : δ ≤ L := (le_max_left _ _).trans hL
  have hzL : 4 * ‖z‖ ≤ L := (le_max_right _ _).trans hL
  set C : ℝ := 2 ^ (⌈‖a‖⌉₊ + 2 * n) * ‖z‖ ^ n * (L / δ) ^ (2 * L)
  refine IsBigO.of_bound (2 * C) ?_
  have h1 : ∀ᶠ b in cobounded ℂ, (2 * n : ℝ) ≤ ‖b‖ :=
    tendsto_norm_cobounded_atTop.eventually_ge_atTop _
  filter_upwards [mem_inf_of_left h1, mem_inf_of_right (mem_principal_self _)] with b hb hbS
  have hbS : ∀ k : ℕ, δ ≤ ‖b + k‖ := hbS
  have hsum : HasSum (fun s : ℕ =>
      (ascPochhammer ℂ s).eval a / ((ascPochhammer ℂ s).eval b * (s ! : ℂ)) * z ^ s)
      (Gamma b * regularizedHGFun {a} {b} z) := by
    simpa only [Gamma_mul_regularizedHGFunCoeff_mul_pow hδ hbS] using
      (hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).mul_left (Gamma b)
  have htail := (hasSum_nat_add_iff' n).2 hsum
  refine (htail.norm_le_of_bounded (hasSum_geometric_two.mul_left (C / ‖b‖ ^ n))
    fun m => norm_kummer_term_add_le hδ hbS hδL hzL hb m).trans_eq ?_
  rw [norm_inv, norm_pow]
  ring

/-- If every factor `b + k` satisfies `‖b‖ ≤ ‖b + k‖` and `k + 1 ≤ ‖b + k‖`, the ratio
`(a)ₛ / (b)ₛ` differs from `2⁻ˢ` by at most `s (s + K) (1 + K)ˢ / ‖b‖`, where `K = ‖2a - b‖`. -/
private theorem norm_ascPochhammer_div_sub_half_pow_mul_le {a b : ℂ}
    (hb : ∀ k : ℕ, ‖b‖ ≤ ‖b + k‖ ∧ (k : ℝ) + 1 ≤ ‖b + k‖) (s : ℕ) :
    ‖(ascPochhammer ℂ s).eval a / (ascPochhammer ℂ s).eval b - (1 / 2) ^ s‖ * ‖b‖ ≤
      s * (s + ‖2 * a - b‖) * (1 + ‖2 * a - b‖) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    set K := ‖2 * a - b‖
    obtain ⟨hbs, hbs1⟩ := hb s
    have hne : b + s ≠ 0 := norm_pos_iff.1 (by linarith)
    set x := (a + s) / (b + s)
    set r := (ascPochhammer ℂ s).eval a / (ascPochhammer ℂ s).eval b
    have hK0 : 0 ≤ K := norm_nonneg _
    have hnum : ‖2 * a - b + s‖ ≤ K + s := (norm_add_le _ _).trans_eq (by simp [K])
    have hx : x - 1 / 2 = (2 * a - b + s) / (2 * (b + s)) := by
      simp only [x]
      field_simp
      ring
    have hx1 : ‖x - 1 / 2‖ * ‖b‖ ≤ (s + K) / 2 := by
      rw [hx, norm_div, norm_mul, Complex.norm_two, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg b, norm_nonneg (2 * a - b + s)]
    have hx2 : ‖x‖ ≤ 1 + K := by
      have h : ‖x - 1 / 2‖ ≤ (s + K) / (2 * (s + 1)) := by
        rw [hx, norm_div, norm_mul, Complex.norm_two]
        exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
      have h' : (s + K) / (2 * (s + 1)) ≤ (1 + K) / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg (2 * a - b)]
      calc ‖x‖ = ‖(x - 1 / 2) + 1 / 2‖ := by ring_nf
        _ ≤ ‖x - 1 / 2‖ + 1 / 2 := (norm_add_le _ _).trans (by norm_num)
        _ ≤ 1 + K := by linarith [norm_nonneg (2 * a - b)]
    have hsplit : (ascPochhammer ℂ (s + 1)).eval a / (ascPochhammer ℂ (s + 1)).eval b -
        (1 / 2) ^ (s + 1) = (r - (1 / 2) ^ s) * x + (1 / 2) ^ s * (x - 1 / 2) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm]
      ring
    have hX : 1 ≤ (1 + K) ^ (s + 1) := one_le_pow₀ (by linarith [norm_nonneg (2 * a - b)])
    have hhalf : ‖((1 : ℂ) / 2) ^ s‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (by norm_num)
    rw [hsplit]
    calc ‖(r - (1 / 2) ^ s) * x + (1 / 2) ^ s * (x - 1 / 2)‖ * ‖b‖
        ≤ (‖(r - (1 / 2) ^ s) * x‖ + ‖(1 / 2) ^ s * (x - 1 / 2)‖) * ‖b‖ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ = (‖r - (1 / 2) ^ s‖ * ‖b‖) * ‖x‖ + ‖((1 : ℂ) / 2) ^ s‖ * (‖x - 1 / 2‖ * ‖b‖) := by
          rw [norm_mul, norm_mul]
          ring
      _ ≤ (s * (s + K) * (1 + K) ^ s) * (1 + K) + 1 * ((s + K) / 2) := by
          gcongr
      _ ≤ ((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) + K) * (1 + K) ^ (s + 1) := by
          push_cast
          rw [pow_succ] at hX ⊢
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * s + 1 + K) (sub_nonneg.2 hX)]

/-- If every factor `b + k` satisfies `‖b‖ ≤ ‖b + k‖` and `k + 1 ≤ ‖b + k‖`, then for `‖z‖ ≤ R`,
`M(a, b, z) = Γ(b) 𝐌(a, b, z)` differs from `e^{z/2}` by at most
`(K + 1) e^{4 (1 + K) R} / ‖b‖`, where `K = ‖2a - b‖`. -/
private theorem norm_Gamma_mul_regularizedHGFun_sub_exp_le {a b z : ℂ} {R : ℝ}
    (hb : ∀ k : ℕ, ‖b‖ ≤ ‖b + k‖ ∧ (k : ℝ) + 1 ≤ ‖b + k‖) (hz : ‖z‖ ≤ R) :
    ‖Gamma b * regularizedHGFun {a} {b} z - exp (z / 2)‖ ≤
      (‖2 * a - b‖ + 1) / ‖b‖ * Real.exp (4 * (1 + ‖2 * a - b‖) * R) := by
  set K := ‖2 * a - b‖
  have hK0 : 0 ≤ K := norm_nonneg _
  have hb0 : 0 < ‖b‖ := by
    have h0 := (hb 0).2
    rw [Nat.cast_zero, Nat.cast_zero, add_zero, zero_add] at h0
    linarith
  have hM : HasSum (fun s : ℕ => (ascPochhammer ℂ s).eval a /
      ((ascPochhammer ℂ s).eval b * (s ! : ℂ)) * z ^ s) (Gamma b * regularizedHGFun {a} {b} z) := by
    simpa only [Gamma_mul_regularizedHGFunCoeff_mul_pow one_pos fun k => (hb k).2.trans' (by
      linarith [k.cast_nonneg (α := ℝ)])] using
      (hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).mul_left (Gamma b)
  have hE : HasSum (fun s : ℕ => (z / 2) ^ s / (s ! : ℂ)) (exp (z / 2)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (z / 2)
  have hER : HasSum (fun s : ℕ => (4 * (1 + K) * R) ^ s / (s ! : ℝ))
      (Real.exp (4 * (1 + K) * R)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine (hM.sub hE).norm_le_of_bounded (hER.mul_left ((K + 1) / ‖b‖)) fun s => ?_
  have heq : (ascPochhammer ℂ s).eval a / ((ascPochhammer ℂ s).eval b * (s ! : ℂ)) * z ^ s -
      (z / 2) ^ s / (s ! : ℂ) = ((ascPochhammer ℂ s).eval a / (ascPochhammer ℂ s).eval b -
        (1 / 2) ^ s) * (z ^ s / (s ! : ℂ)) := by ring
  rw [heq, norm_mul, norm_div, norm_pow, RCLike.norm_natCast]
  have hDs : ‖(ascPochhammer ℂ s).eval a / (ascPochhammer ℂ s).eval b - (1 / 2) ^ s‖ ≤
      s * (s + K) * (1 + K) ^ s / ‖b‖ := by
    rw [le_div_iff₀ hb0]
    exact norm_ascPochhammer_div_sub_half_pow_mul_le hb s
  have hs2 : (s : ℝ) ≤ 2 ^ s := by exact_mod_cast s.lt_two_pow_self.le
  have h1 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hpoly : (s : ℝ) * (s + K) ≤ (K + 1) * 4 ^ s := by
    have h4 : (4 : ℝ) ^ s = 2 ^ s * 2 ^ s := by rw [← mul_pow]; norm_num
    rw [h4]
    have h2 : (s : ℝ) + K ≤ (K + 1) * 2 ^ s := by nlinarith
    nlinarith [mul_le_mul hs2 h2 (by positivity) (by positivity)]
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hzR : ‖z‖ ^ s ≤ R ^ s := pow_le_pow_left₀ (norm_nonneg z) hz s
  calc ‖(ascPochhammer ℂ s).eval a / (ascPochhammer ℂ s).eval b - (1 / 2) ^ s‖ *
        (‖z‖ ^ s / (s ! : ℝ)) ≤ (s * (s + K) * (1 + K) ^ s / ‖b‖) * (R ^ s / (s ! : ℝ)) := by
        gcongr
    _ ≤ ((K + 1) * 4 ^ s * (1 + K) ^ s / ‖b‖) * (R ^ s / (s ! : ℝ)) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-- DLMF 13.20.1 with an explicit uniform constant: for fixed `κ` and `R`, there is `C` with
`‖μ‖ ‖M_{κ,μ}(z) - z^{1/2 + μ}‖ ≤ C ‖z^{1/2 + μ}‖` for all `μ` with `0 ≤ re μ` and all `‖z‖ ≤ R`.
Thus `M_{κ,μ}(z) = z^{1/2 + μ} (1 + O(μ⁻¹))` as `μ → ∞` in the closed right half-plane, uniformly
for `‖z‖ ≤ R`. -/
theorem exists_norm_mul_norm_whittakerM_sub_cpow_le (κ : ℂ) (R : ℝ) :
    ∃ C : ℝ, ∀ μ z : ℂ, 0 ≤ μ.re → ‖z‖ ≤ R →
      ‖μ‖ * ‖whittakerM κ μ z - z ^ (1 / 2 + μ)‖ ≤ C * ‖z ^ (1 / 2 + μ)‖ := by
  set K := 2 * ‖κ‖
  refine ⟨Real.exp (R / 2) * ((K + 1) * Real.exp (4 * (1 + K) * R)), fun μ z hμ hz => ?_⟩
  set a := 1 / 2 + μ - κ
  set b := 1 + 2 * μ
  have hK : ‖2 * a - b‖ = K := by
    simp only [a, b, K]
    rw [show 2 * (1 / 2 + μ - κ) - (1 + 2 * μ) = -(2 * κ) by ring, norm_neg, norm_mul,
      Complex.norm_two]
  -- Norms on the right half-plane only grow under a nonnegative real shift.
  have hshift : ∀ w : ℂ, 0 ≤ w.re → ∀ y : ℝ, 0 ≤ y → ‖w‖ ≤ ‖w + y‖ := fun w hw y hy => by
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [normSq_apply, add_re, ofReal_re, add_im, ofReal_im, add_zero]
    nlinarith
  have hb : ∀ k : ℕ, ‖b‖ ≤ ‖b + k‖ ∧ (k : ℝ) + 1 ≤ ‖b + k‖ := fun k => by
    have hre : (k : ℝ) + 1 ≤ (b + k).re := by
      simp only [b, add_re, one_re, mul_re]; norm_num; linarith
    exact ⟨by simpa using hshift b (by simp only [b]; norm_num; linarith) k k.cast_nonneg,
      hre.trans (re_le_norm _)⟩
  have hμb : ‖μ‖ ≤ ‖b‖ := by
    have h := hshift (2 * μ) (by norm_num; linarith) 1 zero_le_one
    rw [norm_mul, Complex.norm_two] at h
    simp only [b, add_comm (1 : ℂ)]
    push_cast at h
    linarith [norm_nonneg μ]
  have hb0 : ‖b‖ ≠ 0 := (zero_lt_one.trans_le (by simpa using (hb 0).2)).ne'
  have hD := norm_Gamma_mul_regularizedHGFun_sub_exp_le (a := a) hb hz
  rw [hK] at hD
  have hfac : whittakerM κ μ z - z ^ (1 / 2 + μ) =
      z ^ (1 / 2 + μ) * exp (-(z / 2)) * (Gamma b * regularizedHGFun {a} {b} z - exp (z / 2)) := by
    have h1 : exp (-(z / 2)) * exp (z / 2) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [whittakerM_def]
    linear_combination z ^ (1 / 2 + μ) * h1
  have hexp : ‖exp (-(z / 2))‖ ≤ Real.exp (R / 2) := by
    rw [norm_exp]
    refine Real.exp_le_exp.2 ?_
    have := abs_le.1 (abs_re_le_norm z)
    simp only [neg_re, div_ofNat_re]
    linarith
  have hμD : ‖μ‖ * ‖Gamma b * regularizedHGFun {a} {b} z - exp (z / 2)‖ ≤
      (K + 1) * Real.exp (4 * (1 + K) * R) := by
    calc _ ≤ ‖b‖ * ((K + 1) / ‖b‖ * Real.exp (4 * (1 + K) * R)) := by gcongr
      _ = _ := by field_simp
  calc ‖μ‖ * ‖whittakerM κ μ z - z ^ (1 / 2 + μ)‖ = ‖z ^ (1 / 2 + μ)‖ * ‖exp (-(z / 2))‖ *
        (‖μ‖ * ‖Gamma b * regularizedHGFun {a} {b} z - exp (z / 2)‖) := by
        rw [hfac, norm_mul, norm_mul]
        ring
    _ ≤ ‖z ^ (1 / 2 + μ)‖ * Real.exp (R / 2) * ((K + 1) * Real.exp (4 * (1 + K) * R)) := by
        gcongr
    _ = _ := by ring

end Complex
