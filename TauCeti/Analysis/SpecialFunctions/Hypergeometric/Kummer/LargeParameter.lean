/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Kummer functions for a large parameter

For fixed `a`, `z` and `δ > 0`, as `b → ∞` in `{b | ∀ k : ℕ, δ ≤ ‖b + k‖}`, the truncations of the
Kummer series approximate `M(a, b, z) = Γ(b) 𝐌(a, b, z)` (DLMF 13.8.1):
`M(a, b, z) = ∑_{s < n} (a)ₛ zˢ / ((b)ₛ s!) + O(|b|⁻ⁿ)`.
The proof bounds the tail of the series. On the region, `(b)ₛ = (b)ₙ (b + n)ₛ₋ₙ` with
`‖(b)ₙ‖ ≥ (‖b‖ / 2)ⁿ` once `‖b‖ ≥ 2n`, and the factors of `(b + n)ₛ₋ₙ` have norm at least `δ`,
all but at most `2L` of them even at least `L`, for every natural `L ≥ δ`.

## Main results

* `Complex.isBigO_regularizedHGFun_sub_sum_cobounded`: DLMF 13.8.1.
* `Complex.norm_Gamma_mul_regularizedHGFun_sub_exp_le`: a uniform estimate for the difference
  from `exp (z / 2)` when `2a - b` stays bounded and the factors of `(b)ₛ` grow sufficiently fast.
* `Complex.tendsto_Gamma_mul_regularizedHGFun_nhds_exp_div_two`: for fixed complex `c` and `z`,
  the case `a = k`, `b = 2k + c` gives convergence to `exp (z / 2)` as `k → ∞`. This limit is used
  in minimal-solution arguments for the incomplete-gamma continued fractions
  ([DLMF, §8.9](https://dlmf.nist.gov/8.9)).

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
  have hbm := TauCeti.div_pow_mul_pow_le_norm_ascPochhammer_eval hδ.le
    (c := b + n) (m := m) (fun k _ => by simpa [add_assoc] using hbS (n + k)) hδL
  have hsplit : (ascPochhammer ℂ (m + n)).eval b =
      (ascPochhammer ℂ n).eval b * (ascPochhammer ℂ m).eval (b + n) := by
    rw [add_comm m n, TauCeti.ascPochhammer_add_eval]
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
        simp only [two_mul n, div_pow, mul_pow, pow_add]
        field_simp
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
  have hsum := hasSum_Gamma_mul_regularizedHGFun_singleton a z (b := b) fun k =>
    fun he => (norm_pos_iff.1 (hδ.trans_le (hbS k))) (add_eq_zero_iff_eq_neg.mpr he)
  have htail := (hasSum_nat_add_iff' n).2 hsum
  refine (htail.norm_le_of_bounded (hasSum_geometric_two.mul_left (C / ‖b‖ ^ n))
    fun m => norm_kummer_term_add_le hδ hbS hδL hzL hb m).trans_eq ?_
  rw [norm_inv, norm_pow]
  ring

/-- If every factor `b + k` satisfies `‖b‖ ≤ ‖b + k‖` and `k + 1 ≤ ‖b + k‖`, then for `‖z‖ ≤ R`,
`M(a, b, z) = Γ(b) 𝐌(a, b, z)` differs from `e^{z/2}` by at most
`(K + 1) e^{4 (1 + K) R} / ‖b‖`, where `K = ‖2a - b‖`. -/
theorem norm_Gamma_mul_regularizedHGFun_sub_exp_le {a b z : ℂ} {R : ℝ}
    (hb : ∀ k : ℕ, ‖b‖ ≤ ‖b + k‖ ∧ (k : ℝ) + 1 ≤ ‖b + k‖) (hz : ‖z‖ ≤ R) :
    ‖Gamma b * regularizedHGFun {a} {b} z - exp (z / 2)‖ ≤
      (‖2 * a - b‖ + 1) / ‖b‖ * Real.exp (4 * (1 + ‖2 * a - b‖) * R) := by
  set K := ‖2 * a - b‖
  have hK0 : 0 ≤ K := norm_nonneg _
  have hb0 : 0 < ‖b‖ := zero_lt_one.trans_le (by simpa using (hb 0).2)
  have hM := hasSum_Gamma_mul_regularizedHGFun_singleton a z (b := b) fun k =>
    fun he => (norm_pos_iff.1 (hb0.trans_le (hb k).1)) (add_eq_zero_iff_eq_neg.mpr he)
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
    exact TauCeti.norm_ascPochhammer_eval_div_sub_half_pow_mul_le s (fun k _ => hb k)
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

/-- The ordinary Kummer function with upper parameter `k` and lower parameter `2k + c`
converges to `exp (z / 2)` for every fixed pair of complex numbers `c` and `z`. -/
theorem tendsto_Gamma_mul_regularizedHGFun_nhds_exp_div_two (c z : ℂ) :
    Tendsto (fun k : ℕ => Gamma (2 * k + c) *
      regularizedHGFun {(k : ℂ)} {2 * k + c} z) atTop (𝓝 (exp (z / 2))) := by
  have hre : Tendsto (fun k : ℕ => (2 * (k : ℂ) + c).re) atTop atTop := by
    simpa using tendsto_atTop_add_const_right _ c.re
      (tendsto_natCast_atTop_atTop.const_mul_atTop (zero_lt_two' ℝ))
  have hnorm : Tendsto (fun k : ℕ => ‖2 * (k : ℂ) + c‖) atTop atTop :=
    tendsto_atTop_mono (fun _ => re_le_norm _) hre
  have hbound : Tendsto (fun k : ℕ => (‖c‖ + 1) / ‖2 * (k : ℂ) + c‖ *
      Real.exp (4 * (1 + ‖c‖) * ‖z‖)) atTop (𝓝 0) := by
    simpa using (hnorm.const_div_atTop (‖c‖ + 1)).mul_const (Real.exp (4 * (1 + ‖c‖) * ‖z‖))
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hbound)
  filter_upwards [hre.eventually_ge_atTop 1] with k hk
  simpa using norm_Gamma_mul_regularizedHGFun_sub_exp_le (a := k)
    (fun n => ⟨norm_le_norm_add_natCast (zero_le_one.trans hk) n,
      natCast_add_one_le_norm_add_natCast hk n⟩) le_rfl

end Complex
