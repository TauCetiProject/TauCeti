/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Basic
public import TauCeti.Analysis.SpecialFunctions.Appell.Domains
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Data.Nat.Choose.Bounds

/-!
# Absolute convergence of the four Appell series

For all complex parameters, the regularized Appell series `∑_{m,n} c_{m,n} xᵐ yⁿ`
(DLMF 16.13.1–16.13.4) converge absolutely on their domains: the series of `𝐅₁` and `𝐅₃` on the
bidisc `max(‖x‖, ‖y‖) < 1`, that of `𝐅₂` on the simplex `‖x‖ + ‖y‖ < 1`, and that of `𝐅₄` on
`√‖x‖ + √‖y‖ < 1`. Each reciprocal Gamma factor is defined for every bottom parameter and
vanishes when its shifted argument is a nonpositive integer, so no hypothesis on the parameters
is needed.

The proof bounds the coefficients. For every `σ > 1`, `‖(a)ₖ‖ ≤ C σᵏ k!`
(`Complex.exists_norm_ascPochhammer_eval_le`) and `‖1 / Γ(c + k)‖ k! ≤ C σᵏ`
(`Complex.exists_norm_inv_Gamma_add_natCast_mul_factorial_le`), so that the coefficient of `𝐅₁`
is at most `C σ^(3(m+n))`, that of `𝐅₃` too, that of `𝐅₂` at most
`C σ^(3(m+n)) (m+n choose m)` and that of `𝐅₄` at most `C σ^(3(m+n)) (m+n choose m)²`. The binomial
factors are absorbed by `(m+n choose m) uᵐ vⁿ ≤ (u + v)^(m+n)`, with `u = ‖x‖`, `v = ‖y‖` for
`𝐅₂` and, after squaring, `u = √‖x‖`, `v = √‖y‖` for `𝐅₄`; a geometric series in both indices
dominates what remains.

## Main results

* `Complex.exists_norm_appellF1Coeff_le`, `Complex.exists_norm_appellF2Coeff_le`,
  `Complex.exists_norm_appellF3Coeff_le`, `Complex.exists_norm_appellF4Coeff_le`: the coefficient
  bounds.
* `Complex.summable_norm_appellF1Coeff`, `Complex.summable_norm_appellF2Coeff`,
  `Complex.summable_norm_appellF3Coeff`, `Complex.summable_norm_appellF4Coeff`: absolute
  convergence on the domains.

## Attribution

The coefficient bounds follow the classical ones of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/GeneralizedHypergeometric/Appell/Series.lean`
(`exists_norm_appellF1Coeff_le` … `exists_norm_appellF4Coeff_le`), here for the regularized
coefficients at all parameters.

## References

* NIST *Digital Library of Mathematical Functions*, 16.13.1–16.13.4,
  <https://dlmf.nist.gov/16.13>.
* K. Matsumoto, Def. 3.2.1; K. Iwasaki et al., *From Gauss to Painlevé*, Prop. 9.1.1.
-/

public section

open Filter Topology
open scoped Nat

namespace Complex

/-! ### Coefficient bounds -/

/-- For every `σ > 1`, the coefficients of `𝐅₁` satisfy `‖c_{m,n}‖ ≤ C σ^(3(m+n))`. -/
theorem exists_norm_appellF1Coeff_le (a b b' c : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ m n : ℕ, ‖appellF1Coeff a b b' c m n‖ ≤ C * σ ^ (3 * (m + n)) := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_ascPochhammer_eval_le a hσ
  obtain ⟨B, hB, hB'⟩ := exists_norm_ascPochhammer_eval_le b hσ
  obtain ⟨B', hB'0, hB''⟩ := exists_norm_ascPochhammer_eval_le b' hσ
  obtain ⟨G, hG, hG'⟩ := exists_norm_inv_Gamma_add_natCast_mul_factorial_le c hσ
  refine ⟨A * B * B' * G, by positivity, fun m n => ?_⟩
  have hk : (0 : ℝ) < (m + n)! := by positivity
  have hΓ : ‖(Gamma (c + (m + n : ℕ)))⁻¹‖ ≤ G * σ ^ (m + n) / (m + n)! := by
    rw [le_div_iff₀ hk]
    exact hG' _
  rw [appellF1Coeff_def, norm_div]
  simp only [norm_mul, norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ A * σ ^ (m + n) * (m + n)! * (B * σ ^ m * m !) * (B' * σ ^ n * n !) *
        (G * σ ^ (m + n) / (m + n)!) := by gcongr <;> simp only [hA', hB', hB'']
    _ = A * B * B' * G * σ ^ (3 * (m + n)) * (m ! * n !) := by field_simp; ring

/-- For every `σ > 1`, the coefficients of `𝐅₂` satisfy
`‖c_{m,n}‖ ≤ C σ^(3(m+n)) (m+n choose m)`. -/
theorem exists_norm_appellF2Coeff_le (a b b' c c' : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ m n : ℕ,
      ‖appellF2Coeff a b b' c c' m n‖ ≤ C * σ ^ (3 * (m + n)) * (m + n).choose m := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_ascPochhammer_eval_le a hσ
  obtain ⟨B, hB, hB'⟩ := exists_norm_ascPochhammer_eval_le b hσ
  obtain ⟨B', hB'0, hB''⟩ := exists_norm_ascPochhammer_eval_le b' hσ
  obtain ⟨G, hG, hG'⟩ := exists_norm_inv_Gamma_add_natCast_mul_factorial_le c hσ
  obtain ⟨G', hG'0, hG''⟩ := exists_norm_inv_Gamma_add_natCast_mul_factorial_le c' hσ
  refine ⟨A * B * B' * G * G', by positivity, fun m n => ?_⟩
  have hΓ : ‖(Gamma (c + m))⁻¹‖ ≤ G * σ ^ m / m ! := by
    rw [le_div_iff₀ (by positivity)]
    exact hG' _
  have hΓ' : ‖(Gamma (c' + n))⁻¹‖ ≤ G' * σ ^ n / n ! := by
    rw [le_div_iff₀ (by positivity)]
    exact hG'' _
  have hch : ((m + n).choose m : ℝ) * (m ! * n !) = (m + n)! := by
    rw [Nat.choose_symm_add, ← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m n
  rw [appellF2Coeff_def, norm_div]
  simp only [norm_mul, norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ A * σ ^ (m + n) * (m + n)! * (B * σ ^ m * m !) * (B' * σ ^ n * n !) *
        (G * σ ^ m / m !) * (G' * σ ^ n / n !) := by gcongr <;> simp only [hA', hB', hB'']
    _ = A * B * B' * G * G' * σ ^ (3 * (m + n)) * (m + n)! := by field_simp; ring
    _ = _ := by rw [← hch]; ring

/-- For every `σ > 1`, the coefficients of `𝐅₃` satisfy `‖c_{m,n}‖ ≤ C σ^(3(m+n))`. -/
theorem exists_norm_appellF3Coeff_le (a a' b b' c : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ m n : ℕ, ‖appellF3Coeff a a' b b' c m n‖ ≤ C * σ ^ (3 * (m + n)) := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_ascPochhammer_eval_le a hσ
  obtain ⟨A', hA'0, hA''⟩ := exists_norm_ascPochhammer_eval_le a' hσ
  obtain ⟨B, hB, hB'⟩ := exists_norm_ascPochhammer_eval_le b hσ
  obtain ⟨B', hB'0, hB''⟩ := exists_norm_ascPochhammer_eval_le b' hσ
  obtain ⟨G, hG, hG'⟩ := exists_norm_inv_Gamma_add_natCast_mul_factorial_le c hσ
  refine ⟨A * A' * B * B' * G, by positivity, fun m n => ?_⟩
  have hk : (0 : ℝ) < (m + n)! := by positivity
  have hΓ : ‖(Gamma (c + (m + n : ℕ)))⁻¹‖ ≤ G * σ ^ (m + n) / (m + n)! := by
    rw [le_div_iff₀ hk]
    exact hG' _
  have hf : (m ! * n ! : ℝ) ≤ (m + n)! := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add m n)
  rw [appellF3Coeff_def, norm_div]
  simp only [norm_mul, norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ A * σ ^ m * m ! * (A' * σ ^ n * n !) * (B * σ ^ m * m !) * (B' * σ ^ n * n !) *
        (G * σ ^ (m + n) / (m + n)!) := by gcongr <;> simp only [hA', hA'', hB', hB'']
    _ = A * A' * B * B' * G * σ ^ (3 * (m + n)) * (m ! * n !) * ((m ! * n !) / (m + n)!) := by
        field_simp; ring
    _ ≤ A * A' * B * B' * G * σ ^ (3 * (m + n)) * (m ! * n !) * 1 := by
        gcongr
        exact div_le_one_of_le₀ hf hk.le
    _ = _ := by ring

/-- For every `σ > 1`, the coefficients of `𝐅₄` satisfy
`‖c_{m,n}‖ ≤ C σ^(3(m+n)) (m+n choose m)²`. -/
theorem exists_norm_appellF4Coeff_le (a b c c' : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ m n : ℕ,
      ‖appellF4Coeff a b c c' m n‖ ≤ C * σ ^ (3 * (m + n)) * ((m + n).choose m) ^ 2 := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_ascPochhammer_eval_le a hσ
  obtain ⟨B, hB, hB'⟩ := exists_norm_ascPochhammer_eval_le b hσ
  obtain ⟨G, hG, hG'⟩ := exists_norm_inv_Gamma_add_natCast_mul_factorial_le c hσ
  obtain ⟨G', hG'0, hG''⟩ := exists_norm_inv_Gamma_add_natCast_mul_factorial_le c' hσ
  refine ⟨A * B * G * G', by positivity, fun m n => ?_⟩
  have hΓ : ‖(Gamma (c + m))⁻¹‖ ≤ G * σ ^ m / m ! := by
    rw [le_div_iff₀ (by positivity)]
    exact hG' _
  have hΓ' : ‖(Gamma (c' + n))⁻¹‖ ≤ G' * σ ^ n / n ! := by
    rw [le_div_iff₀ (by positivity)]
    exact hG'' _
  have hch : ((m + n).choose m : ℝ) * (m ! * n !) = (m + n)! := by
    rw [Nat.choose_symm_add, ← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m n
  rw [appellF4Coeff_def, norm_div]
  simp only [norm_mul, norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ A * σ ^ (m + n) * (m + n)! * (B * σ ^ (m + n) * (m + n)!) *
        (G * σ ^ m / m !) * (G' * σ ^ n / n !) := by gcongr <;> simp only [hA', hB']
    _ = A * B * G * G' * σ ^ (3 * (m + n)) * ((m + n)! * (m + n)!) / (m ! * n !) := by
        field_simp; ring
    _ = _ := by rw [← hch]; field_simp

/-! ### Absolute convergence -/

/-- DLMF 16.13.1: for all parameters, the series of `𝐅₁` converges absolutely on the bidisc
`max(‖x‖, ‖y‖) < 1`. -/
theorem summable_norm_appellF1Coeff (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    Summable fun p : ℕ × ℕ => ‖appellF1Coeff a b b' c p.1 p.2 * x ^ p.1 * y ^ p.2‖ := by
  rw [mem_appellBidisc] at h
  have ht : max ‖x‖ ‖y‖ < 1 := max_lt h.1 h.2
  have hev : ∀ᶠ σ in 𝓝[>] (1 : ℝ), σ ^ 3 * max ‖x‖ ‖y‖ < 1 :=
    nhdsWithin_le_nhds ((((continuous_pow 3).mul continuous_const).tendsto' 1 (max ‖x‖ ‖y‖)
      (by simp)).eventually (gt_mem_nhds ht))
  obtain ⟨σ, hσt, hσ⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨C, hC, hC'⟩ := exists_norm_appellF1Coeff_le a b b' c hσ
  have h0 : 0 ≤ σ ^ 3 * max ‖x‖ ‖y‖ := by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨m, n⟩ => ?_)
    (((summable_geometric_of_lt_one h0 hσt).mul_of_nonneg (summable_geometric_of_lt_one h0 hσt)
      (fun _ => by positivity) fun _ => by positivity).mul_left C)
  simp only [norm_mul, norm_pow]
  calc _ ≤ C * σ ^ (3 * (m + n)) * max ‖x‖ ‖y‖ ^ m * max ‖x‖ ‖y‖ ^ n := by
        gcongr
        exacts [hC' m n, le_max_left _ _, le_max_right _ _]
    _ = _ := by ring

/-- DLMF 16.13.2: for all parameters, the series of `𝐅₂` converges absolutely on the simplex
`‖x‖ + ‖y‖ < 1`. -/
theorem summable_norm_appellF2Coeff (a b b' c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    Summable fun p : ℕ × ℕ => ‖appellF2Coeff a b b' c c' p.1 p.2 * x ^ p.1 * y ^ p.2‖ := by
  rw [mem_appellSimplex] at h
  have hev : ∀ᶠ σ in 𝓝[>] (1 : ℝ), σ ^ 3 * (‖x‖ + ‖y‖) < 1 :=
    nhdsWithin_le_nhds ((((continuous_pow 3).mul continuous_const).tendsto' 1 ((‖x‖ + ‖y‖))
      (by simp)).eventually (gt_mem_nhds h))
  obtain ⟨σ, hσt, hσ⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨C, hC, hC'⟩ := exists_norm_appellF2Coeff_le a b b' c c' hσ
  have h0 : 0 ≤ σ ^ 3 * (‖x‖ + ‖y‖) := by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨m, n⟩ => ?_)
    (((summable_geometric_of_lt_one h0 hσt).mul_of_nonneg (summable_geometric_of_lt_one h0 hσt)
      (fun _ => by positivity) fun _ => by positivity).mul_left C)
  have hb := TauCeti.choose_mul_pow_mul_pow_le_add_pow (u := σ ^ 3 * ‖x‖) (v := σ ^ 3 * ‖y‖)
    (by positivity) (by positivity) m n
  simp only [norm_mul, norm_pow]
  calc _ ≤ C * σ ^ (3 * (m + n)) * (m + n).choose m * ‖x‖ ^ m * ‖y‖ ^ n := by
        gcongr
        exact hC' m n
    _ = C * ((m + n).choose m * (σ ^ 3 * ‖x‖) ^ m * (σ ^ 3 * ‖y‖) ^ n) := by ring
    _ ≤ C * (σ ^ 3 * ‖x‖ + σ ^ 3 * ‖y‖) ^ (m + n) := by gcongr
    _ = _ := by ring

/-- DLMF 16.13.3: for all parameters, the series of `𝐅₃` converges absolutely on the bidisc
`max(‖x‖, ‖y‖) < 1`. -/
theorem summable_norm_appellF3Coeff (a a' b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    Summable fun p : ℕ × ℕ => ‖appellF3Coeff a a' b b' c p.1 p.2 * x ^ p.1 * y ^ p.2‖ := by
  rw [mem_appellBidisc] at h
  have ht : max ‖x‖ ‖y‖ < 1 := max_lt h.1 h.2
  have hev : ∀ᶠ σ in 𝓝[>] (1 : ℝ), σ ^ 3 * max ‖x‖ ‖y‖ < 1 :=
    nhdsWithin_le_nhds ((((continuous_pow 3).mul continuous_const).tendsto' 1 (max ‖x‖ ‖y‖)
      (by simp)).eventually (gt_mem_nhds ht))
  obtain ⟨σ, hσt, hσ⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨C, hC, hC'⟩ := exists_norm_appellF3Coeff_le a a' b b' c hσ
  have h0 : 0 ≤ σ ^ 3 * max ‖x‖ ‖y‖ := by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨m, n⟩ => ?_)
    (((summable_geometric_of_lt_one h0 hσt).mul_of_nonneg (summable_geometric_of_lt_one h0 hσt)
      (fun _ => by positivity) fun _ => by positivity).mul_left C)
  simp only [norm_mul, norm_pow]
  calc _ ≤ C * σ ^ (3 * (m + n)) * max ‖x‖ ‖y‖ ^ m * max ‖x‖ ‖y‖ ^ n := by
        gcongr
        exacts [hC' m n, le_max_left _ _, le_max_right _ _]
    _ = _ := by ring

/-- DLMF 16.13.4: for all parameters, the series of `𝐅₄` converges absolutely on
`√‖x‖ + √‖y‖ < 1`. -/
theorem summable_norm_appellF4Coeff (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Domain) :
    Summable fun p : ℕ × ℕ => ‖appellF4Coeff a b c c' p.1 p.2 * x ^ p.1 * y ^ p.2‖ := by
  rw [mem_appellF4Domain] at h
  set u := √‖x‖
  set v := √‖y‖
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have ht : (u + v) ^ 2 < 1 := by nlinarith
  have hev : ∀ᶠ σ in 𝓝[>] (1 : ℝ), σ ^ 4 * (u + v) ^ 2 < 1 :=
    nhdsWithin_le_nhds ((((continuous_pow 4).mul continuous_const).tendsto' 1 ((u + v) ^ 2)
      (by simp)).eventually (gt_mem_nhds ht))
  obtain ⟨σ, hσt, hσ⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨C, hC, hC'⟩ := exists_norm_appellF4Coeff_le a b c c' hσ
  have h0 : 0 ≤ σ ^ 4 * (u + v) ^ 2 := by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨m, n⟩ => ?_)
    (((summable_geometric_of_lt_one h0 hσt).mul_of_nonneg (summable_geometric_of_lt_one h0 hσt)
      (fun _ => by positivity) fun _ => by positivity).mul_left C)
  have hb := TauCeti.choose_mul_pow_mul_pow_le_add_pow (u := σ ^ 2 * u) (v := σ ^ 2 * v)
    (by positivity) (by positivity) m n
  have hx : ‖x‖ = u ^ 2 := (Real.sq_sqrt (norm_nonneg x)).symm
  have hy : ‖y‖ = v ^ 2 := (Real.sq_sqrt (norm_nonneg y)).symm
  simp only [norm_mul, norm_pow]
  calc _ ≤ C * σ ^ (3 * (m + n)) * ((m + n).choose m) ^ 2 * ‖x‖ ^ m * ‖y‖ ^ n := by
        gcongr
        exact hC' m n
    _ ≤ C * σ ^ (4 * (m + n)) * ((m + n).choose m) ^ 2 * ‖x‖ ^ m * ‖y‖ ^ n := by
        gcongr
        exacts [hσ.le, by omega]
    _ = C * ((m + n).choose m * (σ ^ 2 * u) ^ m * (σ ^ 2 * v) ^ n) ^ 2 := by
        rw [hx, hy]
        ring
    _ ≤ C * ((σ ^ 2 * u + σ ^ 2 * v) ^ (m + n)) ^ 2 := by gcongr
    _ = _ := by rw [← pow_mul, mul_comm (m + n), pow_mul,
        show (σ ^ 2 * u + σ ^ 2 * v) ^ 2 = σ ^ 4 * (u + v) ^ 2 by ring, pow_add]

/-! ### Sharpness of the simplex on the diagonal -/

/-- At `α = β = β′ = γ = γ′ = 1` the coefficient of `𝐅₂` is the binomial coefficient
`(m+n choose m)`. -/
theorem appellF2Coeff_one (m n : ℕ) : appellF2Coeff 1 1 1 1 1 m n = (m + n).choose m := by
  have hch : ((m + n).choose m : ℂ) * (m ! * n !) = (m + n)! := by
    rw [Nat.choose_symm_add, ← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m n
  rw [appellF2Coeff_def, ascPochhammer_eval_one, ascPochhammer_eval_one, ascPochhammer_eval_one,
    add_comm (1 : ℂ), add_comm (1 : ℂ), Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, ← hch]
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp

/-- The simplex is sharp for `𝐅₂` on the diagonal: at `α = β = β′ = γ = γ′ = 1` and `x = y`, the
terms are `(m+n choose m) xᵐ⁺ⁿ`, and their norms are summable exactly when `‖x‖ < 1/2`. -/
theorem summable_norm_appellF2Coeff_one_iff {x : ℂ} :
    (Summable fun p : ℕ × ℕ => ‖appellF2Coeff 1 1 1 1 1 p.1 p.2 * x ^ p.1 * x ^ p.2‖) ↔
      ‖x‖ < 2⁻¹ := by
  refine ⟨fun h => ?_, fun h => summable_norm_appellF2Coeff 1 1 1 1 1 (by
    rw [mem_appellSimplex]; linarith)⟩
  -- Summing over the antidiagonals `m + n = k` gives the terms `(2‖x‖)ᵏ`, which tend to `0`.
  have hk := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.2 h).sigma' fun k =>
    (hasSum_fintype _).summable
  simp only [tsum_fintype (L := .unconditional _),
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk, Function.comp_def] at hk
  have hterm (k : ℕ) : ∑ q : Finset.antidiagonal k,
      ‖appellF2Coeff 1 1 1 1 1 (q : ℕ × ℕ).1 (q : ℕ × ℕ).2 * x ^ (q : ℕ × ℕ).1 *
        x ^ (q : ℕ × ℕ).2‖ = (2 * ‖x‖) ^ k := by
    rw [Finset.sum_coe_sort (Finset.antidiagonal k) fun q : ℕ × ℕ =>
      ‖appellF2Coeff 1 1 1 1 1 q.1 q.2 * x ^ q.1 * x ^ q.2‖, two_mul, add_pow']
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_antidiagonal] at hq
    rw [appellF2Coeff_one, norm_mul, norm_mul, norm_natCast, norm_pow, norm_pow, nsmul_eq_mul, hq]
    ring
  simp only [hterm] at hk
  by_contra hx
  have h1 : 1 ≤ 2 * ‖x‖ := by linarith
  exact absurd (hk.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)).exists
    (by push Not; exact fun k => one_le_pow₀ h1)

end Complex
