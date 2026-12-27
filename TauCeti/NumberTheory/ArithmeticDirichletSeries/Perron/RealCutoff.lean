/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.Basic
import TauCeti.Analysis.MellinTransform.EdgeBounds
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Endpoint
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.HalfInterval
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Increment
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Vertical
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharp Perron truncation at real cutoffs

For coefficients dominated by von Mangoldt, the error bound at a half-integer transfers to the
truncated Perron integral at the actual real cutoff, with the right edge held fixed. This allows
a contour shift at the original cutoff: the residue terms need no change of argument. The sum
is inclusive even at an integer cutoff.

For a holomorphic continuation bounded by `M` up to height `x`, move the line to
`σ ∈ [1/2, 1]`. The vertical integral of the absolute kernel is logarithmic in the
height, giving the bound `O(log² x + M x^σ log x)` for the sharp sum.

The truncation scale is the one used in Davenport, *Multiplicative Number Theory*, 3rd ed., §17.
-/

public section

open Complex Finset Set
open scoped Real ArithmeticFunction

namespace TauCeti

private theorem two_mul_halfNat_eq_natCast (m : ℕ) :
    2 * ((m : ℝ) + 1 / 2) = ((2 * m + 1 : ℕ) : ℝ) := by
  push_cast
  ring

private theorem midpoint_perron_budget {B T : ℝ} (hB : 0 ≤ B) (hT : 0 < T) (m : ℕ) :
    let y : ℝ := (m : ℝ) + 1 / 2
    let A := 1 + Real.log (2 * y)
    let c := 1 + A⁻¹
    y ^ c / (π * T * Real.log 2) * (A + B) +
        Real.log (2 * y) * 2 ^ c * (2 * (2 * y)) / (π * T) * (2 * A) +
        Real.log (max 1 y) / 2 ≤
      (Real.exp 1 * (1 + B) / (π * Real.log 2) + 32) * y * A ^ 2 / T + A := by
  intro y A c
  have hy : 0 < y := by dsimp only [y]; positivity
  have hA : 1 ≤ A := by
    simpa only [A, y, two_mul_halfNat_eq_natCast] using
      le_add_of_nonneg_right (a := (1 : ℝ)) (Real.log_natCast_nonneg (2 * m + 1))
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hlog₂ : Real.log (2 * y) ≤ A := le_add_of_nonneg_left zero_le_one
  have hlog : Real.log y ≤ A := (Real.log_le_log hy (by linarith)).trans hlog₂
  have hpow : y ^ c ≤ y * Real.exp 1 := by
    rw [Real.rpow_add hy, Real.rpow_one, Real.rpow_def_of_pos hy, ← div_eq_mul_inv]
    gcongr
    exact (div_le_one hA₀).mpr hlog
  have hc : c ≤ 2 := by dsimp [c]; linarith [inv_le_one_of_one_le₀ hA]
  have htwo : (2 : ℝ) ^ c ≤ 4 := by
    calc
      (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
      _ = 4 := by rw [Real.rpow_two]; norm_num
  have hAB : A + B ≤ (1 + B) * A ^ 2 := by
    have hsq : 1 ≤ A ^ 2 := one_le_pow₀ hA
    nlinarith only [mul_nonneg hB (sub_nonneg.mpr hsq), mul_nonneg hA₀.le (sub_nonneg.mpr hA)]
  have hmax : Real.log (max 1 y) ≤ A := by
    have h2y : 1 ≤ 2 * y := by dsimp only [y]; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Real.log_le_log (zero_lt_one.trans_le (le_max_left ..))
      (max_le h2y (by linarith))).trans hlog₂
  calc
    _ ≤ y * Real.exp 1 / (π * T * Real.log 2) * ((1 + B) * A ^ 2) +
        A * 4 * (2 * (2 * y)) / (π * T) * (2 * A) + A := by
      refine add_le_add (add_le_add ?_ ?_) (by linarith)
      · gcongr
      · gcongr
    _ ≤ _ := by
      have hp : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
      have hn : 0 ≤ (32 : ℝ) * y * A ^ 2 / T := by positivity
      have h := div_le_self hn hp
      convert add_le_add (add_le_add_left h
        (Real.exp 1 * (1 + B) / (π * Real.log 2) * y * A ^ 2 / T)) (le_refl A) using 1 <;>
        ring

-- At the midpoint the Perron step has no half-weight, so its sum is exactly inclusive.
private theorem norm_midpoint_perron_sub_sum_le {B T : ℝ} (hB : 0 ≤ B) (hT : 0 < T)
    {m : ℕ} {f : ℕ → ℂ} (hf : ∀ n, 0 < n → ‖f n‖ ≤ Λ n) :
    let y : ℝ := (m : ℝ) + 1 / 2
    let A := 1 + Real.log (2 * y)
    let c := 1 + A⁻¹
    (-(logDeriv riemannZeta (c : ℂ)).re ≤ A + B) →
    ‖(((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
        LSeries f ((c : ℂ) + t * I) * perronIntegrand y c t) -
        ∑ n ∈ Ioc 0 m, f n‖ ≤
      (Real.exp 1 * (1 + B) / (π * Real.log 2) + 32) * y * A ^ 2 / T + A := by
  intro y A c hζ
  let g := Function.update f 0 0
  have hfg {n : ℕ} (hn : n ≠ 0) : g n = f n := by simp [g, hn]
  have hg (n : ℕ) : ‖g n‖ ≤ Λ n := by
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [g]
    · rw [hfg hn.ne']
      exact hf n hn
  have hy : 0 < y := by dsimp only [y]; positivity
  have hyfloor : ⌊y⌋₊ = m := (Nat.floor_eq_iff hy.le).mpr (by dsimp [y]; constructor <;> linarith)
  have hym : y ≠ (m : ℝ) := (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hstep : ∑' n : ℕ, g n * perronStep (y / n) = ∑ n ∈ Ioc 0 m, f n := by
    calc
      _ = ∑ n ∈ Ioc 0 m, g n := by
        simpa only [hyfloor, ite_eq_right hym, sub_zero] using
          tsum_mul_perronStep_div_eq_sum_Ioc_sub g hy
      _ = _ := sum_congr rfl fun n hn ↦ hfg (mem_Ioc.mp hn).1.ne'
  have hA : 1 ≤ A := by
    simpa only [A, y, two_mul_halfNat_eq_natCast] using
      le_add_of_nonneg_right (a := (1 : ℝ)) (Real.log_natCast_nonneg (2 * m + 1))
  have hc : 1 < c := lt_add_of_pos_right _ (inv_pos.mpr (zero_lt_one.trans_le hA))
  have hy_double : ((2 * m + 1 : ℕ) : ℝ) = 2 * y := (two_mul_halfNat_eq_natCast m).symm
  have hmid := norm_truncatedPerron_LSeries_sub_tsum_step_halfNat_le
    (m := 2 * m + 1) (by omega) hc hT hg
  dsimp only at hmid
  rw [hy_double, mul_div_cancel_left₀ _ two_ne_zero] at hmid
  simp only [hstep, LSeries_congr hfg] at hmid
  refine hmid.trans (le_trans ?_ (midpoint_perron_budget hB hT m))
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hζ (by positivity)) le_rfl) le_rfl

/-- The truncated Perron integral at `x` approximates the inclusive sum up to `⌊x⌋₊`, uniformly
for coefficients bounded by von Mangoldt. The line uses the midpoint of the unit interval
containing `x`. The estimate holds through heights `T ≤ x`, and includes integer cutoffs. -/
theorem exists_norm_truncatedPerron_LSeries_sub_sum_Ioc_floor_le :
    ∃ C > (0 : ℝ), ∀ (f : ℕ → ℂ), (∀ n, 0 < n → ‖f n‖ ≤ Λ n) →
      ∀ {x T : ℝ}, 1 ≤ x → 0 < T → T ≤ x →
      let y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
      let A := 1 + Real.log (2 * y)
      let c := 1 + A⁻¹
      ‖(((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
          LSeries f ((c : ℂ) + t * I) * perronIntegrand x c t) -
          ∑ n ∈ Ioc 0 ⌊x⌋₊, f n‖ ≤ C * x * A ^ 2 / T := by
  obtain ⟨B, hB, hζ⟩ := exists_neg_re_logDeriv_riemannZeta_one_add_le
  obtain ⟨D, hD, hinc⟩ := exists_norm_truncatedPerron_LSeries_sub_le_on_Icc_natCast_add_one
  let E := Real.exp 1 * (1 + B) / (π * Real.log 2) + 32
  refine ⟨2 * E + D + 1, by dsimp [E]; positivity, ?_⟩
  intro f hf x T hx hT hTx y A c
  let m := ⌊x⌋₊
  have hm : 0 < m := Nat.le_floor (n := 1) (by simpa only [Nat.cast_one] using hx)
  have hmₓ : (m : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  have hxₘ : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hyₘ : (m : ℝ) ≤ y ∧ y < (m : ℝ) + 1 := by dsimp [y, m]; constructor <;> linarith
  have hA : 1 ≤ A := by
    simpa only [A, y, two_mul_halfNat_eq_natCast] using
      le_add_of_nonneg_right (a := (1 : ℝ)) (Real.log_natCast_nonneg (2 * m + 1))
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hζ' := hζ (inv_pos.mpr hA₀) (inv_le_one_of_one_le₀ hA)
  rw [inv_inv, ← ofReal_one, ← ofReal_add] at hζ'
  let P (u : ℝ) := ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
    LSeries f ((c : ℂ) + t * I) * perronIntegrand u c t
  have hmid : ‖P y - ∑ n ∈ Ioc 0 m, f n‖ ≤ E * y * A ^ 2 / T + A :=
    norm_midpoint_perron_sub_sum_le hB hT hf hζ'
  have hinc' : ‖P x - P y‖ ≤ D * |x - y| * A ^ 2 :=
    hinc hf hm ⟨hmₓ, hxₘ.le⟩ ⟨hyₘ.1, hyₘ.2.le⟩ hT.le (by linarith)
  have hdist : |x - y| ≤ 1 := by rw [abs_le]; exact ⟨by linarith [hyₘ.2], by linarith [hyₘ.1]⟩
  have hxy : y ≤ 2 * x := by linarith [hyₘ.2]
  have hX : A ^ 2 ≤ x * A ^ 2 / T := (le_div_iff₀ hT).mpr <| by
    rw [mul_comm (A ^ 2) T]
    exact mul_le_mul_of_nonneg_right hTx (sq_nonneg A)
  have hA₂ : A ≤ A ^ 2 := le_self_pow₀ hA two_ne_zero
  have hE : 0 ≤ E := by dsimp [E]; positivity
  calc
    _ ≤ D * |x - y| * A ^ 2 + (E * y * A ^ 2 / T + A) := by
      simpa only [sub_add_sub_cancel] using norm_add_le_of_le hinc' hmid
    _ ≤ D * (x * A ^ 2 / T) + (E * (2 * x) * A ^ 2 / T + x * A ^ 2 / T) := by
      refine add_le_add ?_ (add_le_add ?_ (hA₂.trans hX))
      · -- Pay for the bounded movement using `T ≤ x`.
        calc _ ≤ D * 1 * A ^ 2 := by gcongr
          _ ≤ _ := by rw [mul_one]; gcongr
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hE) (sq_nonneg A)) hT.le
    _ = _ := by ring

private theorem norm_integral_mul_perronIntegrand_left_le {F : ℂ → ℂ} {x σ M : ℝ}
    (hx : 3 ≤ x) (hσ : 1 / 2 ≤ σ) (hM : 0 ≤ M)
    (hF : ∀ t ∈ Icc (-x) x, ‖F (σ + t * I)‖ ≤ M) :
    ‖∫ t in -x..x, F (σ + t * I) * perronIntegrand x σ t‖ ≤
      8 * M * x ^ σ * Real.log x := by
  have hx₀ : 0 < x := by linarith
  have hσ₀ : 0 < σ := by linarith
  simp_rw [perronIntegrand_def]
  refine (norm_intervalIntegral_vertical_le (f := fun s ↦ F s * ((x : ℂ) ^ s / s))
    (K := M * x ^ σ) hσ₀ hx₀.le ?_).trans ?_
  · intro t ht
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx₀, ← mul_div_assoc]
    simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hF t ht)
      (by positivity)) (norm_nonneg _)
  · have hd : x / σ ≤ 2 * x := (div_le_iff₀ hσ₀).mpr (by nlinarith)
    have he := Real.log_le_log (show 0 < 1 + x / σ by positivity)
      (show 1 + x / σ ≤ x ^ 2 by nlinarith)
    rw [Real.log_pow, Nat.cast_ofNat] at he
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ M * x ^ σ by positivity)]

-- At full height the horizontal edges cost only O(M), while the left edge
-- costs O(M x^σ log x). The multiplier need only be controlled up to height x.
private theorem norm_integral_mul_perronIntegrand_le_at_height_self {F : ℂ → ℂ}
    {x σ c M : ℝ} (hx : 3 ≤ x) (hσ : 1 / 2 ≤ σ) (hσc : σ ≤ c)
    (hpow : x ^ c ≤ x * Real.exp 1)
    (hF : ∀ s : ℂ, σ ≤ s.re → |s.im| ≤ x → DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M) :
    ‖∫ t in -x..x, F (c + t * I) * perronIntegrand x c t‖ ≤
      (8 + 4 * Real.exp 1) * M * x ^ σ * Real.log x := by
  have hx₁ : 1 < x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hσ₀ : 0 < σ := by linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hF σ (by simp) (by simpa using hx₀.le)).2
  have hlog := (Real.one_lt_log_of_three_le hx).le
  have hedges := norm_integral_mul_perronIntegrand_sub_integral_le_of_differentiableOn
    (F := F) hx₁ hσ₀ hσc hx₀ (fun s hs ↦ ((hF s (mem_reProdIm.mp hs).1.1
      (abs_le.mpr (mem_reProdIm.mp hs).2)).1).differentiableWithinAt)
    (fun s hs ht ↦ (hF s hs.1 ht.le).2)
  have hleft := norm_integral_mul_perronIntegrand_left_le (F := F) hx hσ hM
    (fun t ht ↦ (hF _ (by simp) (by simpa using abs_le.mpr ht)).2)
  have hinv := inv_le_one_of_one_le₀ hlog
  have hsum : (Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2 ≤ 2 := by
    nlinarith [inv_nonneg.mpr (zero_le_one.trans hlog)]
  refine (norm_le_norm_sub_add ..).trans ((add_le_add hedges hleft).trans ?_)
  calc
    _ ≤ 2 * (M / x * (x * Real.exp 1 * 2)) + 8 * M * x ^ σ * Real.log x := by
      gcongr
    _ = 4 * Real.exp 1 * M + 8 * M * x ^ σ * Real.log x := by field_simp; ring
    _ ≤ _ := by
      have hp := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx₁.le hσ₀.le) hlog
      linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 4 * Real.exp 1 * M by positivity)]

/-- Suppose `‖f n‖ ≤ Λ n` for positive n, and F continues the Dirichlet series of f
holomorphically with `‖F‖ ≤ M` on `σ ≤ Re s`, `|Im s| ≤ x`, where `1/2 ≤ σ ≤ 1` and
`3 ≤ x`. Then the sum through `⌊x⌋₊` has norm at most
`C log² x + (8 + 4e) M x^σ log x`, with C uniform in f, F, σ and M. -/
theorem exists_norm_sum_Ioc_floor_le_of_eq_LSeries_of_differentiableAt :
    ∃ C > (0 : ℝ), ∀ (f : ℕ → ℂ), (∀ n, 0 < n → ‖f n‖ ≤ Λ n) →
      ∀ (F : ℂ → ℂ), (∀ s : ℂ, 1 < s.re → LSeries f s = F s) →
      ∀ {x σ M : ℝ}, 3 ≤ x → 1 / 2 ≤ σ → σ ≤ 1 →
        (∀ s : ℂ, σ ≤ s.re → |s.im| ≤ x → DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M) →
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, f n‖ ≤
          C * Real.log x ^ 2 + (8 + 4 * Real.exp 1) * M * x ^ σ * Real.log x := by
  obtain ⟨C, hC, hperron⟩ := exists_norm_truncatedPerron_LSeries_sub_sum_Ioc_floor_le
  refine ⟨25 * C, by positivity, fun f hf F he {x σ M} hx hσ hσ₁ hF ↦ ?_⟩
  have hx₀ : 0 < x := by linarith
  let A := 1 + Real.log (2 * ((⌊x⌋₊ : ℝ) + 1 / 2))
  let c := 1 + A⁻¹
  obtain ⟨hA, hA₅, hpow⟩ := perron_midpoint_bounds (show 2 ≤ x by linarith)
  have hc : 1 < c := lt_add_of_pos_right _ (inv_pos.mpr (zero_lt_one.trans_le hA))
  have ht := hperron f hf (show 1 ≤ x by linarith) hx₀ le_rfl
  have he' (t : ℝ) : LSeries f (c + t * I) = F (c + t * I) := he _ (by simpa using hc)
  dsimp only [c, A] at he'
  simp only [he'] at ht
  have hcont := norm_integral_mul_perronIntegrand_le_at_height_self hx hσ (hσ₁.trans hc.le)
    hpow hF
  have hnorm : ‖(((2 * π : ℝ) : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  rw [norm_sub_rev] at ht
  refine (norm_le_norm_sub_add ..).trans (add_le_add (ht.trans ?_) ?_)
  · rw [mul_right_comm C, mul_div_cancel_right₀ _ hx₀.ne']
    calc
      _ ≤ C * (5 * Real.log x) ^ 2 := by gcongr
      _ = _ := by ring
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans hcont

end TauCeti
