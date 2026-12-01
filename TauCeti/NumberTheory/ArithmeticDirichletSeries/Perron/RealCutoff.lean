/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Endpoint
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.HalfInterval
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Increment
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharp Perron truncation at real cutoffs

For coefficients dominated by von Mangoldt, the error bound at a half-integer transfers to the
truncated Perron integral at the actual real cutoff, with the right edge held fixed. This allows
a contour shift at the original cutoff: the residue terms need no change of argument. The sum
is inclusive even at an integer cutoff.

The truncation scale is the one used in Davenport, *Multiplicative Number Theory*, 3rd ed., §17.
-/

public section

open Complex Finset Set
open scoped Real ArithmeticFunction

namespace TauCeti

private theorem midpoint_perron_budget {B T : ℝ} (hB : 0 ≤ B) (hT : 0 < T) (m : ℕ)
    (hm : 0 < m) :
    let y : ℝ := (m : ℝ) + 1 / 2
    let A := 1 + Real.log (2 * y)
    let c := 1 + A⁻¹
    y ^ c / (π * T * Real.log 2) * (A + B) +
        Real.log (2 * y) * 2 ^ c * (2 * (2 * y)) / (π * T) * (2 * A) +
        Real.log (max 1 y) / 2 ≤
      (Real.exp 1 * (1 + B) / (π * Real.log 2) + 32) * y * A ^ 2 / T + A := by
  intro y A c
  have hy : 1 ≤ y := by
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    dsimp only [y]
    linarith
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have h2y : 1 ≤ 2 * y := by linarith
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.log_nonneg h2y)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hlog : Real.log y ≤ A := by
    have := Real.log_le_log hy₀ (by linarith : y ≤ 2 * y)
    dsimp only [A]
    linarith
  have hpow : y ^ c ≤ y * Real.exp 1 := by
    rw [Real.rpow_add hy₀, Real.rpow_one, Real.rpow_def_of_pos hy₀, ← div_eq_mul_inv]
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
  have hlog₂ : Real.log (2 * y) ≤ A := by dsimp [A]; linarith
  rw [max_eq_right hy]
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
    {m : ℕ} (hm : 0 < m) {f : ℕ → ℂ} (hf : ∀ n, 0 < n → ‖f n‖ ≤ Λ n) :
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
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hy : 0 < y := by dsimp [y]; linarith
  have hyfloor : ⌊y⌋₊ = m := (Nat.floor_eq_iff hy.le).mpr (by dsimp [y]; constructor <;> linarith)
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.log_nonneg (by dsimp [y]; linarith))
  have hc : 1 < c := lt_add_of_pos_right _ (inv_pos.mpr (zero_lt_one.trans_le hA))
  have hm₂ : ((2 * m + 1 : ℕ) : ℝ) = 2 * y := by dsimp [y]; push_cast; ring
  have hmid := norm_truncatedPerron_LSeries_sub_tsum_step_halfNat_le
    (m := 2 * m + 1) (by omega) hc hT hg
  dsimp only at hmid
  rw [hm₂, mul_div_cancel_left₀ _ two_ne_zero, tsum_mul_perronStep_div_eq_sum_Ioc_sub g hy,
    hyfloor, ite_eq_right (by dsimp [y]; linarith), sub_zero,
    sum_congr rfl (fun n hn ↦ hfg (mem_Ioc.mp hn).1.ne')] at hmid
  simp only [LSeries_congr hfg] at hmid
  refine hmid.trans (le_trans ?_ (midpoint_perron_budget hB hT m hm))
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hζ (by positivity)) le_rfl) le_rfl

/-- The truncated Perron integral at `x` approximates the inclusive sum up to `⌊x⌋₊`, uniformly
for coefficients bounded by von Mangoldt. The line uses the midpoint of the unit interval
containing `x`. The estimate holds through heights `T ≤ x`, and includes integer cutoffs. -/
theorem exists_norm_truncatedPerron_LSeries_sub_sum_at_real_cutoffs_le :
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
    dsimp only [A]
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    refine le_add_of_nonneg_right (Real.log_nonneg ?_)
    dsimp only [y, m] at hm' ⊢
    linarith only [hm']
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hζ' := hζ (inv_pos.mpr hA₀) (inv_le_one_of_one_le₀ hA)
  rw [inv_inv, ← ofReal_one, ← ofReal_add] at hζ'
  let P (u : ℝ) := ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
    LSeries f ((c : ℂ) + t * I) * perronIntegrand u c t
  have hmid : ‖P y - ∑ n ∈ Ioc 0 m, f n‖ ≤ E * y * A ^ 2 / T + A :=
    norm_midpoint_perron_sub_sum_le hB hT hm hf hζ'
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

end TauCeti
