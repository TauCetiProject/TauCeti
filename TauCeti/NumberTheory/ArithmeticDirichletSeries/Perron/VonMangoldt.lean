/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.VonMangoldt

/-!
# Sharp Perron truncation for von Mangoldt coefficients

At the half-integer `y = m + 1/2`, rounding the Perron argument away from the integers does not
change the cutoff `n ≤ m`. For coefficients dominated by the von Mangoldt function, the finite
vertical integral at `c = 1 + 1 / (1 + log (2y))` then has error `O(y (1 + log (2y))² / T)`.
The indices in `[y/2, 2y]` cost a harmonic sum of reciprocal distances to `y`; outside that
interval the logarithm in the Perron bound stays away from zero and the von Mangoldt Dirichlet
series controls the error. The zeta specialization approximates `ψ(x)` with the Perron integral
at `y = ⌊x⌋₊ + 1/2`, including at integral `x`.

The truncation argument follows H. Davenport, *Multiplicative Number Theory*, 3rd ed., §17.
-/

public section

open ArithmeticFunction Complex Finset
open scoped Interval Real

namespace TauCeti

private theorem halfInteger_ceil (m : ℕ) : ⌈(m : ℝ) + 1 / 2⌉₊ = m + 1 := by
  have h : ⌈(1 : ℝ) / 2⌉₊ = 1 := le_antisymm (Nat.ceil_le.mpr (by norm_num))
    (Nat.lt_ceil.mpr (by norm_num))
  rw [add_comm, Nat.ceil_add_natCast (by positivity), h, add_comm]

private theorem halfInteger_ne_natCast (m n : ℕ) : (m : ℝ) + 1 / 2 ≠ n := by
  rcases le_or_gt n m with h | h
  · have h' : (n : ℝ) ≤ m := by exact_mod_cast h
    linarith
  · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith

private theorem sum_inv_abs_halfInteger_sub_le (m : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≤ 2 * m + 1) :
    ∑ n ∈ s, |(m : ℝ) + 1 / 2 - n|⁻¹ ≤ 4 * (1 + Real.log (2 * ((m : ℝ) + 1 / 2))) := by
  let d (n : ℕ) := if n ≤ m then m + 1 - n else n - m
  have hd (n : ℕ) (hn : n ≤ 2 * m + 1) : d n ∈ Icc 1 (2 * m + 1) := by
    simp only [d, mem_Icc]
    split <;> omega
  have hterm (n : ℕ) (hn : n ≤ 2 * m + 1) : |(m : ℝ) + 1 / 2 - n|⁻¹ ≤ 2 * (d n : ℝ)⁻¹ := by
    have h : (d n : ℝ) ≤ 2 * |(m : ℝ) + 1 / 2 - n| := by
      dsimp only [d]
      split_ifs with hn
      · have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, abs_of_nonneg (by linarith)]
        linarith
      · have hn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : m + 1 ≤ n)
        rw [Nat.cast_sub (by omega), abs_of_nonpos (by linarith)]
        linarith
    have hd₀ : 0 < (d n : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (hd n hn)).1
    have hdist := abs_pos.mpr (sub_ne_zero.mpr (halfInteger_ne_natCast m n))
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hdist hd₀, one_mul]
    exact h
  have hside (u : Finset ℕ) (hu : u ⊆ s) (hinj : Set.InjOn d u) :
      ∑ n ∈ u, |(m : ℝ) + 1 / 2 - n|⁻¹ ≤ 2 * (harmonic (2 * m + 1) : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
    refine sum_le_sum_of_injOn d hinj (fun k hk ↦ ?_)
      (fun n hn ↦ hterm n (hs n (hu hn))) (fun _ _ _ ↦ by positivity)
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    exact hd n (hs n (hu hn))
  have hl := hside (s.filter (· ≤ m)) (filter_subset _ _) (by
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    simp only [d, ite_eq_left ha', ite_eq_left hb'] at hab
    omega)
  have hr := hside (s.filter (¬ · ≤ m)) (filter_subset _ _) (by
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    simp only [d, ite_eq_right ha', ite_eq_right hb'] at hab
    omega)
  have hh := harmonic_le_one_add_log (2 * m + 1)
  push_cast at hh
  rw [← sum_filter_add_sum_filter_not s (· ≤ m)]
  rw [show 2 * ((m : ℝ) + 1 / 2) = 2 * m + 1 by ring]
  linarith

private theorem perronError_near_le {n : ℕ} {y c T : ℝ} {f : ℕ → ℂ}
    (hf : ‖f n‖ ≤ Real.log n) (hc : 0 ≤ c) (hc₂ : c ≤ 2) (hT : 0 < T)
    (hy : 0 < y) (hn₁ : y / 2 ≤ n) (hn₂ : (n : ℝ) ≤ 2 * y) :
    ‖f n‖ * ((y / n) ^ c / (π * T * |Real.log (y / n)|)) ≤
      (8 * y * Real.log (2 * y) / (π * T)) * |y - n|⁻¹ := by
  have hn₀ : (0 : ℝ) < n := (half_pos hy).trans_le hn₁
  rcases eq_or_ne y (n : ℝ) with rfl | hyne
  · simp [hn₀.ne']
  have hdist : 0 < |y - n| / (2 * y) :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hyne)) (by positivity)
  -- The logarithm controls the distance, scaled by the larger of the two arguments.
  have hlog : |y - n| / (2 * y) ≤ |Real.log (y / n)| := by
    rcases le_or_gt (n : ℝ) y with h | h
    · have hb := Real.one_sub_inv_le_log_of_pos (div_pos hy hn₀)
      rw [inv_div, ← div_self hy.ne', ← sub_div] at hb
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hy (by linarith)).trans
        (hb.trans (le_abs_self _))
    · have hb := Real.one_sub_inv_le_log_of_pos (div_pos hn₀ hy)
      rw [inv_div, ← div_self hn₀.ne', ← sub_div] at hb
      rw [show (n : ℝ) / y = (y / n)⁻¹ from (inv_div _ _).symm, Real.log_inv] at hb
      rw [abs_of_neg (sub_neg.mpr h), neg_sub]
      exact (div_le_div_of_nonneg_left (sub_nonneg.mpr h.le) hn₀ hn₂).trans
        (hb.trans (neg_le_abs _))
  have hp : (y / n) ^ c ≤ 4 := calc
    _ ≤ (2 : ℝ) ^ c := Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hn₀).2 (by linarith)) hc
    _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hc₂
    _ = _ := by norm_num
  calc
    _ ≤ Real.log (2 * y) * (4 / (π * T * (|y - n| / (2 * y)))) := by
      have hfl := hf.trans (Real.log_le_log hn₀ hn₂)
      refine mul_le_mul hfl (div_le_div₀ (by norm_num) hp
        (mul_pos (mul_pos Real.pi_pos hT) hdist) ?_) (by positivity) ((norm_nonneg _).trans hfl)
      gcongr
    _ = _ := by field_simp; ring

private theorem perronError_far_le {n : ℕ} {y c T : ℝ} {f : ℕ → ℂ} (hy : 0 < y) (hT : 0 < T)
    (hfar : (n : ℝ) < y / 2 ∨ 2 * y < n) :
    ‖f n‖ * ((y / n) ^ c / (π * T * |Real.log (y / n)|)) ≤
      (2 * y ^ c / (π * T)) * ‖LSeries.term f (c : ℂ) n‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : 1 / 2 ≤ |Real.log (y / n)| := by
    have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2),
        show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    rcases hfar with h | h
    · exact h₂.trans ((Real.log_le_log (by norm_num) ((le_div_iff₀ hn₀).2 (by linarith))).trans
        (le_abs_self _))
    · have hb := Real.log_le_log (by norm_num : (0 : ℝ) < 2) ((le_div_iff₀ hy).2 h.le)
      rw [← inv_div, Real.log_inv] at hb
      exact h₂.trans (hb.trans (neg_le_abs _))
  rw [LSeries.norm_term_eq, ite_eq_right hn.ne', ofReal_re, Real.div_rpow hy.le hn₀.le]
  calc
    _ ≤ ‖f n‖ * (y ^ c / (n : ℝ) ^ c / (π * T * (1 / 2))) := by gcongr
    _ = _ := by ring

private theorem tsum_perronError_le {f : ℕ → ℂ} {C c T : ℝ} (m : ℕ) (hT : 0 < T)
    {y : ℝ} (hy : y = (m : ℝ) + 1 / 2) (hc : 0 ≤ c) (hc₂ : c ≤ 2)
    (hf : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ Real.log n) (hsum : Summable fun n ↦ ‖LSeries.term f ↑c n‖)
    (hC : ∑' n, ‖LSeries.term f ↑c n‖ ≤ C) :
    ∑' n : ℕ, ‖f n‖ * ((y / n) ^ c / (π * T * |Real.log (y / n)|)) ≤
      32 * y * (1 + Real.log (2 * y)) ^ 2 / (π * T) + 2 * y ^ c * C / (π * T) := by
  classical
  have hy₀ : 0 < y := by rw [hy]; positivity
  have h₂y : (1 : ℝ) ≤ 2 * y := by rw [hy]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hl := Real.log_nonneg h₂y
  let Near (n : ℕ) : Prop := y / 2 ≤ n ∧ (n : ℝ) ≤ 2 * y
  let E (n : ℕ) := ‖f n‖ * ((y / n) ^ c / (π * T * |Real.log (y / n)|))
  refine Real.tsum_le_of_sum_le (f := E) (fun n ↦ by dsimp [E]; positivity) fun s ↦ ?_
  have hn : ∑ n ∈ s.filter Near, E n ≤ 32 * y * (1 + Real.log (2 * y)) ^ 2 / (π * T) := calc
    _ ≤ ∑ n ∈ s.filter Near, (8 * y * Real.log (2 * y) / (π * T)) * |y - n|⁻¹ := by
      refine sum_le_sum fun n hn ↦ ?_
      have hn' := (mem_filter.mp hn).2
      exact perronError_near_le (hf n (Nat.cast_pos.mp ((half_pos hy₀).trans_le hn'.1)))
        hc hc₂ hT hy₀ hn'.1 hn'.2
    _ ≤ (8 * y * Real.log (2 * y) / (π * T)) * (4 * (1 + Real.log (2 * y))) := by
      have hh := sum_inv_abs_halfInteger_sub_le m (s.filter Near) fun n hn ↦ by
        have hn' := (mem_filter.mp hn).2.2
        rw [hy] at hn'
        exact_mod_cast (show (n : ℝ) ≤ (2 : ℝ) * m + 1 by linarith)
      rw [← hy] at hh
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      have hbase : Real.log (2 * y) * (1 + Real.log (2 * y)) ≤ (1 + Real.log (2 * y)) ^ 2 := by
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hbase hy₀.le]
  have hr : ∑ n ∈ s.filter (¬ Near ·), E n ≤ 2 * y ^ c * C / (π * T) := calc
    _ ≤ ∑ n ∈ s.filter (¬ Near ·), (2 * y ^ c / (π * T)) * ‖LSeries.term f ↑c n‖ := by
      refine sum_le_sum fun n hn ↦ perronError_far_le hy₀ hT ?_
      simpa only [Near, not_and_or, not_le] using (mem_filter.mp hn).2
    _ ≤ (2 * y ^ c / (π * T)) * C := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((hsum.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)).trans hC)
        (by positivity)
    _ = _ := by ring
  rw [← sum_filter_add_sum_filter_not s Near]
  exact add_le_add hn hr

/-- Sharp Perron truncation at half-integers for coefficients bounded by `Λ` on positive indices.
The same constant works for all such coefficient sequences, all cutoffs and all positive heights. -/
theorem exists_norm_truncatedPerron_LSeries_sub_sum_le_of_le_vonMangoldt :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℕ → ℂ), (∀ n : ℕ, 0 < n → ‖f n‖ ≤ Λ n) →
      ∀ (m : ℕ) {T : ℝ}, 0 < T →
        let y : ℝ := m + 1 / 2
        let c := 1 + (1 + Real.log (2 * y))⁻¹
        ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in -T..T,
          LSeries f ((c : ℂ) + t * I) * perronIntegrand y c t) - ∑ n ∈ Icc 1 m, f n‖ ≤
          C * y * (1 + Real.log (2 * y)) ^ 2 / T := by
  obtain ⟨A, hA, hpole⟩ := exists_neg_re_logDeriv_riemannZeta_one_add_le
  refine ⟨(32 + 2 * Real.exp 1 * (1 + A)) / π, by positivity, fun f hf m T hT ↦ ?_⟩
  dsimp only
  let y : ℝ := m + 1 / 2
  let L := 1 + Real.log (2 * y)
  let c := 1 + L⁻¹
  have hy : 0 < y := by dsimp [y]; positivity
  have h₂y : (1 : ℝ) ≤ 2 * y := by dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg h₂y)
  have hη : 0 < L⁻¹ := by positivity
  have hη₁ : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hc : 1 < c := lt_add_of_pos_right _ hη
  obtain ⟨B, hBs, hB⟩ := LSeries.exists_hasSum_norm_term_le_neg_re_logDeriv_riemannZeta
    f Set.univ (s := (c : ℂ)) (by simpa using hc) (fun n _ hn ↦ hf n hn)
  have hB' := (hasSum_subtype_iff_indicator (f := fun n ↦ ‖LSeries.term f ↑c n‖)).mp hBs
  rw [Set.indicator_univ] at hB'
  have hsum : ∑' n, ‖LSeries.term f ↑c n‖ ≤ L + A := by
    rw [hB'.tsum_eq]
    rw [ofReal_re] at hB
    exact hB.trans (by simpa only [c, ofReal_add, ofReal_one, inv_inv] using hpole hη hη₁)
  have hyc : y ^ c ≤ y * Real.exp 1 := by
    rw [Real.rpow_add hy, Real.rpow_one, Real.rpow_def_of_pos hy]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hy.le
    rw [← div_eq_mul_inv, div_le_one (zero_lt_one.trans_le hL)]
    exact (Real.log_le_log hy (show y ≤ 2 * y by linarith)).trans (by dsimp [L]; linarith)
  have hP := norm_truncatedPerron_LSeries_sub_sum_le hy (zero_lt_one.trans hc) hT
    (fun n _ ↦ halfInteger_ne_natCast m n) (summable_norm_iff.mp hB'.summable)
  rw [halfInteger_ceil, Ico_add_one_right_eq_Icc] at hP
  refine hP.trans ((tsum_perronError_le m hT rfl (zero_lt_one.trans hc).le (by dsimp [c]; linarith)
    (fun n hn ↦ (hf n hn).trans vonMangoldt_le_log) hB'.summable hsum).trans ?_)
  rw [← add_div, ← div_div, div_le_div_iff_of_pos_right hT]
  calc
    _ ≤ (32 * y * L ^ 2 + 2 * (y * Real.exp 1) * ((1 + A) * L ^ 2)) / π := by
      have hLA : L + A ≤ (1 + A) * L ^ 2 := by
        have hLs : L ≤ L ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L by linarith)]
        nlinarith [mul_nonneg hA (show 0 ≤ L ^ 2 - 1 by linarith)]
      gcongr
    _ = _ := by ring

/-- The sharp vertical Perron integral of `-ζ′/ζ` at `y = ⌊x⌋₊ + 1/2` approximates the inclusive
Chebyshev sum `ψ(x)` with uniform error `O(y (1 + log (2y))² / T)`. -/
theorem exists_norm_truncatedPerron_riemannZeta_sub_psi_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) {T : ℝ}, 0 < T →
      let y : ℝ := ⌊x⌋₊ + 1 / 2
      let c := 1 + (1 + Real.log (2 * y))⁻¹
      ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in -T..T,
        -logDeriv riemannZeta ((c : ℂ) + t * I) * perronIntegrand y c t) - (Chebyshev.psi x : ℂ)‖ ≤
          C * y * (1 + Real.log (2 * y)) ^ 2 / T := by
  obtain ⟨C, hC, hP⟩ := exists_norm_truncatedPerron_LSeries_sub_sum_le_of_le_vonMangoldt
  refine ⟨C, hC, fun x T hT ↦ ?_⟩
  dsimp only
  let y : ℝ := ⌊x⌋₊ + 1 / 2
  let c := 1 + (1 + Real.log (2 * y))⁻¹
  have h₂y : (1 : ℝ) ≤ 2 * y := by dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊]
  have hc : 1 < c := lt_add_of_pos_right _ (inv_pos.mpr (by linarith [Real.log_nonneg h₂y]))
  have heq (t : ℝ) : LSeries (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + t * I) =
      -logDeriv riemannZeta ((c : ℂ) + t * I) := by
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa using hc), neg_div, logDeriv_apply]
  have hp := hP (fun n ↦ (Λ n : ℂ))
    (fun n _ ↦ by rw [norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]) ⌊x⌋₊ hT
  have hψ : (Chebyshev.psi x : ℂ) = ∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℂ) := by
    rw [Chebyshev.psi, ofReal_sum]
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext n
      simp only [mem_Ioc, mem_Icc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    rw [hI]
  simpa only [y, c, heq, hψ] using hp

end TauCeti
