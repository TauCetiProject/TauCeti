/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# Van der Corput's inequality and correlation lemma

* `TauCeti.vanDerCorput_inequality_re`, `TauCeti.vanDerCorput_inequality`: van der Corput's
  finite lag inequality bounding `H² ‖∑_{n < N} b n‖²` via correlations `1 ≤ h < H`.
* `TauCeti.tendsto_cesaro_zero_of_forall_correlation_tendsto_zero`: bounded sequence with
  vanishing lag correlations has vanishing Cesàro averages.

## References

* T. Tao, *Higher Order Fourier Analysis*, GSM 142, AMS, 2012, §1.1.1 (Lem. 1.1.6, Cor. 1.1.7).
-/

public section

open Filter Finset Topology

namespace TauCeti

/-- Summing a zero-padded sequence `if h ≤ m then (if m - h < N then b (m - h) else 0) else 0`
over shifts `h < H` and positions `m < N + H - 1` counts each term `b n` (`n < N`) `H` times. -/
private theorem sum_range_sum_range_ite_sub_lt {M : Type*} [AddCommMonoid M] (N H : ℕ)
    (b : ℕ → M) :
    ∑ m ∈ range (N + H - 1),
        ∑ h ∈ range H, (if h ≤ m then (if m - h < N then b (m - h) else 0) else 0) =
      H • ∑ n ∈ range N, b n := by
  rw [sum_comm]
  refine (sum_congr rfl (g := fun _ ↦ ∑ n ∈ range N, b n) fun h hh ↦ ?_).trans
    (by rw [sum_const, card_range])
  have hhH : h < H := mem_range.mp hh
  rw [← sum_range_add_sum_Ico _ (by omega : h ≤ N + H - 1),
    sum_eq_zero fun m hm ↦ by simp [(mem_range.mp hm).not_ge], zero_add, sum_Ico_eq_sum_range]
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  exact sum_range_ite_lt b (by omega)

/-- Correlation of two zero-padded shifted windows of `b : ℕ → A` at shifts `h₁ ≤ h₂ < H` under
a zero-preserving pairing `P`: the sum over `m < N + H - 1` reduces to the lag-`(h₂ - h₁)`
correlation sum over `n < N - (h₂ - h₁)`. -/
private theorem sum_range_pairing_ite_sub_lt {A M : Type*} [Zero A] [AddCommMonoid M]
    (P : A → A → M) (hP₀ : ∀ y, P 0 y = 0) (hP₁ : ∀ x, P x 0 = 0)
    {N H : ℕ} (b : ℕ → A) {h₁ h₂ : ℕ} (h12 : h₁ ≤ h₂) (h2H : h₂ < H) :
    ∑ m ∈ range (N + H - 1),
        P (if h₁ ≤ m then (if m - h₁ < N then b (m - h₁) else 0) else 0)
          (if h₂ ≤ m then (if m - h₂ < N then b (m - h₂) else 0) else 0) =
      ∑ n ∈ range (N - (h₂ - h₁)), P (b (n + (h₂ - h₁))) (b n) := by
  rw [← sum_range_add_sum_Ico _ (by omega : h₂ ≤ N + H - 1),
    sum_eq_zero fun m hm ↦ by simp [(mem_range.mp hm).not_ge, hP₁], zero_add, sum_Ico_eq_sum_range]
  have hite :
      ∑ x ∈ range (N + H - 1 - h₂),
          P (if h₁ ≤ h₂ + x then if h₂ + x - h₁ < N then b (h₂ + x - h₁) else 0 else 0)
            (if h₂ ≤ h₂ + x then if h₂ + x - h₂ < N then b (h₂ + x - h₂) else 0 else 0) =
        ∑ n ∈ range (N + H - 1 - h₂),
          if n < N - (h₂ - h₁) then P (b (n + (h₂ - h₁))) (b n) else 0 := by
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n < N - (h₂ - h₁)
    · simp [hn, (by omega : h₁ ≤ h₂ + n), (by omega : h₂ + n - h₁ = n + (h₂ - h₁)),
        (by omega : n + (h₂ - h₁) < N), (by omega : n < N)]
    · rw [ite_eq_right_iff.mpr fun _ ↦ ite_eq_right_iff.mpr fun hlt ↦ False.elim (by omega),
        hP₀, ite_eq_right hn]
  rw [hite]
  exact sum_range_ite_lt (fun n ↦ P (b (n + (h₂ - h₁))) (b n)) (by omega)

/-- Exact square-expansion identity for the shifted window sums in van der Corput's inequality. -/
private theorem vanDerCorput_expand_sq (N H : ℕ) (b : ℕ → ℂ) :
    ∑ m ∈ range (N + H - 1),
        ‖∑ h ∈ range H, (if h ≤ m then (if m - h < N then b (m - h) else 0) else 0)‖ ^ 2 =
      (H : ℝ) * ∑ n ∈ range N, ‖b n‖ ^ 2 + 2 * ∑ h ∈ Ico 1 H, ((H - h : ℕ) : ℝ) *
        (∑ n ∈ range (N - h), b (n + h) * starRingEnd ℂ (b n)).re := by
  let a : ℕ → ℕ → ℂ := fun m h ↦ if h ≤ m then (if m - h < N then b (m - h) else 0) else 0
  let S : ℕ → ℕ → ℂ := fun h₁ h₂ ↦ ∑ m ∈ range (N + H - 1), a m h₁ * starRingEnd ℂ (a m h₂)
  let C : ℕ → ℂ := fun h ↦ ∑ n ∈ range (N - h), b (n + h) * starRingEnd ℂ (b n)
  have hexpand : ((∑ m ∈ range (N + H - 1), ‖∑ h ∈ range H, a m h‖ ^ 2 : ℝ) : ℂ) =
      ∑ h₁ ∈ range H, ∑ h₂ ∈ range H, S h₁ h₂ := by
    have hcm (m : ℕ) : ((‖∑ h ∈ range H, a m h‖ ^ 2 : ℝ) : ℂ) =
        ∑ h₁ ∈ range H, ∑ h₂ ∈ range H, a m h₁ * starRingEnd ℂ (a m h₂) := by
      push_cast; rw [← Complex.mul_conj', map_sum, sum_mul]
      exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _
    rw [Complex.ofReal_sum]; simp_rw [hcm]; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
  have hdiag : (∑ h₁ ∈ range H, S h₁ h₁).re = (H : ℝ) * ∑ n ∈ range N, ‖b n‖ ^ 2 := by
    rw [sum_congr rfl fun h₁ hh₁ ↦ (by
        simpa only [S, a, Nat.sub_self, Nat.sub_zero, add_zero, Complex.mul_conj',
          Complex.ofReal_sum, Complex.ofReal_pow] using
          sum_range_pairing_ite_sub_lt (fun x y ↦ x * starRingEnd ℂ y) (by simp) (by simp)
            b le_rfl (mem_range.mp hh₁) : S h₁ h₁ = ((∑ n ∈ range N, ‖b n‖ ^ 2 : ℝ) : ℂ)),
      sum_const, card_range, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hoff : (∑ h₁ ∈ range H, ∑ h₂ ∈ Ico (h₁ + 1) H, (S h₁ h₂ + S h₂ h₁)).re =
      2 * ∑ h ∈ Ico 1 H, ((H - h : ℕ) : ℝ) * (C h).re := by
    have hconj (h₁ h₂ : ℕ) : S h₂ h₁ = star (S h₁ h₂) := by
      simp only [S, map_sum, map_mul, starRingEnd_self_apply, mul_comm, Complex.star_def]
    rw [(by rw [← sum_range_sum_Ico_sub H (fun h ↦ C h + star (C h))]
            refine sum_congr rfl fun h₁ _ ↦ sum_congr rfl fun h₂ hh₂ ↦ ?_
            have hS : S h₁ h₂ = C (h₂ - h₁) := sum_range_pairing_ite_sub_lt
              (fun x y ↦ x * starRingEnd ℂ y) (by simp) (by simp) b
              (by have := (mem_Ico.mp hh₂).1; omega) (mem_Ico.mp hh₂).2
            rw [hconj h₁ h₂, hS] :
        ∑ h₁ ∈ range H, ∑ h₂ ∈ Ico (h₁ + 1) H, (S h₁ h₂ + S h₂ h₁) =
          ∑ h ∈ Ico 1 H, (H - h) • (C h + star (C h))), Complex.re_sum, mul_sum]
    refine sum_congr rfl fun h _ ↦ ?_
    simp only [nsmul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hre := congrArg Complex.re (hexpand.trans (sum_range_sum_range_eq_diag_add_Ico H S))
  rwa [Complex.ofReal_re, Complex.add_re, hdiag, hoff] at hre

/-- **Van der Corput's finite lag inequality (signed real-part form)**: for any `N H : ℕ` and
`b : ℕ → ℂ`,
`H² ‖∑_{n < N} b n‖² ≤ (N + H - 1) (H ∑_{n < N} ‖b n‖² +`
`2 ∑_{1 ≤ h < H} (H - h) · Re ∑_{n < N - h} b (n + h) conj (b n))`.
This signed real-part form is stronger than `vanDerCorput_inequality`, which bounds the
correlation sums by their norms. -/
theorem vanDerCorput_inequality_re (N H : ℕ) (b : ℕ → ℂ) :
    (H : ℝ) ^ 2 * ‖∑ n ∈ range N, b n‖ ^ 2 ≤ ((N + H - 1 : ℕ) : ℝ) *
      ((H : ℝ) * ∑ n ∈ range N, ‖b n‖ ^ 2 + 2 * ∑ h ∈ Ico 1 H, ((H - h : ℕ) : ℝ) *
        (∑ n ∈ range (N - h), b (n + h) * starRingEnd ℂ (b n)).re) := by
  let c : ℕ → ℂ := fun m ↦
    ∑ h ∈ range H, (if h ≤ m then (if m - h < N then b (m - h) else 0) else 0)
  have hnorm : (H : ℝ) * ‖∑ n ∈ range N, b n‖ ≤ ∑ m ∈ range (N + H - 1), ‖c m‖ := by
    rw [← Complex.norm_natCast, ← norm_mul, ← nsmul_eq_mul, ← sum_range_sum_range_ite_sub_lt N H b]
    exact norm_sum_le _ _
  have hCS : (H : ℝ) ^ 2 * ‖∑ n ∈ range N, b n‖ ^ 2 ≤
      ((N + H - 1 : ℕ) : ℝ) * ∑ m ∈ range (N + H - 1), ‖c m‖ ^ 2 := by
    rw [← mul_pow]; exact (pow_le_pow_left₀ (by positivity) hnorm 2).trans (by
      simpa using sum_mul_sq_le_sq_mul_sq (range (N + H - 1)) (fun _ ↦ (1 : ℝ)) (fun m ↦ ‖c m‖))
  exact hCS.trans_eq (congrArg (((N + H - 1 : ℕ) : ℝ) * ·) (vanDerCorput_expand_sq N H b))

/-- **Van der Corput's finite lag inequality**: for any `N H : ℕ` and `b : ℕ → ℂ`,
`H² ‖∑_{n < N} b n‖² ≤ (N + H - 1) (H ∑_{n < N} ‖b n‖² +`
`2 ∑_{1 ≤ h < H} (H - h) · ‖∑_{n < N - h} b (n + h) conj (b n)‖)`,
deduced from the stronger signed real-part form `vanDerCorput_inequality_re` by `Re ≤ ‖·‖`. -/
theorem vanDerCorput_inequality (N H : ℕ) (b : ℕ → ℂ) :
    (H : ℝ) ^ 2 * ‖∑ n ∈ range N, b n‖ ^ 2 ≤ ((N + H - 1 : ℕ) : ℝ) *
      ((H : ℝ) * ∑ n ∈ range N, ‖b n‖ ^ 2 + 2 * ∑ h ∈ Ico 1 H, ((H - h : ℕ) : ℝ) *
        ‖∑ n ∈ range (N - h), b (n + h) * starRingEnd ℂ (b n)‖) :=
  (vanDerCorput_inequality_re N H b).trans <| by gcongr; exact Complex.re_le_norm _

/-- Truncating a lag-`h` correlation sum keeps its normalized norm tending to `0`. -/
private theorem tendsto_vanDerCorput_lag {b : ℕ → ℂ} {h : ℕ}
    (hcorr : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ i ∈ range (n + 1), b (i + h) * starRingEnd ℂ (b i)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ‖∑ i ∈ range (n + 1 - h), b (i + h) * starRingEnd ℂ (b i)‖ /
      ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hfull : Tendsto (fun n : ℕ ↦ ‖∑ i ∈ range (n + 1),
      b (i + h) * starRingEnd ℂ (b i)‖ / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [norm_mul, norm_inv, Complex.norm_natCast, norm_zero, inv_mul_eq_div] using
      hcorr.norm.congr fun n ↦ by rw [inv_mul_eq_div, norm_div, Complex.norm_natCast]
  have hshift := hfull.comp (tendsto_sub_atTop_nat h)
  have hratio : Tendsto (fun n : ℕ ↦ (((n - h + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) :=
    (tendsto_add_div_succ (1 - (h : ℝ))).congr' <| by
      filter_upwards [eventually_ge_atTop h] with n hn
      simp [Nat.cast_sub hn]; ring
  simpa using (hshift.mul hratio).congr' <| by
    filter_upwards [eventually_ge_atTop h] with n hn
    have hpos : (((n - h + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    rw [show n + 1 - h = n - h + 1 by omega, div_mul_div_cancel₀ hpos, Nat.cast_add, Nat.cast_one]

/-- Normalized form of van der Corput's inequality for a `C`-bounded sequence `b : ℕ → ℂ`. -/
private theorem vanDerCorput_avg_sq_le {b : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖b n‖ ≤ C)
    {H : ℕ} (hH : 0 < H) (n : ℕ) :
    ‖((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ range (n + 1), b i‖ ^ 2 ≤
      (((n + 1 + H - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (C ^ 2 / (H : ℝ) + (2 / (H : ℝ) ^ 2) *
        ∑ h ∈ Ico 1 H, ((H - h : ℕ) : ℝ) *
          (‖∑ i ∈ range (n + 1 - h), b (i + h) * starRingEnd ℂ (b i)‖ / ((n + 1 : ℕ) : ℝ))) := by
  have hHreal : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hsumC : ∑ i ∈ range (n + 1), ‖b i‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * C ^ 2 :=
    (sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hC i) 2).trans (by simp)
  rw [(by rw [norm_mul, norm_inv, Complex.norm_natCast]; field_simp [hHreal.ne'] :
    ‖((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ range (n + 1), b i‖ ^ 2 =
      ((H : ℝ) ^ 2 * ‖∑ i ∈ range (n + 1), b i‖ ^ 2) / ((H : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)),
    div_le_iff₀ (by positivity : (0 : ℝ) < (H : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)]
  refine (vanDerCorput_inequality (n + 1) H b).trans <| (mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_mul_of_nonneg_left hsumC hHreal.le).trans_eq (mul_assoc _ _ _).symm) le_rfl)
    (Nat.cast_nonneg _)).trans_eq ?_
  simp_rw [mul_div_assoc', ← sum_div]; field_simp [hHreal.ne', hn1]

/-- **Van der Corput's lemma**: if `b : ℕ → ℂ` is bounded and all its positive-lag correlation
averages tend to `0`, then the Cesàro averages of `b` tend to `0`. -/
theorem tendsto_cesaro_zero_of_forall_correlation_tendsto_zero {b : ℕ → ℂ}
    (hb : ∃ C : ℝ, ∀ n, ‖b n‖ ≤ C)
    (hcorr : ∀ h : ℕ, 0 < h → Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ i ∈ range (n + 1), b (i + h) * starRingEnd ℂ (b i)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ range (n + 1), b i) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨H₀, hH₀⟩ := exists_nat_gt (2 * C ^ 2 / ε ^ 2); set H : ℕ := H₀ + 1
  have hHpos : 0 < H := Nat.succ_pos H₀; have hHreal : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hHpos
  have hCH : C ^ 2 / (H : ℝ) < ε ^ 2 := by
    rw [div_lt_iff₀ hHreal]; nlinarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp
      (hH₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self H₀))), sq_nonneg C]
  have hratio : Tendsto (fun n : ℕ ↦ (((n + 1 + H - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 1) :=
    (tendsto_add_div_succ (H : ℝ)).congr fun n ↦ by
      simp [show n + 1 + H - 1 = n + H by omega]
  have hsum0 : Tendsto (fun n : ℕ ↦ ∑ h ∈ Ico 1 H, ((H - h : ℕ) : ℝ) *
      (‖∑ i ∈ range (n + 1 - h), b (i + h) * starRingEnd ℂ (b i)‖ / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    rw [← sum_const_zero (s := Ico 1 H)]
    exact tendsto_finsetSum (Ico 1 H) fun h hh ↦ by simpa only [mul_zero] using
      (tendsto_vanDerCorput_lag (hcorr h (mem_Ico.mp hh).1)).const_mul ((H - h : ℕ) : ℝ)
  have hrhs : Tendsto (fun n : ℕ ↦ (((n + 1 + H - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
      (C ^ 2 / (H : ℝ) + (2 / (H : ℝ) ^ 2) * ∑ h ∈ Ico 1 H, ((H - h : ℕ) : ℝ) *
        (‖∑ i ∈ range (n + 1 - h), b (i + h) * starRingEnd ℂ (b i)‖ / ((n + 1 : ℕ) : ℝ))))
      atTop (𝓝 (C ^ 2 / (H : ℝ))) := by
    simpa using hratio.mul (tendsto_const_nhds.add (hsum0.const_mul (2 / (H : ℝ) ^ 2)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hrhs.eventually (gt_mem_nhds hCH))
  exact ⟨N, fun n hn ↦ by
    rw [dist_zero_right]; nlinarith [(vanDerCorput_avg_sq_le hC hHpos n).trans_lt (hN n hn),
      norm_nonneg (((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ range (n + 1), b i)]⟩

end TauCeti
