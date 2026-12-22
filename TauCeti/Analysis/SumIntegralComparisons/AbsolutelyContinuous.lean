/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule.AbsolutelyContinuous

/-!
# Sums of an absolutely continuous function over arithmetic progressions

Let `f` be absolutely continuous on `[a, b]` with `|f| ≤ M` there, and write `V = ∫_a^b |f'|` for
the integral of the absolute value of its almost-everywhere derivative. The values of `f` at a
progression of step `h > 0` approximate `h⁻¹ ∫_a^b f` up to `M + V`, whatever the length of
`[a, b]`, the step and the offset of the progression; no sign condition and no differentiability
of `f` is assumed. For a weight `f` on an interval, this bounds the remainders of a sieve whose
sifted set is a residue class `ℓ + kℤ` in the interval: its total mass is `k⁻¹ ∫_a^b f`, and the
multiples of `d` in it, for `d` coprime to `k`, form one residue class modulo `k d`, of density
`1 / d`.

## Main results

* `AbsolutelyContinuousOnInterval.abs_inv_mul_integral_sub_sum_le`: for the points `u + j h` of
  `[a, b]`, `|h⁻¹ ∫_a^b f - ∑_j f (u + j h)| ≤ M + V`.
* `AbsolutelyContinuousOnInterval.abs_inv_mul_integral_sub_sum_filter_modEq_le`: for the integers
  `n ≡ c (mod m)` of `[a, b]`, `|m⁻¹ ∫_a^b f - ∑_n f n| ≤ M + V`, for every modulus `m`.
* `AbsolutelyContinuousOnInterval.abs_inv_mul_integral_sub_sum_filter_modEq_dvd_le`: Büthe's
  remainder estimate: for `d` coprime to `k` and the integers `n ≡ ℓ (mod k)` of `[a, b]` divisible
  by `d`, `|(k d)⁻¹ ∫_a^b f - ∑_n f n| ≤ M + V`.

The points of the progression in `[a, b]` cut it into cells of length `h`, on which the
trapezoidal rule of `AbsolutelyContinuousOnInterval.abs_trapezoidal_error_le` applies, and two
end pieces shorter than `h`, on which `f` is compared with its value at the neighbouring point.

## References

* J. Büthe, *An analytic method for bounding ψ(x)*, Math. Comp. 87 (2018), 1991–2009,
  arXiv:1511.02032, Lemma 3.1.
-/

public section

open Set MeasureTheory intervalIntegral

namespace AbsolutelyContinuousOnInterval

variable {f : ℝ → ℝ} {a b : ℝ}

/-- The rectangle rule on a piece `[s, t]` of length at most `h`, in the form used for the two end
pieces of `[a, b]`. -/
private theorem abs_integral_sub_mul_le_mul {s t c h : ℝ}
    (hf : AbsolutelyContinuousOnInterval f s t) (hc : c ∈ Icc s t) (hh : t - s ≤ h) :
    |(∫ r in s..t, f r) - (t - s) * f c| ≤ h * ∫ r in s..t, |deriv f r| := by
  have hst : s ≤ t := hc.1.trans hc.2
  have := hf.norm_integral_sub_smul_le hc
  simp only [Real.norm_eq_abs, smul_eq_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right hh (integral_nonneg hst fun _ _ ↦ abs_nonneg _))

/-- The trapezoidal rule with step `h` and `K` cells, written as a sum of the values of `f` at the
points `p₀ + j h`, `0 ≤ j ≤ K`; the case `K = 0` is included. -/
private theorem abs_integral_sub_mul_sum_range_sub_le {p₀ h : ℝ} {K : ℕ}
    (hf : AbsolutelyContinuousOnInterval f p₀ (p₀ + K * h)) :
    |(∫ t in p₀..p₀ + K * h, f t) -
        h * (∑ j ∈ Finset.range (K + 1), f (p₀ + j * h) - (f p₀ + f (p₀ + K * h)) / 2)| ≤
      h * ∫ t in p₀..p₀ + K * h, |deriv f t| := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  -- The sum of the values is the sum of the trapezoid averages plus half of the end values.
  have htrap : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), f (p₀ + j * h) =
      ∑ j ∈ Finset.range n, (f (p₀ + j * h) + f (p₀ + (j + 1) * h)) / 2 +
        (f p₀ + f (p₀ + n * h)) / 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      push_cast
      ring
  have hT : trapezoidal_integral f K p₀ (p₀ + K * h) =
      h * (∑ j ∈ Finset.range (K + 1), f (p₀ + j * h) - (f p₀ + f (p₀ + K * h)) / 2) := by
    rw [← sum_trapezoidal_integral_adjacent_intervals hK, htrap, add_sub_cancel_right,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [trapezoidal_integral_one]
    ring
  have := hf.abs_trapezoidal_error_le hK
  rwa [trapezoidal_error, hT, abs_sub_comm, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (by exact_mod_cast hK.ne' : (K : ℝ) ≠ 0)] at this

/-- The comparison for the points `p₀ + j h`, `0 ≤ j ≤ K`, when they are exactly the points of
the progression in `[a, b]`: the trapezoidal rule on `[p₀, p₀ + K h]`, and on each of the two end
pieces the value at its point of the progression. -/
private theorem abs_integral_sub_mul_sum_range_le (hf : AbsolutelyContinuousOnInterval f a b)
    {h M p₀ : ℝ} {K : ℕ} (hh : 0 < h) (hM : ∀ t ∈ Icc a b, |f t| ≤ M) (h₁ : a ≤ p₀)
    (h₂ : p₀ ≤ a + h) (h₃ : p₀ + K * h ≤ b) (h₄ : b ≤ p₀ + K * h + h) :
    |(∫ t in a..b, f t) - h * ∑ j ∈ Finset.range (K + 1), f (p₀ + j * h)| ≤
      h * (M + ∫ t in a..b, |deriv f t|) := by
  set q := p₀ + K * h
  have hab : a ≤ b := by nlinarith [mul_nonneg K.cast_nonneg hh.le]
  have hp₀q : p₀ ≤ q := le_add_of_nonneg_right (by positivity)
  have hp₀ : p₀ ∈ Icc a b := ⟨h₁, hp₀q.trans h₃⟩
  have hq : q ∈ Icc a b := ⟨h₁.trans hp₀q, h₃⟩
  have hl := left_mem_Icc.2 hab
  have hr := right_mem_Icc.2 hab
  have hfi : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, IntervalIntegrable f volume s t := fun s hs t ht ↦
    (hf.continuousOn.mono (uIcc_subset_uIcc (Icc_subset_uIcc hs)
      (Icc_subset_uIcc ht))).intervalIntegrable
  have hVi : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      IntervalIntegrable (fun r ↦ |deriv f r|) volume s t := fun s hs t ht ↦
    hf.intervalIntegrable_deriv.abs.mono_set
      (uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc ht))
  -- Split `[a, b]` into the left end `[a, p₀]`, the middle `[p₀, q]` and the right end `[q, b]`.
  rw [← integral_add_adjacent_intervals (hfi _ hl _ hq) (hfi _ hq _ hr),
    ← integral_add_adjacent_intervals (hfi _ hl _ hp₀) (hfi _ hp₀ _ hq),
    ← integral_add_adjacent_intervals (hVi _ hl _ hq) (hVi _ hq _ hr),
    ← integral_add_adjacent_intervals (hVi _ hl _ hp₀) (hVi _ hp₀ _ hq)]
  have e₁ := abs_integral_sub_mul_le_mul
    (hf.mono (uIcc_subset_uIcc (Icc_subset_uIcc hl) (Icc_subset_uIcc hp₀)))
    (right_mem_Icc.2 h₁) (by linarith : p₀ - a ≤ h)
  have e₂ := abs_le.1 (abs_integral_sub_mul_sum_range_sub_le
    (hf.mono (uIcc_subset_uIcc (Icc_subset_uIcc hp₀) (Icc_subset_uIcc hq))))
  have e₃ := abs_integral_sub_mul_le_mul
    (hf.mono (uIcc_subset_uIcc (Icc_subset_uIcc hq) (Icc_subset_uIcc hr)))
    (left_mem_Icc.2 h₃) (by linarith : b - q ≤ h)
  -- The two values `f p₀` and `f q` left over carry coefficients of absolute value at most `h / 2`.
  have e₄ : |(p₀ - a - h / 2) * f p₀| ≤ h / 2 * M := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (hM _ hp₀) (abs_nonneg _)
      (by linarith)
  have e₅ : |(b - q - h / 2) * f q| ≤ h / 2 * M := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (hM _ hq) (abs_nonneg _)
      (by linarith)
  rw [abs_le] at e₁ e₃ e₄ e₅ ⊢
  constructor <;> nlinarith [e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2, e₄.1, e₄.2, e₅.1, e₅.2]

/-- On an interval of length at most `h`, the integral of a function bounded by `M` is at most
`h M`. -/
private theorem abs_inv_mul_integral_le {h M : ℝ} (hab : a ≤ b) (hh : 0 < h) (hba : b - a ≤ h)
    (hM : ∀ t ∈ Icc a b, |f t| ≤ M) : |h⁻¹ * ∫ t in a..b, f t| ≤ M := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM a (left_mem_Icc.2 hab))
  have hI : |∫ t in a..b, f t| ≤ M * |b - a| := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hab] at ht
    exact hM t (Ioc_subset_Icc_self ht)
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at hI
  rw [abs_mul, abs_inv, abs_of_pos hh, inv_mul_le_iff₀ hh]
  exact hI.trans (by rw [mul_comm]; gcongr)

/-- **Sums of an absolutely continuous function over a progression.** If `f` is absolutely
continuous on `[a, b]` and `|f| ≤ M` there, then for every step `h > 0` and every offset `u`, the
sum of `f` over the points `u + j h` of `[a, b]` differs from `h⁻¹ ∫_a^b f` by at most
`M + ∫_a^b |f'|`. -/
theorem abs_inv_mul_integral_sub_sum_le (hf : AbsolutelyContinuousOnInterval f a b)
    (hab : a ≤ b) {h M : ℝ} (hh : 0 < h) (u : ℝ) (hM : ∀ t ∈ Icc a b, |f t| ≤ M) :
    |h⁻¹ * (∫ t in a..b, f t) - ∑ j ∈ Finset.Icc ⌈(a - u) / h⌉ ⌊(b - u) / h⌋, f (u + j * h)| ≤
      M + ∫ t in a..b, |deriv f t| := by
  have hV : 0 ≤ ∫ t in a..b, |deriv f t| := integral_nonneg hab fun _ _ ↦ abs_nonneg _
  rcases lt_or_ge ⌊(b - u) / h⌋ ⌈(a - u) / h⌉ with hj | hj
  · -- No point of the progression lies in `[a, b]`, so `b - a < h`.
    rw [Finset.Icc_eq_empty_of_lt hj, Finset.sum_empty, sub_zero]
    have hba : b - a < h := by
      by_contra hcon
      have h₁ : (a - u) / h + 1 ≤ (b - u) / h := by
        rw [div_add_one hh.ne', div_le_div_iff_of_pos_right hh]
        linarith
      have h₂ := Int.floor_mono h₁
      rw [Int.floor_add_one] at h₂
      have h₃ := Int.ceil_le_floor_add_one ((a - u) / h)
      omega
    exact (abs_inv_mul_integral_le hab hh hba.le hM).trans (le_add_of_nonneg_right hV)
  · -- The points of the progression in `[a, b]` are `p₀ + i h` for `0 ≤ i ≤ K`.
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ⌊(b - u) / h⌋ = ⌈(a - u) / h⌉ + K :=
      ⟨(⌊(b - u) / h⌋ - ⌈(a - u) / h⌉).toNat, by omega⟩
    have hsum : ∑ j ∈ Finset.Icc ⌈(a - u) / h⌉ ⌊(b - u) / h⌋, f (u + j * h) =
        ∑ i ∈ Finset.range (K + 1), f ((u + ⌈(a - u) / h⌉ * h) + i * h) := by
      rw [Int.Icc_eq_finset_map, Finset.sum_map, show (⌊(b - u) / h⌋ + 1 - ⌈(a - u) / h⌉).toNat =
        K + 1 by omega]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
      push_cast
      ring_nf
    have hKr : (⌊(b - u) / h⌋ : ℝ) = ⌈(a - u) / h⌉ + K := by exact_mod_cast hK
    have c₁ := (div_le_iff₀ hh).1 (Int.le_ceil ((a - u) / h))
    have c₂ : (⌈(a - u) / h⌉ : ℝ) * h < a - u + h :=
      (mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((a - u) / h)) hh).trans_eq (by field_simp)
    have c₃ := (le_div_iff₀ hh).1 (Int.floor_le ((b - u) / h))
    have c₄ := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one ((b - u) / h))
    have hcore := hf.abs_integral_sub_mul_sum_range_le (p₀ := u + ⌈(a - u) / h⌉ * h) (K := K) hh hM
      (by linarith) (by nlinarith) (by nlinarith) (by nlinarith)
    rw [hsum]
    have he : h⁻¹ * (∫ t in a..b, f t) - ∑ i ∈ Finset.range (K + 1),
        f ((u + ⌈(a - u) / h⌉ * h) + i * h) = h⁻¹ * ((∫ t in a..b, f t) -
          h * ∑ i ∈ Finset.range (K + 1), f ((u + ⌈(a - u) / h⌉ * h) + i * h)) := by
      field_simp
    rw [he, abs_mul, abs_inv, abs_of_pos hh]
    calc h⁻¹ * _ ≤ h⁻¹ * (h * (M + ∫ t in a..b, |deriv f t|)) := by gcongr
      _ = _ := by field_simp

/-- **Sums over a residue class.** If `f` is absolutely continuous on `[a, b]` and `|f| ≤ M`
there, then for every modulus `m` and every class `c`, the sum of `f` over the integers
`n ≡ c (mod m)` of `[a, b]` differs from `m⁻¹ ∫_a^b f` by at most `M + ∫_a^b |f'|`. For `m = 0` the
class is `{c}` and `0⁻¹ = 0`, and the bound still holds. -/
theorem abs_inv_mul_integral_sub_sum_filter_modEq_le (hf : AbsolutelyContinuousOnInterval f a b)
    (hab : a ≤ b) {M : ℝ} (hM : ∀ t ∈ Icc a b, |f t| ≤ M) (m : ℕ) (c : ℤ) :
    |(m : ℝ)⁻¹ * (∫ t in a..b, f t) - ∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋ with n ≡ c [ZMOD m], f n| ≤
      M + ∫ t in a..b, |deriv f t| := by
  have hV : 0 ≤ ∫ t in a..b, |deriv f t| := integral_nonneg hab fun _ _ ↦ abs_nonneg _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- Modulo `0` the class of `c` is `{c}`.
    simp only [Nat.cast_zero, inv_zero, zero_mul, zero_sub, abs_neg, Int.modEq_zero_iff]
    rw [Finset.sum_filter, Finset.sum_ite_eq']
    split_ifs with hc
    · rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hc
      exact (hM c hc).trans (le_add_of_nonneg_right hV)
    · simpa using add_nonneg ((abs_nonneg _).trans (hM a (left_mem_Icc.2 hab))) hV
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hm₀ : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    -- The integers `n ≡ c (mod m)` of `[a, b]` are the points `c + j m`.
    have hsum : ∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋ with n ≡ c [ZMOD m], f n =
        ∑ j ∈ Finset.Icc ⌈(a - c) / m⌉ ⌊(b - c) / m⌋, f (c + j * m) := by
      have hdiv : ∀ n : ℤ, n ≡ c [ZMOD m] → c + (n - c) / m * m = n := fun n hn ↦ by
        rw [Int.ediv_mul_cancel (Int.ModEq.dvd hn.symm), add_sub_cancel]
      refine Finset.sum_nbij' (fun n ↦ (n - c) / m) (fun j ↦ c + j * m) (fun n hn ↦ ?_)
        (fun j hj ↦ ?_) (fun n hn ↦ hdiv n (Finset.mem_filter.1 hn).2)
        (fun j _ ↦ by simp [Int.mul_ediv_cancel j hm₀]) (fun n hn ↦ ?_)
      · obtain ⟨hn, hnc⟩ := Finset.mem_filter.1 hn
        rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hn ⊢
        have hr : (n : ℝ) = c + ((n - c) / m : ℤ) * m := by exact_mod_cast (hdiv n hnc).symm
        rw [div_le_iff₀ hm', le_div_iff₀ hm']
        constructor <;> linarith [hn.1, hn.2]
      · rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hm', le_div_iff₀ hm'] at hj
        refine Finset.mem_filter.2 ⟨?_, ?_⟩
        · rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
          push_cast
          constructor <;> linarith [hj.1, hj.2]
        · simp [Int.ModEq]
      · have hr : (n : ℝ) = c + ((n - c) / m : ℤ) * m := by
          exact_mod_cast (hdiv n (Finset.mem_filter.1 hn).2).symm
        rw [← hr]
    rw [hsum]
    exact hf.abs_inv_mul_integral_sub_sum_le hab hm' c hM

/-- **Büthe's remainder estimate.** Let `f` be absolutely continuous on `[a, b]` with `|f| ≤ M`
there, and let `d` be coprime to `k`. The sum of `f` over the integers `n ≡ ℓ (mod k)` of `[a, b]`
that are divisible by `d` differs from `(k d)⁻¹ ∫_a^b f` by at most `M + ∫_a^b |f'|`. -/
theorem abs_inv_mul_integral_sub_sum_filter_modEq_dvd_le
    (hf : AbsolutelyContinuousOnInterval f a b) (hab : a ≤ b) {M : ℝ}
    (hM : ∀ t ∈ Icc a b, |f t| ≤ M) {k d : ℕ} (hkd : k.Coprime d) (ℓ : ℤ) :
    |((k : ℝ) * d)⁻¹ * (∫ t in a..b, f t) -
        ∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋ with n ≡ ℓ [ZMOD k] ∧ (d : ℤ) ∣ n, f n| ≤
      M + ∫ t in a..b, |deriv f t| := by
  -- By the Chinese remainder theorem, the conditions define one class `c` modulo `k d`.
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hkd
  set c := ℓ * v * d
  have hc : ∀ n : ℤ, (n ≡ ℓ [ZMOD k] ∧ (d : ℤ) ∣ n) ↔ n ≡ c [ZMOD (k * d : ℕ)] := fun n ↦ by
    have hck : c ≡ ℓ [ZMOD k] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨ℓ * u, by linear_combination (-ℓ) * huv⟩
    have hcd : c ≡ 0 [ZMOD d] := Int.modEq_zero_iff_dvd.2 (dvd_mul_left _ _)
    rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hkd),
      ← Int.modEq_zero_iff_dvd]
    exact and_congr ⟨fun h ↦ h.trans hck.symm, fun h ↦ h.trans hck⟩
      ⟨fun h ↦ h.trans hcd.symm, fun h ↦ h.trans hcd⟩
  rw [Finset.filter_congr fun n _ ↦ hc n]
  have := hf.abs_inv_mul_integral_sub_sum_filter_modEq_le hab hM (k * d) c
  rwa [Nat.cast_mul] at this

end AbsolutelyContinuousOnInterval
