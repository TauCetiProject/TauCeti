/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.DiscSeries
public import TauCeti.NumberTheory.MultipleZeta.IteratedIntegral
public import TauCeti.NumberTheory.MultipleZeta.TruncatedSum
public import TauCeti.NumberTheory.MultipleZeta.Word
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerSeries

/-!
# Multiple zeta values as limits of iterated integrals

For `0 < a ≤ b < 1` let `I_{a,b}(w)` be the iterated integral of a word `w` in the two one-forms
`dt / t` (letter `false`) and `dt / (1 - t)` (letter `true`), the head letter carrying the largest
integration variable (`TauCeti.iteratedIntegral` with the kernels `TauCeti.MultipleZeta.kernel`).
This file proves that for an admissible index `k`
```text
I_{a,b}(0^(k₁-1) 1 ⋯ 0^(k_r-1) 1) → ζ(k₁, …, k_r)   as a → 0⁺ and b → 1⁻ jointly,
```
the integral representation of multiple zeta values in the descending convention.

The proof goes through the lower endpoint `0`. For an *index word* `w` (empty or ending in `1`)
the iterated integral `I_{0,b}(w)` converges absolutely, and is the power series
`∑ₙ cₙ(w) bⁿ` on `[0, 1)`, where the coefficients `cₙ(w) = polylogCoeff w n` follow the recursion
of the iterated integral:
```text
cₙ([]) = [n = 0],   cₙ(0 u) = cₙ(u) / n,   cₙ(1 u) = (c₀(u) + ⋯ + cₙ₋₁(u)) / n.
```
For the word of a positive index `k` the partial sums `c₀ + ⋯ + c_N` are the truncated multiple
zeta sums `ζ_N(k)`, so `I_{0,b}(encode k)` is the one-variable multiple polylogarithm
`∑_{n₁ > ⋯ > n_r > 0} b^{n₁} / (n₁^{k₁} ⋯ n_r^{k_r})`, and in depth one the classical
polylogarithm `Li_n(b)`. Then:

* `a → 0⁺`: `I_{a,b}(w) → I_{0,b}(w)` for index words, by dominated convergence, the iterated
  integrals being antitone in `a`;
* `b → 1⁻`: `I_{0,b}(encode k) → ζ(k)` for admissible `k`, by Abel's limit theorem;
* jointly: the iterated integrals are monotone in `b`, which combines the two limits.

## Main definitions

* `TauCeti.MultipleZeta.polylogCoeff w n`: the `n`-th Taylor coefficient of `b ↦ I_{0,b}(w)`.

## Main statements

* `TauCeti.MultipleZeta.sum_range_succ_polylogCoeff_encode`: the partial sums of the coefficients
  of an encoded positive index are its truncated multiple zeta sums.
* `TauCeti.MultipleZeta.hasSum_polylogCoeff_mul_pow`: `I_{0,b}(w) = ∑ₙ cₙ(w) bⁿ` for index words
  and `0 ≤ b < 1`.
* `TauCeti.MultipleZeta.tendsto_iteratedIntegral_kernel_nhdsGT_zero`: the limit `a → 0⁺`.
* `TauCeti.MultipleZeta.ofReal_iteratedIntegral_kernel_zero_encode_singleton`:
  `I_{0,b}(0^(n-1) 1) = Li_n(b)` for `n ≥ 1`.
* `TauCeti.MultipleZeta.tendsto_iteratedIntegral_kernel_zero_nhdsLT_one`: the limit `b → 1⁻`.
* `TauCeti.MultipleZeta.tendsto_iteratedIntegral_kernel_encode`: the joint endpoint limit
  `I_{a,b}(encode k) → ζ(k)`.

## References

* K. Ihara, M. Kaneko, D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compositio Math. 142 (2006), §1.
* P. Deligne, A. B. Goncharov, *Groupes fondamentaux motiviques de Tate mixte*, Ann. Sci. École
  Norm. Sup. 38 (2005), §§3.11–3.13.
-/

public section

noncomputable section

open Set Filter Topology Finset

open scoped Interval

namespace TauCeti

namespace MultipleZeta

/-- The Taylor coefficients `cₙ(w)` of the iterated integral `b ↦ I_{0,b}(w)` of an index word `w`
at `0`, defined by the recursion `cₙ([]) = [n = 0]`, `cₙ(0 u) = cₙ(u) / n` and
`cₙ(1 u) = (c₀(u) + ⋯ + cₙ₋₁(u)) / n` mirroring `I_{0,b}(c u) = ∫₀ᵇ κ_c(t) I_{0,t}(u) dt`. For
the word of a positive index `k`, `∑ₙ cₙ bⁿ` is the multiple polylogarithm
`∑_{n₁ > ⋯ > n_r > 0} b^{n₁} ∏ᵢ nᵢ^(-kᵢ)`, so that `cₙ` is the sum of the terms of `ζ(k)` with
largest summation variable `n`. -/
def polylogCoeff : List Bool → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | false :: u, n => polylogCoeff u n / n
  | true :: u, n => (∑ m ∈ range n, polylogCoeff u m) / n

@[simp]
theorem polylogCoeff_nil (n : ℕ) : polylogCoeff [] n = if n = 0 then 1 else 0 := by
  simp [polylogCoeff]

@[simp]
theorem polylogCoeff_false_cons (u : List Bool) (n : ℕ) :
    polylogCoeff (false :: u) n = polylogCoeff u n / n := by
  simp [polylogCoeff]

@[simp]
theorem polylogCoeff_true_cons (u : List Bool) (n : ℕ) :
    polylogCoeff (true :: u) n = (∑ m ∈ range n, polylogCoeff u m) / n := by
  simp [polylogCoeff]

/-- A nonempty word has no constant term: `I_{0,0}(c u) = 0`. -/
@[simp]
theorem polylogCoeff_cons_zero (c : Bool) (u : List Bool) : polylogCoeff (c :: u) 0 = 0 := by
  cases c <;> simp

theorem polylogCoeff_nonneg (w : List Bool) (n : ℕ) : 0 ≤ polylogCoeff w n := by
  induction w generalizing n with
  | nil => simp only [polylogCoeff_nil]; split_ifs <;> norm_num
  | cons c u ih =>
    cases c
    · simpa using div_nonneg (ih n) n.cast_nonneg
    · simpa using div_nonneg (sum_nonneg fun m _ ↦ ih m) n.cast_nonneg

/-- The coefficients are at most `1`, so `∑ₙ cₙ(w) bⁿ` converges for `|b| < 1`. -/
theorem polylogCoeff_le_one (w : List Bool) (n : ℕ) : polylogCoeff w n ≤ 1 := by
  induction w generalizing n with
  | nil => simp only [polylogCoeff_nil]; split_ifs <;> norm_num
  | cons c u ih =>
    cases c
    · rw [polylogCoeff_false_cons]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · exact (div_le_self (polylogCoeff_nonneg u n) (by exact_mod_cast hn)).trans (ih n)
    · rw [polylogCoeff_true_cons]
      refine div_le_one_of_le₀ ?_ n.cast_nonneg
      calc ∑ m ∈ range n, polylogCoeff u m ≤ ∑ _m ∈ range n, (1 : ℝ) := sum_le_sum fun m _ ↦ ih m
        _ = n := by simp

/-- A block of `j` leading zeros divides the coefficients by `n ^ j`. -/
@[simp]
theorem polylogCoeff_replicate_false_append (j : ℕ) (w : List Bool) (n : ℕ) :
    polylogCoeff (List.replicate j false ++ w) n = polylogCoeff w n / (n : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, polylogCoeff_false_cons, ih, pow_succ, div_div]

/-- The partial sums of the coefficients of the word of a positive index `k` are the truncated
multiple zeta sums: `c₀ + ⋯ + c_N = ζ_N(k)`. -/
theorem sum_range_succ_polylogCoeff_encode {k : List ℕ} (hk : PositiveIndex k) (N : ℕ) :
    ∑ m ∈ range (N + 1), polylogCoeff (encode k) m = truncatedSum N k := by
  induction k generalizing N with
  | nil => simp [sum_ite_eq']
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := positiveIndex_cons.mp hk
    induction N with
    | zero => simp [polylogCoeff_replicate_false_append]
    | succ N ihN =>
      rw [sum_range_succ, ihN, truncatedSum_succ_cons, encode_cons,
        polylogCoeff_replicate_false_append, polylogCoeff_true_cons, ih hl N]
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp

/-- The coefficients of the word of a positive index `k` are the increments of its truncated
multiple zeta sums. -/
theorem polylogCoeff_encode_succ {k : List ℕ} (hk : PositiveIndex k) (n : ℕ) :
    polylogCoeff (encode k) (n + 1) = truncatedSum (n + 1) k - truncatedSum n k := by
  rw [← sum_range_succ_polylogCoeff_encode hk, ← sum_range_succ_polylogCoeff_encode hk,
    sum_range_succ (n := n + 1)]
  ring

/-- The `(n + 1)`-st coefficient of the word of `a :: l` collects the terms of `ζ(a :: l)` with
largest summation variable `n + 1`: it is `(n + 1)^(-a) ζ_n(l)`. -/
theorem polylogCoeff_encode_cons_succ {a : ℕ} {l : List ℕ} (hk : PositiveIndex (a :: l))
    (n : ℕ) :
    polylogCoeff (encode (a :: l)) (n + 1) = (((n + 1 : ℕ) : ℝ) ^ a)⁻¹ * truncatedSum n l := by
  rw [polylogCoeff_encode_succ hk, truncatedSum_succ_cons]
  ring

/-- For an admissible index `k`, the coefficients of its word sum to `ζ(k)`. -/
theorem hasSum_polylogCoeff_encode {k : List ℕ} (hk : Admissible k) :
    HasSum (polylogCoeff (encode k)) (multipleZeta k) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (polylogCoeff_nonneg _), ← tendsto_add_atTop_iff_nat 1]
  simpa only [sum_range_succ_polylogCoeff_encode hk.positiveIndex] using tendsto_truncatedSum hk

/-- The tail of an index word is an index word, and a one-letter index word is `1`. -/
private theorem isIndexWord_of_cons {c : Bool} {u : List Bool} (hw : IsIndexWord (c :: u)) :
    IsIndexWord u ∧ (c = true ∨ u ≠ []) := by
  rcases eq_or_ne u [] with rfl | hu
  · exact ⟨isIndexWord_nil, .inl ((isIndexWord_singleton c).mp hw)⟩
  · exact ⟨(isIndexWord_cons hu).mp hw, .inr hu⟩

/-- The derivative coefficients `(n + 1) c_{n+1}(c u)` are bounded by `n + 1`, so their power
series converges absolutely on the open unit disc. -/
private theorem summable_abs_succ_mul_polylogCoeff_mul_pow (w : List Bool) {b : ℝ}
    (hb : |b| < 1) :
    Summable fun n : ℕ ↦ |((n : ℝ) + 1) * polylogCoeff w (n + 1)| * |b| ^ n := by
  have hb' : ‖|b|‖ < 1 := by rwa [Real.norm_eq_abs, abs_abs]
  have hsum : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * |b| ^ n :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hb').add
      (summable_geometric_of_lt_one (abs_nonneg b) hb)).congr fun n ↦ by ring
  refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum
  rw [abs_of_nonneg (mul_nonneg (by positivity) (polylogCoeff_nonneg w _))]
  gcongr
  exact mul_le_of_le_one_right (by positivity) (polylogCoeff_le_one w _)

/-- Multiplying the power series of `I_{0,s}(u)` by the kernel `κ_c(s)`: the result is the
derivative series `∑ₙ (n + 1) c_{n+1}(c u) sⁿ`. For `c = 0` this needs `c₀(u) = 0`, that is
`u ≠ []`. -/
private theorem hasSum_kernel_mul {c : Bool} {u : List Bool} (hcu : c = true ∨ u ≠ []) {s x : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hu : HasSum (fun n ↦ polylogCoeff u n * s ^ n) x) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * polylogCoeff (c :: u) (n + 1) * s ^ n)
      (kernel c s * x) := by
  cases c
  · obtain ⟨d, v, rfl⟩ := List.exists_cons_of_ne_nil (hcu.resolve_left Bool.false_ne_true)
    have h := ((hasSum_nat_add_iff' 1).mpr hu).mul_left s⁻¹
    simp only [sum_range_one, polylogCoeff_cons_zero, zero_mul, sub_zero] at h
    rw [kernel_false]
    refine h.congr_fun fun n ↦ ?_
    simp only [polylogCoeff_false_cons, Nat.cast_add_one]
    field_simp
    ring
  · -- The Cauchy product of `∑ₙ cₙ(u) sⁿ` with the geometric series `∑ₙ sⁿ = (1 - s)⁻¹`.
    have hf : Summable fun n ↦ ‖polylogCoeff u n * s ^ n‖ :=
      hu.summable.congr fun n ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (polylogCoeff_nonneg u n) (by positivity))]
    have hg : Summable fun n ↦ ‖s ^ n‖ :=
      (summable_geometric_of_lt_one hs₀.le hs₁).congr fun n ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
    have h := hasSum_sum_range_mul_of_summable_norm hf hg
    rw [hu.tsum_eq, tsum_geometric_of_lt_one hs₀.le hs₁] at h
    rw [kernel_true, mul_comm]
    refine h.congr_fun fun n ↦ ?_
    rw [polylogCoeff_true_cons, Nat.cast_add_one, mul_div_cancel₀ _ (by positivity), sum_mul]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.mp hm))]

/-- **The iterated integral from `0` as a power series.** For an index word `w` (empty or ending
in `1`) and `0 ≤ b < 1`, the iterated integral `I_{0,b}(w)` is `∑ₙ cₙ(w) bⁿ`. For the word of a
positive index this is the one-variable multiple polylogarithm. -/
theorem hasSum_polylogCoeff_mul_pow {w : List Bool} (hw : IsIndexWord w) {b : ℝ} (hb₀ : 0 ≤ b)
    (hb₁ : b < 1) :
    HasSum (fun n ↦ polylogCoeff w n * b ^ n) (iteratedIntegral kernel 0 b w) := by
  induction w generalizing b with
  | nil =>
    simp only [polylogCoeff_nil, ite_mul, one_mul, zero_mul, iteratedIntegral_nil]
    convert hasSum_ite_eq 0 (1 : ℝ) using 2 with n
    split_ifs with h <;> simp [h]
  | cons c u ih =>
    obtain ⟨hu, hcu⟩ := isIndexWord_of_cons hw
    have h := hasSum_mul_integral_pow
      (summable_abs_succ_mul_polylogCoeff_mul_pow (c :: u) (by rwa [abs_of_nonneg hb₀]))
      (g := fun s ↦ kernel c s * iteratedIntegral kernel 0 s u) fun s hs ↦ by
        rw [uIoc_of_le hb₀] at hs
        exact hasSum_kernel_mul hcu hs.1 (hs.2.trans_lt hb₁) (ih hu hs.1.le (hs.2.trans_lt hb₁))
    rw [← iteratedIntegral_cons] at h
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [sum_range_one, polylogCoeff_cons_zero, zero_mul, sub_zero]
    refine h.congr_fun fun n ↦ ?_
    rw [integral_pow]
    field_simp
    ring

/-- For `a, b ∈ (0, 1)`, the integrand `κ_c(s) I_{a,s}(u)` of `I_{a,b}(c :: u)` is integrable on
`[[a, b]]`, being continuous on `(0, 1)`. -/
theorem intervalIntegrable_kernel_mul_iteratedIntegral (c : Bool) (u : List Bool) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    IntervalIntegrable (fun s ↦ kernel c s * iteratedIntegral kernel a s u) MeasureTheory.volume
      a b :=
  ContinuousOn.intervalIntegrable (((continuousOn_kernel c).mul (continuousOn_iteratedIntegral
    isOpen_Ioo ordConnected_Ioo continuousOn_kernel ha u)).mono
      (ordConnected_Ioo.uIcc_subset ha hb))

/-- For an index word `c :: u` and `0 ≤ b < 1`, the integrand `κ_c(s) I_{0,s}(u)` of
`I_{0,b}(c :: u)` is integrable on `[0, b]`: it is the derivative series of `I_{0,s}(c :: u)`. -/
theorem intervalIntegrable_kernel_mul_iteratedIntegral_zero {c : Bool} {u : List Bool}
    (hw : IsIndexWord (c :: u)) {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    IntervalIntegrable (fun s ↦ kernel c s * iteratedIntegral kernel 0 s u) MeasureTheory.volume
      0 b := by
  obtain ⟨hu, hcu⟩ := isIndexWord_of_cons hw
  refine intervalIntegrable_of_hasSum_mul_pow
    (summable_abs_succ_mul_polylogCoeff_mul_pow (c :: u) (by rwa [abs_of_nonneg hb₀])) ?_
  intro s hs
  rw [uIoc_of_le hb₀] at hs
  exact hasSum_kernel_mul hcu hs.1 (hs.2.trans_lt hb₁)
    (hasSum_polylogCoeff_mul_pow hu hs.1.le (hs.2.trans_lt hb₁))

/-- The two integrability statements combined, for an index word and `0 ≤ a ≤ b < 1`. -/
private theorem intervalIntegrable_kernel_mul_iteratedIntegral_of_nonneg {c : Bool}
    {u : List Bool} (hw : IsIndexWord (c :: u)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < 1) :
    IntervalIntegrable (fun s ↦ kernel c s * iteratedIntegral kernel a s u) MeasureTheory.volume
      a b := by
  rcases ha.eq_or_lt with rfl | ha
  · exact intervalIntegrable_kernel_mul_iteratedIntegral_zero hw hab hb
  · exact intervalIntegrable_kernel_mul_iteratedIntegral c u ⟨ha, hab.trans_lt hb⟩
      ⟨ha.trans_le hab, hb⟩

/-- The iterated integral of an index word is antitone in the lower endpoint on `[0, b]`: the
integration simplex shrinks as `a` grows. -/
theorem antitoneOn_iteratedIntegral_kernel_left {w : List Bool} (hw : IsIndexWord w) {b : ℝ}
    (hb : b < 1) : AntitoneOn (fun a ↦ iteratedIntegral kernel a b w) (Icc 0 b) := by
  induction w generalizing b with
  | nil => exact fun _ _ _ _ _ ↦ by simp
  | cons c u ih =>
    intro a' ha' a ha haa'
    obtain ⟨hu, -⟩ := isIndexWord_of_cons hw
    have hint := intervalIntegrable_kernel_mul_iteratedIntegral_of_nonneg hw ha'.1 ha'.2 hb
    have h₁ : IntervalIntegrable (fun s ↦ kernel c s * iteratedIntegral kernel a' s u)
        MeasureTheory.volume a' a :=
      hint.mono_set (by rw [uIcc_of_le haa', uIcc_of_le ha'.2]; exact Icc_subset_Icc_right ha.2)
    have h₂ : IntervalIntegrable (fun s ↦ kernel c s * iteratedIntegral kernel a' s u)
        MeasureTheory.volume a b :=
      hint.mono_set (by rw [uIcc_of_le ha.2, uIcc_of_le ha'.2]; exact Icc_subset_Icc_left haa')
    simp only [iteratedIntegral_cons]
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
    refine le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg haa' fun s hs ↦
      mul_nonneg (kernel_nonneg c (ha'.1.trans hs.1) (hs.2.trans_lt (ha.2.trans_lt hb)))
        (iteratedIntegral_kernel_nonneg ha'.1 hs.1 (hs.2.trans_lt (ha.2.trans_lt hb)) u)) ?_
    refine intervalIntegral.integral_mono_on ha.2
      (intervalIntegrable_kernel_mul_iteratedIntegral_of_nonneg hw ha.1 ha.2 hb) h₂ fun s hs ↦
        mul_le_mul_of_nonneg_left ?_ (kernel_nonneg c (ha.1.trans hs.1) (hs.2.trans_lt hb))
    exact ih hu (hs.2.trans_lt hb) ⟨ha'.1, haa'.trans hs.1⟩ ⟨ha.1, hs.1⟩ haa'

/-- The iterated integral of an index word is monotone in the upper endpoint on `[a, 1)`, for
`0 ≤ a`. -/
theorem monotoneOn_iteratedIntegral_kernel_right {w : List Bool} (hw : IsIndexWord w) {a : ℝ}
    (ha : 0 ≤ a) : MonotoneOn (fun b ↦ iteratedIntegral kernel a b w) (Ico a 1) := by
  intro b hb b' hb' hbb'
  rcases w with _ | ⟨c, u⟩
  · simp
  have hint := intervalIntegrable_kernel_mul_iteratedIntegral_of_nonneg hw ha hb'.1 hb'.2
  have h₁ : IntervalIntegrable (fun s ↦ kernel c s * iteratedIntegral kernel a s u)
      MeasureTheory.volume a b :=
    hint.mono_set (by rw [uIcc_of_le hb.1, uIcc_of_le hb'.1]; exact Icc_subset_Icc_right hbb')
  have h₂ : IntervalIntegrable (fun s ↦ kernel c s * iteratedIntegral kernel a s u)
      MeasureTheory.volume b b' :=
    hint.mono_set (by rw [uIcc_of_le hbb', uIcc_of_le hb'.1]; exact Icc_subset_Icc_left hb.1)
  simp only [iteratedIntegral_cons]
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hbb' fun s hs ↦ ?_)
  exact mul_nonneg (kernel_nonneg c (ha.trans (hb.1.trans hs.1)) (hs.2.trans_lt hb'.2))
    (iteratedIntegral_kernel_nonneg ha (hb.1.trans hs.1) (hs.2.trans_lt hb'.2) u)

/-- **The limit at the lower endpoint.** For an index word `w` and `0 < b < 1`, the iterated
integral `I_{a,b}(w)` tends to `I_{0,b}(w)` as `a → 0⁺`. -/
theorem tendsto_iteratedIntegral_kernel_nhdsGT_zero {w : List Bool} (hw : IsIndexWord w) {b : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) :
    Tendsto (fun a ↦ iteratedIntegral kernel a b w) (𝓝[>] 0)
      (𝓝 (iteratedIntegral kernel 0 b w)) := by
  induction w generalizing b with
  | nil => simp
  | cons c u ih =>
    obtain ⟨hu, -⟩ := isIndexWord_of_cons hw
    -- Extend the integrand of `I_{a,b}(c :: u)` by zero to `(0, b]` and apply dominated
    -- convergence, with the integrand of `I_{0,b}(c :: u)` as the dominating function.
    let F : ℝ → ℝ → ℝ := fun a ↦
      (Ioc a b).indicator fun s ↦ kernel c s * iteratedIntegral kernel a s u
    have hF : ∀ a ∈ Ioo 0 b, iteratedIntegral kernel a b (c :: u) = ∫ s in 0..b, F a s := by
      intro a ha
      rw [iteratedIntegral_cons, intervalIntegral.integral_of_le ha.2.le,
        intervalIntegral.integral_of_le hb₀.le,
        MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_left ha.1.le)]
    have hIoo : Ioo 0 b ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hb₀
    rw [iteratedIntegral_cons]
    refine Tendsto.congr' (eventually_of_mem hIoo fun a ha ↦ (hF a ha).symm) ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (intervalIntegrable_kernel_mul_iteratedIntegral_of_nonneg hw le_rfl hb₀.le hb₁) ?_
    · filter_upwards [hIoo] with a ha
      rw [uIoc_of_le hb₀.le]
      refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc).indicator measurableSet_Ioc
      exact ((continuousOn_kernel c).mul (continuousOn_iteratedIntegral isOpen_Ioo
        ordConnected_Ioo continuousOn_kernel ⟨ha.1, ha.2.trans hb₁⟩ u)).mono
        (Ioc_subset_Ioo_right hb₁)
    · filter_upwards [hIoo] with a ha
      refine .of_forall fun s hs ↦ ?_
      rw [uIoc_of_le hb₀.le] at hs
      have hk := kernel_nonneg c hs.1.le (hs.2.trans_lt hb₁)
      by_cases has : s ∈ Ioc a b
      · simp only [F, indicator_of_mem has]
        rw [Real.norm_of_nonneg (mul_nonneg hk (iteratedIntegral_kernel_nonneg ha.1.le has.1.le
          (hs.2.trans_lt hb₁) u))]
        exact mul_le_mul_of_nonneg_left (antitoneOn_iteratedIntegral_kernel_left hu
          (hs.2.trans_lt hb₁) ⟨le_rfl, hs.1.le⟩ ⟨ha.1.le, has.1.le⟩ ha.1.le) hk
      · simp only [F, indicator_of_notMem has, norm_zero]
        exact mul_nonneg hk (iteratedIntegral_kernel_nonneg le_rfl hs.1.le (hs.2.trans_lt hb₁) u)
    · refine .of_forall fun s hs ↦ ?_
      rw [uIoc_of_le hb₀.le] at hs
      refine Tendsto.congr' ?_ ((ih hu hs.1 (hs.2.trans_lt hb₁)).const_mul (kernel c s))
      filter_upwards [Ioo_mem_nhdsGT hs.1] with a ha
      simp only [F, indicator_of_mem (show s ∈ Ioc a b from ⟨ha.2, hs.2⟩)]

/-- For `n ≥ 1` and `0 ≤ b < 1`, the iterated integral `I_{0,b}(0^(n-1) 1)` is the classical
polylogarithm `Li_n(b) = ∑_{m ≥ 1} b^m / m^n`. -/
theorem ofReal_iteratedIntegral_kernel_zero_encode_singleton {n : ℕ} (hn : 0 < n) {b : ℝ}
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    (iteratedIntegral kernel 0 b (encode [n]) : ℂ) = Polylog.polylog n b := by
  have h := (hasSum_nat_add_iff' 1).mpr
    (hasSum_polylogCoeff_mul_pow (isIndexWord_encode [n]) hb₀ hb₁)
  simp only [sum_range_one, pow_zero, mul_one] at h
  rw [show polylogCoeff (encode [n]) 0 = 0 by simp [polylogCoeff_replicate_false_append],
    sub_zero] at h
  refine (Complex.hasSum_ofReal.mpr h).unique ((Polylog.hasSum_polylog n (by
    rwa [Complex.norm_real, Real.norm_of_nonneg hb₀])).congr_fun fun m ↦ ?_)
  rw [polylogCoeff_encode_cons_succ (by simpa using hn), truncatedSum_nil, zpow_natCast]
  push_cast
  ring

/-- **The polylogarithm as a limit of iterated integrals.** For `n ≥ 1` and `0 < b < 1`, the
iterated integral `I_{a,b}(0^(n-1) 1)` tends to `Li_n(b)` as `a → 0⁺`. -/
theorem tendsto_iteratedIntegral_kernel_encode_singleton {n : ℕ} (hn : 0 < n) {b : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) :
    Tendsto (fun a ↦ (iteratedIntegral kernel a b (encode [n]) : ℂ)) (𝓝[>] 0)
      (𝓝 (Polylog.polylog n b)) := by
  rw [← ofReal_iteratedIntegral_kernel_zero_encode_singleton hn hb₀.le hb₁]
  exact (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_iteratedIntegral_kernel_nhdsGT_zero (isIndexWord_encode [n]) hb₀ hb₁)

/-- For an admissible index `k` and `0 ≤ a ≤ b < 1`, the iterated integral of its word is at most
`ζ(k)`. -/
theorem iteratedIntegral_kernel_encode_le {k : List ℕ} (hk : Admissible k) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b < 1) : iteratedIntegral kernel a b (encode k) ≤ multipleZeta k :=
  (antitoneOn_iteratedIntegral_kernel_left (isIndexWord_encode k) hb ⟨le_rfl, ha.trans hab⟩
    ⟨ha, hab⟩ ha).trans <| hasSum_le
      (fun n ↦ mul_le_of_le_one_right (polylogCoeff_nonneg _ n) (pow_le_one₀ (ha.trans hab) hb.le))
      (hasSum_polylogCoeff_mul_pow (isIndexWord_encode k) (ha.trans hab) hb)
      (hasSum_polylogCoeff_encode hk)

/-- **The limit at the upper endpoint.** For an admissible index `k`, the iterated integral
`I_{0,b}(encode k)` tends to `ζ(k)` as `b → 1⁻`, by Abel's limit theorem for its power series. -/
theorem tendsto_iteratedIntegral_kernel_zero_nhdsLT_one {k : List ℕ} (hk : Admissible k) :
    Tendsto (fun b ↦ iteratedIntegral kernel 0 b (encode k)) (𝓝[<] 1) (𝓝 (multipleZeta k)) := by
  refine (Real.tendsto_tsum_powerSeries_nhdsWithin_lt
    (hasSum_polylogCoeff_encode hk).tendsto_sum_nat).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb
  exact (hasSum_polylogCoeff_mul_pow (isIndexWord_encode k) hb.1.le hb.2).tsum_eq

/-- **Multiple zeta values as iterated integrals.** For an admissible index `k`, the iterated
integral `I_{a,b}(0^(k₁-1) 1 ⋯ 0^(k_r-1) 1)` tends to `ζ(k₁, …, k_r)` as `a → 0⁺` and `b → 1⁻`
jointly. -/
theorem tendsto_iteratedIntegral_kernel_encode {k : List ℕ} (hk : Admissible k) :
    Tendsto (fun p : ℝ × ℝ ↦ iteratedIntegral kernel p.1 p.2 (encode k)) (𝓝[>] 0 ×ˢ 𝓝[<] 1)
      (𝓝 (multipleZeta k)) := by
  have hhalf : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[<] 1,
      p.1 ∈ Set.Ioo 0 (1 / 2) ∧ p.2 ∈ Set.Ioo (1 / 2) 1 :=
    (eventually_mem_set.2 (Ioo_mem_nhdsGT (by norm_num))).prod_mk
      (eventually_mem_set.2 (Ioo_mem_nhdsLT (by norm_num)))
  refine tendsto_order.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · -- Choose `b₀ < 1` with `x < I_{0,b₀}`, then `a₀ > 0` with `x < I_{a,b₀}` for `a < a₀`;
    -- monotonicity in the upper endpoint gives `x < I_{a,b}` for `b₀ ≤ b < 1`.
    obtain ⟨b₀, hb₀x, hb₀⟩ := ((tendsto_iteratedIntegral_kernel_zero_nhdsLT_one hk).eventually
      (lt_mem_nhds hx)).and (Ioo_mem_nhdsLT zero_lt_one) |>.exists
    have ha := (tendsto_iteratedIntegral_kernel_nhdsGT_zero (isIndexWord_encode k) hb₀.1
      hb₀.2).eventually (lt_mem_nhds hb₀x)
    filter_upwards [(ha.and (eventually_mem_set.2 (Ioo_mem_nhdsGT hb₀.1))).prod_mk
        (eventually_mem_set.2 (Ioo_mem_nhdsLT hb₀.2))]
      with p ⟨⟨hpx, hp₁⟩, hp₂⟩
    exact hpx.trans_le (monotoneOn_iteratedIntegral_kernel_right (isIndexWord_encode k) hp₁.1.le
      ⟨hp₁.2.le, hb₀.2⟩ ⟨hp₁.2.le.trans hp₂.1.le, hp₂.2⟩ hp₂.1.le)
  · filter_upwards [hhalf] with p ⟨hp₁, hp₂⟩
    exact (iteratedIntegral_kernel_encode_le hk hp₁.1.le (hp₁.2.trans hp₂.1).le hp₂.2).trans_lt hx

end MultipleZeta

end TauCeti
