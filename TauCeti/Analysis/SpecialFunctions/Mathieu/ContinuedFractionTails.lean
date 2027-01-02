/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.ReductionOfOrder
public import TauCeti.Analysis.SpecialFunctions.Mathieu.Floquet.Fourier
public import TauCeti.Analysis.SpecialFunctions.Mathieu.FourierSeries
import TauCeti.Algebra.ContinuedFractions.DominantDenominators
import TauCeti.Algebra.ContinuedFractions.Nested
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# The continued-fraction tails of Mathieu's equation

The continued fractions of DLMF §28.6 and 28.15.2 are built from the tails
`q²/(k² - a - q²/((k + 2)² - a - q²/((k + 4)² - a - ⋯)))`. The nested quotient with `n` levels is
`TauCeti.mathieuTail a q k n`. If `x` solves the three-term recurrence
`q (xₙ + xₙ₊₂) = (a - (k + 2n)²) xₙ₊₁` of the Fourier coefficients of solutions of Mathieu's
equation, grows at most geometrically, and `x₀ ≠ 0`, then the nested quotients converge to
`-q x₁/x₀`. No condition on zeros among the other `xₙ` is needed.

For the coefficients `c` of a solution `∑ₙ c(n) e^{i(ν + 2n)z}` this gives the ratios
`-q c(m + 1)/c(m)` and, in the other direction, `-q c(m - 1)/c(m)`, whenever `c(m) ≠ 0`; adding them
gives the continued-fraction equation for the parameter `a`. An even or odd solution of period or
antiperiod `π` has `ν = 0` or `ν = 1`, respectively. At nonnegative frequencies with `c(m) ≠ 0`,
`c(m + 1)/c(m)` is the quotient of consecutive cosine or sine coefficients `A` or `B`.
The exception is the cosine expansion for `ν = 0` and `m = 0`, where `c(1)/c(0) = A₂/(2A₀)`.

## Main definitions

* `TauCeti.mathieuTail a q k n`: the nested quotient with `n` levels.

## Main results

* `TauCeti.mathieuTail_eq_neg_convs'`, `TauCeti.mathieuTail_eq_neg_convs`: up to sign it is the
  nested evaluation of a `TauCeti.contFrac`, and the convergent if no nested denominator vanishes.
* `TauCeti.exists_forall_mathieuTail_nestedDen_ne_zero`,
  `TauCeti.eventually_forall_mathieuTail_nestedDen_ne_zero`: no nested denominator vanishes if the
  tail starts at a large index, or if `q ≠ 0` and there are sufficiently many levels.
* `TauCeti.tendsto_mathieuTail`: convergence for a solution of the recurrence.
* `TauCeti.IsMathieuRecurrence.tendsto_mathieuTail`,
  `TauCeti.IsMathieuRecurrence.tendsto_mathieuTail_neg`: the two directions of a bounded solution
  `c : ℤ → ℂ` of the recurrence.
* `TauCeti.IsMathieuRecurrence.tendsto_mathieuTail_add_mathieuTail_neg`: the sum of the two tails at
  `m` converges to `(ν + 2m)² - a` (DLMF 28.15.2).
* `TauCeti.IsMathieuSolution.tendsto_mathieuTail_mathieuFloquetCoeff`: the case of the Fourier
  coefficients of a Floquet solution.

## References

* NIST Digital Library of Mathematical Functions, 28.6.16–28.6.19, 28.15.2.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §19.61.
* The convergence of the nested quotients without conditions on intermediate coefficients was
  formalized earlier by B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/Mathieu/ContinuedFractionTails.lean`, by a contraction argument.
-/

public section

open Asymptotics Complex Filter
open scoped Real Topology

namespace TauCeti

section Field

variable {K : Type*} [Field K]

/-- The nested quotient `q²/(k² - a - q²/((k + 2)² - a - ⋯))` with `n` levels, a finite tail of the
continued fractions of DLMF 28.6.16–28.6.19 and 28.15.2. -/
def mathieuTail (a q : K) : K → ℕ → K
  | _, 0 => 0
  | k, n + 1 => q ^ 2 / (k ^ 2 - a - mathieuTail a q (k + 2) n)

/-- With no level, `mathieuTail` is `0`. -/
@[simp]
theorem mathieuTail_zero (a q k : K) : mathieuTail a q k 0 = 0 := by
  rw [mathieuTail]

/-- The recursion of `mathieuTail`: one more level on top. -/
theorem mathieuTail_succ (a q k : K) (n : ℕ) :
    mathieuTail a q k (n + 1) = q ^ 2 / (k ^ 2 - a - mathieuTail a q (k + 2) n) := by
  rw [mathieuTail]

/-- For `q = 0` every `mathieuTail` is `0`. -/
@[simp]
theorem mathieuTail_zero_right (a k : K) (n : ℕ) : mathieuTail a 0 k n = 0 := by
  cases n <;> simp [mathieuTail_succ]

/-- `mathieuTail` commutes with field homomorphisms, for example with the inclusion of `ℝ` in
`ℂ`. -/
@[simp]
theorem _root_.RingHom.map_mathieuTail {L : Type*} [Field L] (φ : K →+* L) (a q k : K) (n : ℕ) :
    φ (mathieuTail a q k n) = mathieuTail (φ a) (φ q) (φ k) n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih => simp only [mathieuTail_succ, map_div₀, map_sub, map_pow, map_add, map_ofNat, ih]

/-- `mathieuTail a q k` is minus the nested evaluation of the continued fraction
`-q²/(k² - a + -q²/((k + 2)² - a + ⋯))`. -/
theorem mathieuTail_eq_neg_convs' (a q k : K) (n : ℕ) :
    mathieuTail a q k n =
      -(contFrac (fun _ ↦ -q ^ 2) fun i ↦ (k + 2 * ((i : K) - 1)) ^ 2 - a).convs' n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have hb : (fun i : ℕ ↦ (k + 2 * (((i + 1 : ℕ) : K) - 1)) ^ 2 - a) =
        fun i : ℕ ↦ (k + 2 + 2 * ((i : K) - 1)) ^ 2 - a := by
      funext i
      push_cast
      ring
    rw [mathieuTail_succ, contFrac_convs'_succ, ih, hb, neg_div, neg_neg, sub_neg_eq_add]
    simp

/-- The tail of the continued fraction of `mathieuTail a q k` after `m` levels is the one of
`mathieuTail a q (k + 2m)`. -/
private lemma convs'_tail_eq (a q k : K) (m n : ℕ) :
    (contFrac (fun _ ↦ -q ^ 2) fun i ↦ (k + 2 * (((i + m : ℕ) : K) - 1)) ^ 2 - a).convs' n =
      -mathieuTail a q (k + 2 * m) n := by
  have hb : (fun i : ℕ ↦ (k + 2 * (((i + m : ℕ) : K) - 1)) ^ 2 - a) =
      fun i : ℕ ↦ (k + 2 * m + 2 * ((i : K) - 1)) ^ 2 - a := by
    funext i
    push_cast
    ring
  rw [hb, mathieuTail_eq_neg_convs', neg_neg]

/-- The nested quotient `mathieuTail a q k n` is minus the `n`-th convergent of the continued
fraction `-q²/(k² - a + -q²/((k + 2)² - a + ⋯))` if none of its nested denominators vanishes. -/
theorem mathieuTail_eq_neg_convs {a q k : K} {n : ℕ}
    (h : ∀ j < n, (k + 2 * j) ^ 2 - a - mathieuTail a q (k + 2 * (j + 1)) (n - (j + 1)) ≠ 0) :
    mathieuTail a q k n =
      -(contFrac (fun _ ↦ -q ^ 2) fun i ↦ (k + 2 * ((i : K) - 1)) ^ 2 - a).convs n := by
  rw [mathieuTail_eq_neg_convs', contFrac_convs'_eq_convs fun j hj ↦ ?_]
  rw [convs'_tail_eq]
  simpa [sub_eq_add_neg] using h j hj

end Field

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {a q k : 𝕜}

/-- The partial denominators `(k + 2(i - 1))² - a` dominate the constant partial numerators. -/
private lemma tendsto_norm_sub (a q k : 𝕜) :
    Tendsto (fun i : ℕ ↦ ‖(k + 2 * ((i : 𝕜) - 1)) ^ 2 - a‖ - ‖-q ^ 2‖) atTop atTop := by
  have hq : (fun _ : ℕ ↦ -q ^ 2) =O[atTop] fun _ ↦ (1 : ℝ) :=
    .of_bound ‖-q ^ 2‖ (.of_forall fun _ ↦ by simp)
  refine (hq.tendsto_norm_div_norm_add_one_atTop ?_).norm_sub_norm_atTop
  refine tendsto_norm_atTop_iff_cobounded.2 ?_
  have h : Tendsto (fun i : ℕ ↦ (i : 𝕜)) atTop (Bornology.cobounded 𝕜) :=
    tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
  exact (tendsto_sub_const_cobounded a).comp ((tendsto_pow_cobounded_cobounded two_ne_zero).comp
    ((tendsto_const_add_cobounded k).comp ((tendsto_mul_left_cobounded two_ne_zero).comp
      ((tendsto_sub_const_cobounded 1).comp h))))

/-- There is an `m₀` such that for `m ≥ m₀` no nested denominator of any finite tail
`mathieuTail a q (k + 2m) n` vanishes. -/
theorem exists_forall_mathieuTail_nestedDen_ne_zero (a q k : 𝕜) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n : ℕ, ∀ j < n, (k + 2 * m + 2 * j) ^ 2 - a -
      mathieuTail a q (k + 2 * m + 2 * (j + 1)) (n - (j + 1)) ≠ 0 := by
  obtain ⟨m₀, h⟩ := ((tendsto_norm_sub a q k).eventually_ge_atTop 1).mono
    (fun _ h ↦ le_sub_iff_add_le'.1 h) |>.exists_forall_contFrac_nestedDen_ne_zero
  refine ⟨m₀, fun m hm n j hj ↦ ?_⟩
  have h := h m hm n j hj
  simp only [add_assoc _ (j + 1) m] at h
  rw [convs'_tail_eq] at h
  convert h using 1
  push_cast
  ring_nf

/-- If `q ≠ 0`, no nested denominator of `mathieuTail a q k n` vanishes for large `n`. -/
theorem eventually_forall_mathieuTail_nestedDen_ne_zero (hq : q ≠ 0) (a k : 𝕜) :
    ∀ᶠ n : ℕ in atTop, ∀ j < n, (k + 2 * j) ^ 2 - a -
      mathieuTail a q (k + 2 * (j + 1)) (n - (j + 1)) ≠ 0 := by
  filter_upwards [eventually_forall_contFrac_nestedDen_ne_zero 0
    (fun _ _ ↦ neg_ne_zero.2 (pow_ne_zero 2 hq))
    (((tendsto_norm_sub a q k).eventually_ge_atTop 1).mono fun _ h ↦
      le_sub_iff_add_le'.1 h)] with n hn j hj
  have h := hn j hj
  simp only [add_zero] at h
  rw [convs'_tail_eq] at h
  simpa [sub_eq_add_neg] using h

/-- **Convergence of the continued-fraction tails.** Let `x` be a solution of
`q (xₙ + xₙ₊₂) = (a - (k + 2n)²) xₙ₊₁` that grows at most geometrically. If `x₀ ≠ 0`, the nested
quotients `q²/(k² - a - q²/((k + 2)² - a - ⋯))` converge to `-q x₁/x₀`. -/
theorem tendsto_mathieuTail {x : ℕ → 𝕜}
    (hx : ∀ n : ℕ, q * (x n + x (n + 2)) = (a - (k + 2 * n) ^ 2) * x (n + 1)) {r : ℝ}
    (hr : x =O[atTop] (r ^ ·)) (h₀ : x 0 ≠ 0) :
    Tendsto (mathieuTail a q k) atTop (𝓝 (-(q * x 1 / x 0))) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [zero_mul, zero_div, neg_zero]
    exact tendsto_const_nhds.congr fun n ↦ (mathieuTail_zero_right a k n).symm
  -- `(-q)ⁿ xₙ` solves the recurrence that belongs to the continued fraction.
  have hf : IsRecurrenceSolution (fun _ ↦ -q ^ 2) (fun i ↦ (k + 2 * ((i : 𝕜) - 1)) ^ 2 - a)
      fun n ↦ (-q) ^ n * x n := by
    refine isRecurrenceSolution_iff.2 fun n hn ↦ ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination -(-q) ^ (n + 1) * hx n
  have hO : (fun n ↦ (-q) ^ n * x n) =O[atTop] ((‖q‖ * r) ^ ·) := by
    simp only [mul_pow]
    exact (IsBigO.of_bound 1 (.of_forall fun n ↦ by simp)).mul hr
  have h := hf.tendsto_convs'_tail (fun _ _ ↦ neg_ne_zero.2 (pow_ne_zero 2 hq))
    (tendsto_norm_sub a q k) hO (k := 0) (by simpa using h₀)
  simp only [add_zero, zero_add, pow_one, pow_zero, one_mul] at h
  refine (h.neg.congr fun n ↦ (mathieuTail_eq_neg_convs' a q k n).symm).trans_eq ?_
  rw [neg_neg, neg_mul, neg_div]

end RCLike

section Recurrence

variable {a q ν : ℂ} {c : ℤ → ℂ} {w : ℂ → ℂ}

/-- A bounded sequence on `ℤ`, sampled along `ℕ`, is `O(1ⁿ)`. -/
private lemma isBigO_one_pow {M : ℝ} (hM : ∀ n, ‖c n‖ ≤ M) (g : ℕ → ℤ) :
    (fun n ↦ c (g n)) =O[atTop] ((1 : ℝ) ^ ·) :=
  .of_bound M (.of_forall fun n ↦ by simpa using hM (g n))

/-- Reflect the indices and negate the Floquet exponent. -/
private lemma reflect_recurrence (h : IsMathieuRecurrence a q ν c) :
    IsMathieuRecurrence a q (-ν) (fun n ↦ c (-n)) := by
  refine isMathieuRecurrence_def.2 fun n ↦ ?_
  have he := isMathieuRecurrence_def.1 h (-n)
  rw [Int.cast_neg] at he
  rw [show -(n - 1) = -n + 1 by omega, show -(n + 1) = -n - 1 by omega,
    add_comm (c (-n + 1)), show -ν + 2 * n = -(ν + 2 * -(n : ℂ)) by ring, neg_sq]
  exact he

/-- For a bounded solution `c` of `(a - (ν + 2n)²) c(n) = q (c(n - 1) + c(n + 1))` with
`c(m) ≠ 0`, the tails that start at the index `ν + 2(m + 1)` converge to `-q c(m + 1)/c(m)`. -/
theorem IsMathieuRecurrence.tendsto_mathieuTail (h : IsMathieuRecurrence a q ν c) {M : ℝ}
    (hM : ∀ n, ‖c n‖ ≤ M) {m : ℤ} (hm : c m ≠ 0) :
    Tendsto (mathieuTail a q (ν + 2 * (m + 1))) atTop (𝓝 (-(q * c (m + 1) / c m))) := by
  have hx (n : ℕ) : q * (c (m + n) + c (m + (n + 2 : ℕ))) =
      (a - (ν + 2 * (m + 1) + 2 * n) ^ 2) * c (m + (n + 1 : ℕ)) := by
    have h := isMathieuRecurrence_def.1 h (m + (n + 1 : ℕ))
    have h₁ : m + (n + 1 : ℕ) - 1 = m + n := by push_cast; ring
    have h₂ : m + (n + 1 : ℕ) + 1 = m + (n + 2 : ℕ) := by push_cast; ring
    rw [h₁, h₂] at h
    push_cast at h ⊢
    linear_combination -h
  simpa using TauCeti.tendsto_mathieuTail (x := fun n : ℕ ↦ c (m + n)) hx
    (isBigO_one_pow hM _) (by simpa using hm)

/-- For a bounded solution `c` of `(a - (ν + 2n)²) c(n) = q (c(n - 1) + c(n + 1))` with
`c(m) ≠ 0`, the tails `q²/((ν + 2(m - 1))² - a - q²/((ν + 2(m - 2))² - a - ⋯))` converge to
`-q c(m - 1)/c(m)`. -/
theorem IsMathieuRecurrence.tendsto_mathieuTail_neg (h : IsMathieuRecurrence a q ν c) {M : ℝ}
    (hM : ∀ n, ‖c n‖ ≤ M) {m : ℤ} (hm : c m ≠ 0) :
    Tendsto (mathieuTail a q (-(ν + 2 * (m - 1)))) atTop (𝓝 (-(q * c (m - 1) / c m))) := by
  have ht := (reflect_recurrence h).tendsto_mathieuTail (fun n ↦ hM (-n))
    (m := -m) (by simpa using hm)
  rw [Int.cast_neg, neg_neg, show -(-m + 1) = m - 1 by omega,
    show -ν + 2 * (-(m : ℂ) + 1) = -(ν + 2 * (m - 1)) by ring] at ht
  exact ht

/-- **The continued-fraction equation** (DLMF 28.15.2). For a bounded solution `c` of the recurrence
with `c(m) ≠ 0`, the sum of the two continued fractions that start at the neighbours of `m` is
`(ν + 2m)² - a`. -/
theorem IsMathieuRecurrence.tendsto_mathieuTail_add_mathieuTail_neg
    (h : IsMathieuRecurrence a q ν c) {M : ℝ} (hM : ∀ n, ‖c n‖ ≤ M) {m : ℤ} (hm : c m ≠ 0) :
    Tendsto (fun n ↦ mathieuTail a q (ν + 2 * (m + 1)) n +
      mathieuTail a q (-(ν + 2 * (m - 1))) n) atTop (𝓝 ((ν + 2 * m) ^ 2 - a)) := by
  refine ((h.tendsto_mathieuTail hM hm).add (h.tendsto_mathieuTail_neg hM hm)).trans_eq ?_
  congr 1
  field_simp
  linear_combination isMathieuRecurrence_def.1 h m

/-- **The tails converge to the quotients of consecutive Fourier coefficients.** Let `w` be a
solution of Mathieu's equation with `w(z + π) = e^{iπν} w(z)`, and let `c(n)` be the coefficient
`mathieuFloquetCoeff ν w n` of `e^{i(ν + 2n)z}` in its Fourier series. If `c(m) ≠ 0`, the tails that
start at the neighbours of `m` converge to `-q c(m + 1)/c(m)` and `-q c(m - 1)/c(m)`. -/
theorem IsMathieuSolution.tendsto_mathieuTail_mathieuFloquetCoeff (hw : IsMathieuSolution a q w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) {m : ℤ} (hm : mathieuFloquetCoeff ν w m ≠ 0) :
    Tendsto (mathieuTail a q (ν + 2 * (m + 1))) atTop
        (𝓝 (-(q * mathieuFloquetCoeff ν w (m + 1) / mathieuFloquetCoeff ν w m))) ∧
      Tendsto (mathieuTail a q (-(ν + 2 * (m - 1)))) atTop
        (𝓝 (-(q * mathieuFloquetCoeff ν w (m - 1) / mathieuFloquetCoeff ν w m))) := by
  have h : IsMathieuRecurrence a q ν (mathieuFloquetCoeff ν w) :=
    isMathieuRecurrence_def.2 fun n ↦ mathieuFloquetCoeff_recurrence hw hper n
  have hs : Summable fun n : ℤ ↦ ‖mathieuFloquetCoeff ν w n‖ := by
    simpa using summable_norm_mathieuFloquetCoeff_mul_exp hw.differentiable hper 0
  have hM (n : ℤ) := hs.le_tsum n fun _ _ ↦ norm_nonneg _
  exact ⟨h.tendsto_mathieuTail hM hm, h.tendsto_mathieuTail_neg hM hm⟩

end Recurrence

end TauCeti
