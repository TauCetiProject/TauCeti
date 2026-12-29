/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.NumberTheory.ExponentialSum.Interval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.HalfAngle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign

/-!
# The Kusmin–Landau inequality

Let `f : ℝ → ℝ`, `k : ℤ`, `0 < α`, `0 < β` and `α + β ≤ 1`. If the consecutive differences
`f (n + 1) - f n` are monotone on the integers `n` with `⌈a⌉ ≤ n < ⌊b⌋` and satisfy
`α ≤ f (n + 1) - f n - k ≤ 1 - β` there, then the exponential sum `TauCeti.intervalExpSum f a b`
over the integers of `[a, b]` has norm at most `(cot (π α / 2) + cot (π β / 2)) / 2` (Landau).

By the mean value theorem the same bound holds when `f` is continuous on `[a, b]` with a
monotone derivative `f'` on `(a, b)` satisfying `α ≤ f' x - k ≤ 1 - β`: each difference
`f (n + 1) - f n` is a value of `f'` between `n` and `n + 1`. This is the form in which the
inequality is used to bound exponential sums `∑ e(f(n))` with a smooth phase, for instance in the
second-derivative tests, which apply it on the pieces of an interval where `f'` stays away from the
integers. Two special cases are recorded: Landau's symmetric form `cot (π θ / 2)` for
`θ ≤ f' x - k ≤ 1 - θ`, and the asymmetric form `(U + V) / π` for
`k + 1 / U ≤ f' x ≤ k + 1 - 1 / V`, which follows from `cot y ≤ 1 / y`.

## Main results

* `TauCeti.norm_intervalExpSum_le_cot_of_monotoneOn_fwdDiff` and
  `TauCeti.norm_intervalExpSum_le_cot_of_antitoneOn_fwdDiff`: the bound for monotone differences.
* `TauCeti.norm_intervalExpSum_le_cot_of_hasDerivAt_of_monotoneOn` and
  `TauCeti.norm_intervalExpSum_le_cot_of_hasDerivAt_of_antitoneOn`: the bound for a monotone
  derivative.
* `TauCeti.norm_intervalExpSum_le_cot_of_hasDerivAt`: Landau's form
  `‖∑ e(f(n))‖ ≤ cot (π θ / 2)`; note `cot (π θ / 2) ≤ 2 / (π θ)` (`Real.cot_le_inv`).
* `TauCeti.norm_intervalExpSum_le_add_div_pi_of_hasDerivAt`: the asymmetric form
  `‖∑ e(f(n))‖ ≤ (U + V) / π`.

## References

* E. Landau, *Über eine trigonometrische Ungleichung*, Math. Z. **37** (1933), 36.
* J. Arias de Reyna, *Explicit van der Corput's d-th derivative estimate*, arXiv:2407.02094
  (2024), Lemma 1 and Remark 2.
* G. A. Hiary, D. Patel and A. Yang, *An improved explicit estimate for `ζ(1/2 + it)`*,
  J. Number Theory **256** (2024), 195–217, Lemma 2.3.
-/

public section

open Complex Set
open scoped Real

namespace TauCeti

-- proof-specific: summation by parts for the Kusmin–Landau inequality.
/-- If `‖u r‖ = 1` for all `r`, the weights `c` are nonincreasing on `r ≤ M`, and
`u (r + 1) + u r = -I · c r · (u (r + 1) - u r)` for `r < M + 1`, then
`2 ‖∑_{r < M + 2} u r‖ ≤ ‖1 - I c M‖ + ‖1 + I c 0‖ + (c 0 - c M)`. -/
private theorem two_mul_norm_sum_range_le {u : ℕ → ℂ} {c : ℕ → ℝ} {M : ℕ}
    (hu : ∀ r, ‖u r‖ = 1) (hc : ∀ r < M, c (r + 1) ≤ c r)
    (hpair : ∀ r < M + 1, u (r + 1) + u r = -I * (c r : ℂ) * (u (r + 1) - u r)) :
    2 * ‖∑ r ∈ Finset.range (M + 2), u r‖ ≤
      ‖1 - I * (c M : ℂ)‖ + ‖1 + I * (c 0 : ℂ)‖ + (c 0 - c M) := by
  have h2 : 2 * ∑ r ∈ Finset.range (M + 2), u r =
      u 0 + u (M + 1) + ∑ r ∈ Finset.range (M + 1), (u (r + 1) + u r) := by
    rw [Finset.sum_add_distrib]
    linear_combination Finset.sum_range_succ' u (M + 1) + Finset.sum_range_succ u (M + 1)
  have hsum : ∑ r ∈ Finset.range (M + 1), (u (r + 1) + u r) =
      -I * ∑ r ∈ Finset.range (M + 1), (c r : ℂ) * (u (r + 1) - u r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [hpair r (Finset.mem_range.mp hr), mul_assoc]
  -- Abel summation with `Finset.sum_range_by_parts`; the boundary terms telescope.
  have habel : ∑ r ∈ Finset.range (M + 1), (c r : ℂ) * (u (r + 1) - u r) =
      (c M : ℂ) * u (M + 1) - (c 0 : ℂ) * u 0 -
        ∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * u (r + 1) := by
    have h := Finset.sum_range_by_parts (fun r ↦ (c r : ℂ)) (fun r ↦ u (r + 1) - u r) (M + 1)
    simp only [smul_eq_mul, Nat.add_sub_cancel, Finset.sum_range_sub] at h
    rw [h]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sub]
    rw [← Complex.ofReal_sum, Finset.sum_range_sub, Complex.ofReal_sub]
    ring
  have hvar : ‖∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * u (r + 1)‖ ≤ c 0 - c M := by
    refine (norm_sum_le _ _).trans_eq ?_
    rw [← Finset.sum_range_sub' c M]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    -- `‖u (r + 1)‖ = 1` and `c (r + 1) ≤ c r`, so the term has norm `c r - c (r + 1)`.
    rw [norm_mul, hu, mul_one, Complex.norm_real,
      Real.norm_of_nonpos (sub_nonpos.2 (hc r (Finset.mem_range.mp hr))), neg_sub]
  have hid : 2 * ∑ r ∈ Finset.range (M + 2), u r = (1 - I * (c M : ℂ)) * u (M + 1) +
      (1 + I * (c 0 : ℂ)) * u 0 +
        I * ∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * u (r + 1) := by
    rw [h2, hsum, habel]
    ring
  rw [← Complex.norm_ofNat 2, ← norm_mul, hid]
  refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_) <;>
    simp only [norm_mul, hu, mul_one, Complex.norm_I, one_mul, le_refl, hvar]

-- proof-specific: range-indexed core of the discrete Kusmin–Landau inequality.
/-- Kusmin–Landau bound on `Finset.range (M + 2)` for a phase `g` with nondecreasing differences
in `[α, 1 - β]`, where `0 < α` and `0 < β`. -/
private theorem norm_sum_range_expTwoPiI_le_cot {g : ℕ → ℝ} {α β : ℝ} {M : ℕ}
    (hα : 0 < α) (hβ : 0 < β)
    (hmono : ∀ r < M, g (r + 1) - g r ≤ g (r + 2) - g (r + 1))
    (hbd : ∀ r < M + 1, α ≤ g (r + 1) - g r ∧ g (r + 1) - g r ≤ 1 - β) :
    ‖∑ r ∈ Finset.range (M + 2), expTwoPiI (g r)‖ ≤
      (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  have hΔ : ∀ r < M + 1, π * (g (r + 1) - g r) ∈ Ioo 0 π := fun r hr ↦ by
    have ⟨h1, h2⟩ := hbd r hr
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsin : ∀ r < M + 1, 0 < Real.sin (π * (g (r + 1) - g r)) := fun r hr ↦
    Real.sin_pos_of_mem_Ioo (hΔ r hr)
  have h := two_mul_norm_sum_range_le (M := M) (u := fun r ↦ expTwoPiI (g r))
    (c := fun r ↦ Real.cot (π * (g (r + 1) - g r))) (fun r ↦ norm_expTwoPiI _)
    (fun r hr ↦ Real.strictAntiOn_cot.antitoneOn (hΔ r (by omega)) (hΔ (r + 1) (by omega))
      (mul_le_mul_of_nonneg_left (by simpa only [add_assoc] using hmono r hr) Real.pi_pos.le))
    (fun r hr ↦ by
      simpa only [expTwoPiI_def, ofReal_cot, ofReal_mul, ofReal_sub] using
        Complex.exp_add_exp_eq_neg_I_mul_cot_mul_sub (z := g r) (w := g (r + 1))
          (by exact_mod_cast (hsin r hr).ne'))
  beta_reduce at h
  rw [Real.norm_one_sub_I_mul_cot (hsin M (by omega)).ne', abs_of_pos (hsin M (by omega)),
    Real.norm_one_add_I_mul_cot (hsin 0 (by omega)).ne', abs_of_pos (hsin 0 (by omega))] at h
  have h0 : (Real.sin (π * (g (0 + 1) - g 0)))⁻¹ + Real.cot (π * (g (0 + 1) - g 0)) ≤
      Real.cot (π * α / 2) := by
    rw [← one_div, Real.one_div_sin_add_cot]
    have ⟨h1, h2⟩ := hbd 0 (by omega)
    exact Real.strictAntiOn_cot.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
  have hM : (Real.sin (π * (g (M + 1) - g M)))⁻¹ - Real.cot (π * (g (M + 1) - g M)) ≤
      Real.cot (π * β / 2) := by
    rw [← one_div, Real.one_div_sin_sub_cot]
    have ⟨h1, h2⟩ := hbd M (by omega)
    exact Real.strictAntiOn_cot.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
  linarith

/-- **Discrete Kusmin–Landau inequality (monotone differences).** For `0 < α`, `0 < β` with
`α + β ≤ 1` and `k : ℤ`, if the consecutive differences `n ↦ f (n + 1) - f n` are monotone on
`Set.Ico ⌈a⌉ ⌊b⌋` and satisfy `α ≤ f (n + 1) - f n - k ≤ 1 - β` there, then
`‖intervalExpSum f a b‖ ≤ (cot (π α / 2) + cot (π β / 2)) / 2`. -/
theorem norm_intervalExpSum_le_cot_of_monotoneOn_fwdDiff {f : ℝ → ℝ} {a b α β : ℝ} {k : ℤ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β ≤ 1)
    (hmono : MonotoneOn (fun n : ℤ ↦ f (n + 1) - f n) (Ico ⌈a⌉ ⌊b⌋))
    (hbd : ∀ n : ℤ, n ∈ Ico ⌈a⌉ ⌊b⌋ →
      α ≤ f (n + 1) - f n - k ∧ f (n + 1) - f n - k ≤ 1 - β) :
    ‖intervalExpSum f a b‖ ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  have hone : 1 ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
    linarith [Real.two_le_cot_add_cot (u := π * α / 2) (v := π * β / 2)
      (by positivity) (by positivity) (by nlinarith [Real.pi_pos])]
  rcases lt_trichotomy ⌈a⌉ ⌊b⌋ with hlt | heq | hgt
  · set m := ⌈a⌉
    set M := (⌊b⌋ - m - 1).toNat
    have hM : (M : ℤ) + 1 = ⌊b⌋ - m := by omega
    have hlen : (⌊b⌋ + 1 - m).toNat = M + 2 := by omega
    let g : ℕ → ℝ := fun r ↦ f (m + r : ℤ) + ((-k : ℤ) : ℝ) * (m + r : ℤ)
    have hg_diff : ∀ r : ℕ, g (r + 1) - g r = f ((m + r : ℤ) + 1) - f (m + r : ℤ) - k := by
      intro r
      have hmr : (m + ((r + 1 : ℕ) : ℤ) : ℤ) = (m + (r : ℤ)) + 1 := by omega
      dsimp only [g]
      rw [hmr]
      push_cast
      ring
    rw [← intervalExpSum_add_intCast_mul f (-k) a b, intervalExpSum_eq_sum_range, hlen]
    refine norm_sum_range_expTwoPiI_le_cot (g := g) hα hβ (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [hg_diff, hg_diff]
      have h1 : (m + r : ℤ) ∈ Ico m ⌊b⌋ := ⟨by omega, by omega⟩
      have h2 : (m + (r + 1 : ℕ) : ℤ) ∈ Ico m ⌊b⌋ := ⟨by omega, by omega⟩
      have hle := hmono h1 h2 (by omega)
      simp only [Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one, ← add_assoc] at hle ⊢
      linarith
    · rw [hg_diff]
      have hr' : (m + r : ℤ) ∈ Ico m ⌊b⌋ := ⟨by omega, by omega⟩
      simpa only [Int.cast_add, Int.cast_one] using hbd (m + r) hr'
  · rw [intervalExpSum_def, heq, Finset.Icc_self, Finset.sum_singleton, norm_expTwoPiI]
    exact hone
  · rw [intervalExpSum_def, Finset.Icc_eq_empty_of_lt hgt, Finset.sum_empty, norm_zero]
    linarith

/-- **Discrete Kusmin–Landau inequality (antitone differences).** For `0 < α`, `0 < β` with
`α + β ≤ 1` and `k : ℤ`, if the consecutive differences `n ↦ f (n + 1) - f n` are antitone on
`Set.Ico ⌈a⌉ ⌊b⌋` and satisfy `α ≤ f (n + 1) - f n - k ≤ 1 - β` there, then
`‖intervalExpSum f a b‖ ≤ (cot (π α / 2) + cot (π β / 2)) / 2`. -/
theorem norm_intervalExpSum_le_cot_of_antitoneOn_fwdDiff {f : ℝ → ℝ} {a b α β : ℝ} {k : ℤ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β ≤ 1)
    (hanti : AntitoneOn (fun n : ℤ ↦ f (n + 1) - f n) (Ico ⌈a⌉ ⌊b⌋))
    (hbd : ∀ n : ℤ, n ∈ Ico ⌈a⌉ ⌊b⌋ →
      α ≤ f (n + 1) - f n - k ∧ f (n + 1) - f n - k ≤ 1 - β) :
    ‖intervalExpSum f a b‖ ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  -- The differences of `-f` are monotone, with `-f (n + 1) + f n - (-k - 1)` in `[β, 1 - α]`.
  rw [← norm_intervalExpSum_neg, add_comm]
  refine norm_intervalExpSum_le_cot_of_monotoneOn_fwdDiff (k := -k - 1) hβ hα (by linarith)
    (fun m hm n hn hmn ↦ ?_) (fun n hn ↦ ?_)
  · have h := hanti hm hn hmn
    simp only [Pi.neg_apply] at h ⊢
    linarith
  · have h := hbd n hn
    simp only [Pi.neg_apply, Int.cast_sub, Int.cast_neg, Int.cast_one]
    constructor <;> linarith

/-- The mean value theorem at an integer `n` with `[n, n + 1] ⊆ [a, b]`: the difference
`f (n + 1) - f n` is the value of the derivative at a point of `(n, n + 1)`. -/
private theorem exists_mem_Ioo_hasDerivAt_eq_sub {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) {n : ℤ}
    (hn : n ∈ Ico ⌈a⌉ ⌊b⌋) :
    ∃ ξ ∈ Ioo (n : ℝ) (n + 1), ξ ∈ Ioo a b ∧ f' ξ = f (n + 1) - f n := by
  have ha : a ≤ n := Int.ceil_le.mp hn.1
  have hb : (n : ℝ) + 1 ≤ b := by
    have h : ((n + 1 : ℤ) : ℝ) ≤ ⌊b⌋ := Int.cast_le.mpr hn.2
    push_cast at h
    exact h.trans (Int.floor_le b)
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one (n : ℝ))
    (hf.mono (Icc_subset_Icc ha hb)) fun x hx ↦ hf' x ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  exact ⟨ξ, hξ, ⟨ha.trans_lt hξ.1, hξ.2.trans_le hb⟩, by rw [h, add_sub_cancel_left, div_one]⟩

/-- **Kusmin–Landau inequality (monotone derivative).** Let `0 < α`, `0 < β` with `α + β ≤ 1`
and `k : ℤ`. If `f` is continuous on `[a, b]` with derivative `f'` on `(a, b)`, `f'` is monotone
there and `α ≤ f' x - k ≤ 1 - β` for `x ∈ (a, b)`, then
`‖intervalExpSum f a b‖ ≤ (cot (π α / 2) + cot (π β / 2)) / 2`. -/
theorem norm_intervalExpSum_le_cot_of_hasDerivAt_of_monotoneOn {f f' : ℝ → ℝ} {a b α β : ℝ}
    {k : ℤ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β ≤ 1) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hmono : MonotoneOn f' (Ioo a b))
    (hbd : ∀ x ∈ Ioo a b, α ≤ f' x - k ∧ f' x - k ≤ 1 - β) :
    ‖intervalExpSum f a b‖ ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  refine norm_intervalExpSum_le_cot_of_monotoneOn_fwdDiff (k := k) hα hβ hαβ
    (fun m hm n hn hmn ↦ ?_) (fun n hn ↦ ?_)
  · rcases hmn.eq_or_lt with rfl | hlt
    · exact le_rfl
    -- The two mean value points satisfy `ξ < m + 1 ≤ n < η`.
    obtain ⟨ξ, hξ, hξab, hξeq⟩ := exists_mem_Ioo_hasDerivAt_eq_sub hf hf' hm
    obtain ⟨η, hη, hηab, hηeq⟩ := exists_mem_Ioo_hasDerivAt_eq_sub hf hf' hn
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    simp only [← hξeq, ← hηeq]
    exact hmono hξab hηab (by linarith [hξ.2, hη.1])
  · obtain ⟨ξ, -, hξab, hξeq⟩ := exists_mem_Ioo_hasDerivAt_eq_sub hf hf' hn
    rw [← hξeq]
    exact hbd ξ hξab

/-- **Kusmin–Landau inequality (antitone derivative).** Let `0 < α`, `0 < β` with `α + β ≤ 1`
and `k : ℤ`. If `f` is continuous on `[a, b]` with derivative `f'` on `(a, b)`, `f'` is antitone
there and `α ≤ f' x - k ≤ 1 - β` for `x ∈ (a, b)`, then
`‖intervalExpSum f a b‖ ≤ (cot (π α / 2) + cot (π β / 2)) / 2`. -/
theorem norm_intervalExpSum_le_cot_of_hasDerivAt_of_antitoneOn {f f' : ℝ → ℝ} {a b α β : ℝ}
    {k : ℤ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β ≤ 1) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hanti : AntitoneOn f' (Ioo a b))
    (hbd : ∀ x ∈ Ioo a b, α ≤ f' x - k ∧ f' x - k ≤ 1 - β) :
    ‖intervalExpSum f a b‖ ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  -- `-f` has the monotone derivative `-f'`, with `-f' x - (-k - 1)` in `[β, 1 - α]`.
  rw [← norm_intervalExpSum_neg, add_comm]
  refine norm_intervalExpSum_le_cot_of_hasDerivAt_of_monotoneOn (f' := -f') (k := -k - 1) hβ hα
    (by linarith) hf.neg (fun x hx ↦ (hf' x hx).neg) (fun x hx y hy hxy ↦ neg_le_neg
      (hanti hx hy hxy)) (fun x hx ↦ ?_)
  have h := hbd x hx
  simp only [Pi.neg_apply, Int.cast_sub, Int.cast_neg, Int.cast_one]
  constructor <;> linarith

/-- The Kusmin–Landau bound for a derivative that is monotone or antitone. -/
private theorem norm_intervalExpSum_le_cot_of_hasDerivAt_of_monotoneOn_or_antitoneOn
    {f f' : ℝ → ℝ} {a b α β : ℝ} {k : ℤ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β ≤ 1)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo a b) ∨ AntitoneOn f' (Ioo a b))
    (hbd : ∀ x ∈ Ioo a b, α ≤ f' x - k ∧ f' x - k ≤ 1 - β) :
    ‖intervalExpSum f a b‖ ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 :=
  hmono.elim (norm_intervalExpSum_le_cot_of_hasDerivAt_of_monotoneOn hα hβ hαβ hf hf' · hbd)
    (norm_intervalExpSum_le_cot_of_hasDerivAt_of_antitoneOn hα hβ hαβ hf hf' · hbd)

/-- **Landau's form of the Kusmin–Landau inequality.** Let `0 < θ ≤ 1/2` and `k : ℤ`. If `f` is
continuous on `[a, b]` with derivative `f'` on `(a, b)`, `f'` is monotone or antitone there and
`θ ≤ f' x - k ≤ 1 - θ` for `x ∈ (a, b)`, then `‖intervalExpSum f a b‖ ≤ cot (π θ / 2)`. The
constant is attained by `f x = x / 2` with `θ = 1/2`. It is at most `2 / (π θ)` by
`Real.cot_le_inv`, which is the bound of the case `U = V = θ⁻¹` of
`TauCeti.norm_intervalExpSum_le_add_div_pi_of_hasDerivAt`. -/
theorem norm_intervalExpSum_le_cot_of_hasDerivAt {f f' : ℝ → ℝ} {a b θ : ℝ} {k : ℤ}
    (hθ : 0 < θ) (hθ₂ : θ ≤ 1 / 2) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo a b) ∨ AntitoneOn f' (Ioo a b))
    (hbd : ∀ x ∈ Ioo a b, θ ≤ f' x - k ∧ f' x - k ≤ 1 - θ) :
    ‖intervalExpSum f a b‖ ≤ Real.cot (π * θ / 2) := by
  simpa using norm_intervalExpSum_le_cot_of_hasDerivAt_of_monotoneOn_or_antitoneOn hθ hθ
    (by linarith) hf hf' hmono hbd

/-- **Asymmetric Kusmin–Landau inequality.** Let `0 < U`, `0 < V` with `U⁻¹ + V⁻¹ ≤ 1` and
`k : ℤ`. If `f` is continuous on `[a, b]` with derivative `f'` on `(a, b)`, `f'` is monotone or
antitone there and `k + U⁻¹ ≤ f' x ≤ k + 1 - V⁻¹` for `x ∈ (a, b)`, then
`‖intervalExpSum f a b‖ ≤ (U + V) / π`. -/
theorem norm_intervalExpSum_le_add_div_pi_of_hasDerivAt {f f' : ℝ → ℝ} {a b U V : ℝ} {k : ℤ}
    (hU : 0 < U) (hV : 0 < V) (hUV : U⁻¹ + V⁻¹ ≤ 1) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo a b) ∨ AntitoneOn f' (Ioo a b))
    (hbd : ∀ x ∈ Ioo a b, k + U⁻¹ ≤ f' x ∧ f' x ≤ k + 1 - V⁻¹) :
    ‖intervalExpSum f a b‖ ≤ (U + V) / π := by
  have hU' : 0 < U⁻¹ := inv_pos.2 hU
  have hV' : 0 < V⁻¹ := inv_pos.2 hV
  refine (norm_intervalExpSum_le_cot_of_hasDerivAt_of_monotoneOn_or_antitoneOn hU' hV' hUV hf
    hf' hmono fun x hx ↦ ⟨le_sub_iff_add_le'.2 (hbd x hx).1, by
      rw [sub_le_iff_le_add', ← add_sub_assoc]; exact (hbd x hx).2⟩).trans ?_
  -- `cot y ≤ 1 / y` turns `cot (π / (2 U))` into `2 U / π`, and likewise for `V`.
  have hcot : ∀ W : ℝ, 0 < W → W⁻¹ ≤ 1 → Real.cot (π * W⁻¹ / 2) ≤ 2 * W / π := fun W hW hW₁ ↦ by
    refine (Real.cot_le_inv (by positivity) ?_).trans_eq (by field_simp)
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right Real.pi_pos.le ((div_le_one₀ two_pos).2 (hW₁.trans one_le_two))
  have h₁ := hcot U hU ((le_add_of_nonneg_right hV'.le).trans hUV)
  have h₂ := hcot V hV ((le_add_of_nonneg_left hU'.le).trans hUV)
  calc (Real.cot (π * U⁻¹ / 2) + Real.cot (π * V⁻¹ / 2)) / 2 ≤ (2 * U / π + 2 * V / π) / 2 := by
        gcongr
    _ = (U + V) / π := by ring

end TauCeti
