/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.NumberTheory.ExponentialSum.Interval
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.HalfAngle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign

/-!
# The discrete Kusmin–Landau inequality

Let `f : ℝ → ℝ`, `k : ℤ`, `0 < α`, `0 < β` and `α + β ≤ 1`. If the consecutive differences
`f (n + 1) - f n` are monotone on the integers `n` with `⌈a⌉ ≤ n < ⌊b⌋` and satisfy
`α ≤ f (n + 1) - f n - k ≤ 1 - β` there, then the exponential sum `TauCeti.intervalExpSum f a b`
over the integers of `[a, b]` has norm at most `(cot (π α / 2) + cot (π β / 2)) / 2` (Landau).

## Main results

* `TauCeti.norm_intervalExpSum_le_cot_of_monotoneOn_diff`: the bound for monotone differences.

## References

* E. Landau, *Über eine trigonometrische Ungleichung*, Math. Z. **37** (1933), 36.
-/

public section

open Complex Set
open scoped Real

namespace TauCeti

-- proof-specific: pairing identity for the Kusmin–Landau cotangent summation-by-parts step.
/-- For `x, y : ℝ` with `sin (π (y - x)) ≠ 0`,
`e(y) + e(x) = -I · cot (π (y - x)) · (e(y) - e(x))`. -/
private theorem expTwoPiI_add_eq_neg_I_mul_cot_mul_sub {x y : ℝ}
    (hsin : Real.sin (π * (y - x)) ≠ 0) :
    expTwoPiI y + expTwoPiI x =
      -I * (Real.cot (π * (y - x)) : ℂ) * (expTwoPiI y - expTwoPiI x) := by
  set δ := y - x
  have hy : y = x + δ := by simp [δ]
  have h1 : 1 - expTwoPiI δ ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := expTwoPiI_eq_one_iff.mp (sub_eq_zero.mp h).symm
    exact hsin (by rw [hm, mul_comm, Real.sin_int_mul_pi])
  have hcore : expTwoPiI δ + 1 = -I * (Real.cot (π * δ) : ℂ) * (expTwoPiI δ - 1) := by
    have hcot : (Real.cot (π * δ) : ℂ) = (expTwoPiI δ + 1) / (I * (1 - expTwoPiI δ)) := by
      simpa [expTwoPiI_def] using Complex.cot_pi_eq_exp_ratio (δ : ℂ)
    rw [hcot]
    field_simp [h1]
    ring
  rw [hy, expTwoPiI_add]
  linear_combination expTwoPiI x * hcore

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
  have h := two_mul_norm_sum_range_le (u := fun r ↦ expTwoPiI (g r))
    (c := fun r ↦ Real.cot (π * (g (r + 1) - g r))) (fun r ↦ norm_expTwoPiI _)
    (fun r hr ↦ Real.strictAntiOn_cot.antitoneOn (hΔ r (by omega)) (hΔ (r + 1) (by omega))
      (mul_le_mul_of_nonneg_left (by simpa only [add_assoc] using hmono r hr) Real.pi_pos.le))
    (fun r hr ↦ expTwoPiI_add_eq_neg_I_mul_cot_mul_sub (hsin r hr).ne')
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
theorem norm_intervalExpSum_le_cot_of_monotoneOn_diff {f : ℝ → ℝ} {a b α β : ℝ} {k : ℤ}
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

end TauCeti
