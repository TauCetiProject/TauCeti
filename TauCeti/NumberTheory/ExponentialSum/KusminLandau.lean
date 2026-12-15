/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.NumberTheory.ExponentialSum.Interval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign

/-!
# The Kusmin–Landau exponential-sum inequality

This file proves the sharp Kusmin–Landau inequality for exponential sums `∑ e(f(n))` whose phase
has monotone first differences or monotone derivative bounded away from the integers.

Let `u r = e(g r) = exp(2πi g(r))` for `0 ≤ r ≤ M + 1` with consecutive differences
`Δ r = g (r + 1) - g r ∈ (0, 1)`. The algebraic identity

  `u (r + 1) + u r = -i · cot (π Δ r) · (u (r + 1) - u r)`

and summation by parts yield

  `2 ∑_{r = 0}^{M + 1} u r = (1 - i c_M) u_{M+1} + (1 + i c_0) u_0`
    `+ i ∑_{r = 0}^{M - 1} (c_{r+1} - c_r) u_{r+1}`,

where `c_r = cot (π Δ r)`. When `Δ` is nondecreasing, `c` is nonincreasing, so the variation sum
telescopes to `c_0 - c_M`, while `‖1 ± i c_r‖ = 1 / sin (π Δ r)`. Using the half-angle identities
`1 / sin u + cot u = cot (u / 2)` and `1 / sin u - cot u = cot ((π - u) / 2)` gives the sharp
asymmetric estimate

  `‖∑ e(f(n))‖ ≤ (cot (π α / 2) + cot (π β / 2)) / 2`

whenever `α ≤ Δ_n - k ≤ 1 - β` (`0 < α`, `0 < β`, `α + β ≤ 1`), for both monotone and antitone
differences (the antitone case reduces by negating the phase). The mean-value theorem transfers
this to differentiable phases with monotone or antitone derivative, yielding Landau's sharp bound
`cot (π θ / 2) ≤ 2 / (π θ)` (Arias de Reyna (2024), Lemma 1 and Remark 2) and the asymmetric bound
`(U + V) / π` of Hiary, Patel and Yang (2024), Lemma 2.3.

## Main results

* `TauCeti.norm_intervalExpSum_le_cot_of_monotoneOn_diff` and
  `TauCeti.norm_intervalExpSum_le_cot_of_antitoneOn_diff`: sharp discrete asymmetric Kusmin–Landau
  bounds for `TauCeti.intervalExpSum`.
* `TauCeti.norm_intervalExpSum_le_cot_of_hasDerivAt`: asymmetric cotangent form for differentiable
  phases with monotone or antitone derivative.
* `TauCeti.norm_intervalExpSum_le_cot` and `TauCeti.norm_sum_Ioc_expTwoPiI_le_cot`: Landau's sharp
  symmetric Kusmin–Landau bound `cot (π * θ / 2)` on `[a, b]` and `(X, X + Y]`.
* `TauCeti.norm_sum_Ioc_expTwoPiI_le_two_div_pi_mul`: the `2 / (π * θ)` corollary on `(X, X + Y]`.
* `TauCeti.norm_intervalExpSum_le_add_div_pi` and `TauCeti.norm_sum_Ico_expTwoPiI_le_add_div_pi`:
  the asymmetric `(U + V) / π` Kusmin–Landau bound on `[a, b]` and `[a, b)`.

## References

* E. Landau, *Über eine trigonometrische Ungleichung*, Math. Z. **37** (1933), 36.
* J. Arias de Reyna, *Explicit van der Corput's d-th derivative estimate*, arXiv:2407.02094
  (2024), Lemma 1 and Remark 2.
* G. A. Hiary, D. Patel and A. Yang, *An improved explicit estimate for `ζ(1/2 + it)`*,
  J. Number Theory **256** (2024), 195–217, Lemma 2.3.
-/

public section

noncomputable section

open Complex Set
open scoped Real

namespace TauCeti

/-! ### Complex cotangent identity and Abel summation -/

-- proof-specific: pairing identity for the Kusmin–Landau cotangent summation-by-parts step.
/-- For `δ = y - x` with `sin (π δ) ≠ 0`, `e(y) + e(x) = -I · cot (π δ) · (e(y) - e(x))`. -/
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

-- proof-specific: Kusmin–Landau Abel-summation expansion for `2 ∑_{r < M + 2} e(g r)`.
/-- Complex Abel-summation identity for `2 ∑_{r < M + 2} e(g r)` in terms of `c r = cot (π Δ r)`
where `sin (π Δ r) ≠ 0` for `Δ r = g (r + 1) - g r`. -/
private theorem two_mul_sum_range_expTwoPiI_eq {g : ℕ → ℝ} {M : ℕ}
    (hsin : ∀ r < M + 1, Real.sin (π * (g (r + 1) - g r)) ≠ 0) :
    let u : ℕ → ℂ := fun r ↦ expTwoPiI (g r)
    let c : ℕ → ℝ := fun r ↦ Real.cot (π * (g (r + 1) - g r))
    2 * ∑ r ∈ Finset.range (M + 2), u r =
      (1 - I * (c M : ℂ)) * u (M + 1) + (1 + I * (c 0 : ℂ)) * u 0 +
        I * ∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * u (r + 1) := by
  intro u c
  have h2 : 2 * ∑ r ∈ Finset.range (M + 2), u r =
      u 0 + u (M + 1) + ∑ r ∈ Finset.range (M + 1), (u (r + 1) + u r) := by
    have h1 := Finset.sum_range_succ' u (M + 1)
    have h2' := Finset.sum_range_succ u (M + 1)
    rw [Finset.sum_add_distrib]
    linear_combination h1 + h2'
  have hpair : ∑ r ∈ Finset.range (M + 1), (u (r + 1) + u r) =
      -I * ∑ r ∈ Finset.range (M + 1), (c r : ℂ) * (u (r + 1) - u r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simpa only [u, c, mul_assoc] using
      expTwoPiI_add_eq_neg_I_mul_cot_mul_sub (x := g r) (y := g (r + 1))
        (hsin r (Finset.mem_range.mp hr))
  have habel : ∑ r ∈ Finset.range (M + 1), (c r : ℂ) * (u (r + 1) - u r) =
      (c M : ℂ) * u (M + 1) - (c 0 : ℂ) * u 0 -
        ∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * u (r + 1) := by
    have h := Finset.sum_range_by_parts (fun r ↦ (c r : ℂ)) (fun r ↦ u (r + 1) - u r) (M + 1)
    simp only [smul_eq_mul, Nat.add_sub_cancel, Finset.sum_range_sub] at h
    rw [h]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sub]
    rw [← Complex.ofReal_sum, Finset.sum_range_sub, Complex.ofReal_sub]
    ring
  rw [h2, hpair, habel]
  ring

-- proof-specific: telescoping variation step for the Kusmin–Landau cotangent weights.
/-- Telescoping variation bound for nonincreasing cotangent weights `c r = cot (π (g (r+1) - g r))`
multiplied by unit-modulus phases `e(g (r + 1))`. -/
private theorem norm_sum_range_cot_diff_mul_le {g : ℕ → ℝ} {M : ℕ}
    (hΔ : ∀ r < M + 1, π * (g (r + 1) - g r) ∈ Ioo 0 π)
    (hmono : ∀ r < M, g (r + 1) - g r ≤ g (r + 2) - g (r + 1)) :
    let c : ℕ → ℝ := fun r ↦ Real.cot (π * (g (r + 1) - g r))
    ‖∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * expTwoPiI (g (r + 1))‖ ≤ c 0 - c M := by
  intro c
  have hstep : ∀ r ∈ Finset.range M,
      ‖((c (r + 1) - c r : ℝ) : ℂ) * expTwoPiI (g (r + 1))‖ = c r - c (r + 1) := fun r hr ↦ by
    have hrM : r < M := Finset.mem_range.mp hr
    have hcle : c (r + 1) ≤ c r :=
      Real.strictAntiOn_cot.antitoneOn (hΔ r (by omega)) (hΔ (r + 1) (by omega))
        (mul_le_mul_of_nonneg_left (hmono r hrM) Real.pi_pos.le)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_expTwoPiI, mul_one,
      abs_of_nonpos (sub_nonpos.2 hcle), neg_sub]
  calc ‖∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * expTwoPiI (g (r + 1))‖
      ≤ ∑ r ∈ Finset.range M, ‖((c (r + 1) - c r : ℝ) : ℂ) * expTwoPiI (g (r + 1))‖ :=
        norm_sum_le _ _
    _ = ∑ r ∈ Finset.range M, (c r - c (r + 1)) := Finset.sum_congr rfl hstep
    _ = c 0 - c M := Finset.sum_range_sub' c M

-- proof-specific: range-indexed core of the discrete Kusmin–Landau cotangent estimate.
/-- Core Kusmin–Landau bound on `Finset.range (M + 2)` for a phase with nondecreasing differences
in `[α, 1 - β]`. -/
private theorem norm_sum_range_expTwoPiI_le_cot {g : ℕ → ℝ} {α β : ℝ} {M : ℕ}
    (hα : 0 < α) (hβ : 0 < β)
    (hmono : ∀ r < M, g (r + 1) - g r ≤ g (r + 2) - g (r + 1))
    (hbd : ∀ r < M + 1, α ≤ g (r + 1) - g r ∧ g (r + 1) - g r ≤ 1 - β) :
    ‖∑ r ∈ Finset.range (M + 2), expTwoPiI (g r)‖ ≤
      (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  let u : ℕ → ℂ := fun r ↦ expTwoPiI (g r)
  let Δ : ℕ → ℝ := fun r ↦ g (r + 1) - g r
  let c : ℕ → ℝ := fun r ↦ Real.cot (π * Δ r)
  have hΔ_mem : ∀ r < M + 1, π * Δ r ∈ Ioo 0 π := fun r hr ↦ by
    have ⟨h1, h2⟩ := hbd r hr
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hid := two_mul_sum_range_expTwoPiI_eq
    (fun r hr ↦ (Real.sin_pos_of_mem_Ioo (hΔ_mem r hr)).ne')
  have hvar := norm_sum_range_cot_diff_mul_le hΔ_mem hmono
  have hnorm2 : 2 * ‖∑ r ∈ Finset.range (M + 2), u r‖ ≤
      (1 / Real.sin (π * Δ 0) + c 0) + (1 / Real.sin (π * Δ M) - c M) := by
    have hsinM := Real.sin_pos_of_mem_Ioo (hΔ_mem M (Nat.lt_succ_self M))
    have hsin0 := Real.sin_pos_of_mem_Ioo (hΔ_mem 0 (Nat.succ_pos M))
    have h2 : 2 * ‖∑ r ∈ Finset.range (M + 2), u r‖ = ‖2 * ∑ r ∈ Finset.range (M + 2), u r‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    rw [h2, hid]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    simp only [norm_mul, Complex.norm_I, one_mul, norm_expTwoPiI, mul_one, c, one_div]
    rw [Real.norm_one_sub_I_mul_cot hsinM.ne', Real.norm_one_add_I_mul_cot hsin0.ne',
      abs_of_pos hsinM, abs_of_pos hsin0]
    linarith [hvar]
  have h0_le : 1 / Real.sin (π * Δ 0) + c 0 ≤ Real.cot (π * α / 2) := by
    rw [Real.one_div_sin_add_cot]
    have ⟨h1, h2⟩ := hbd 0 (Nat.succ_pos M)
    exact Real.strictAntiOn_cot.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
  have hM_le : 1 / Real.sin (π * Δ M) - c M ≤ Real.cot (π * β / 2) := by
    rw [Real.one_div_sin_sub_cot]
    have ⟨h1, h2⟩ := hbd M (Nat.lt_succ_self M)
    exact Real.strictAntiOn_cot.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
  linarith

/-! ### Discrete Kusmin–Landau bounds for `intervalExpSum` -/

-- proof-specific: shifted `Finset.range (M + 2)` reindexing feeding the Kusmin–Landau core.
/-- Reindex a non-singleton `intervalExpSum f a b` (`⌈a⌉ < ⌊b⌋`) onto `Finset.range (M + 2)` after
subtracting a linear integer multiple `k * x` from the phase. -/
private theorem intervalExpSum_eq_sum_range_shift (f : ℝ → ℝ) (a b : ℝ) (k : ℤ)
    (hlt : ⌈a⌉ < ⌊b⌋) :
    intervalExpSum f a b =
      ∑ r ∈ Finset.range ((⌊b⌋ - ⌈a⌉ - 1).toNat + 2),
        expTwoPiI (f (⌈a⌉ + r : ℤ) - (k : ℝ) * (⌈a⌉ + r : ℤ)) := by
  have hlen : (⌊b⌋ + 1 - ⌈a⌉).toNat = (⌊b⌋ - ⌈a⌉ - 1).toNat + 2 := by omega
  rw [← intervalExpSum_add_intCast_mul f (-k) a b, intervalExpSum_def, Int.Icc_eq_finset_map,
    hlen, Finset.sum_map]
  simp [sub_eq_add_neg]

/-- **Discrete Kusmin–Landau inequality (monotone differences).** Let `f : ℝ → ℝ`, `a b : ℝ`,
`α β : ℝ`, and `k : ℤ` with `0 < α`, `0 < β`, `α + β ≤ 1`. If the consecutive differences
`n ↦ f (n + 1) - f n` are monotone on `Set.Ico ⌈a⌉ ⌊b⌋` and lie in `[k + α, k + 1 - β]` there,
then `‖intervalExpSum f a b‖ ≤ (cot (π α / 2) + cot (π β / 2)) / 2`. -/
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
    let g : ℕ → ℝ := fun r ↦ f (m + r : ℤ) - (k : ℝ) * (m + r : ℤ)
    have hg_diff : ∀ r : ℕ, g (r + 1) - g r = f ((m + r : ℤ) + 1) - f (m + r : ℤ) - k := by
      intro r
      have hmr : (m + ((r + 1 : ℕ) : ℤ) : ℤ) = (m + (r : ℤ)) + 1 := by omega
      dsimp only [g]
      rw [hmr]
      push_cast
      ring
    rw [intervalExpSum_eq_sum_range_shift f a b k hlt]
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

/-- **Discrete Kusmin–Landau inequality (antitone differences).** Companion of
`norm_intervalExpSum_le_cot_of_monotoneOn_diff` when `n ↦ f (n + 1) - f n` is antitone on
`Set.Ico ⌈a⌉ ⌊b⌋`, obtained by negating the phase. -/
theorem norm_intervalExpSum_le_cot_of_antitoneOn_diff {f : ℝ → ℝ} {a b α β : ℝ} {k : ℤ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β ≤ 1)
    (hanti : AntitoneOn (fun n : ℤ ↦ f (n + 1) - f n) (Ico ⌈a⌉ ⌊b⌋))
    (hbd : ∀ n : ℤ, n ∈ Ico ⌈a⌉ ⌊b⌋ →
      α ≤ f (n + 1) - f n - k ∧ f (n + 1) - f n - k ≤ 1 - β) :
    ‖intervalExpSum f a b‖ ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  rw [← norm_intervalExpSum_neg, add_comm (Real.cot (π * α / 2))]
  refine norm_intervalExpSum_le_cot_of_monotoneOn_diff (f := -f) (k := -k - 1) hβ hα (by linarith)
    (fun m hm n hn hmn ↦ ?_) (fun n hn ↦ ?_)
  · simp only [Pi.neg_apply]
    linarith [hanti hm hn hmn]
  · simp only [Pi.neg_apply, Int.cast_sub, Int.cast_neg, Int.cast_one]
    have ⟨h1, h2⟩ := hbd n hn
    constructor <;> linarith

/-! ### First-derivative Kusmin–Landau inequalities -/

-- proof-specific: unit-step mean-value transfer on `Ico ⌈a⌉ ⌊b⌋` for Kusmin–Landau.
/-- Mean-value transfer: for a continuous phase on `[a, b]` with derivative `f'` on `(a, b)`,
each consecutive integer difference `f (n + 1) - f n` on `Ico ⌈a⌉ ⌊b⌋` equals `f' ξ` for some
`ξ ∈ (n, n + 1) ∩ (a, b)`. -/
private theorem mvt_diff_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    {n : ℤ} (hn : n ∈ Ico ⌈a⌉ ⌊b⌋) :
    ∃ ξ ∈ Ioo (n : ℝ) ((n : ℝ) + 1), ξ ∈ Ioo a b ∧ f ((n : ℝ) + 1) - f n = f' ξ := by
  have han : a ≤ n := Int.ceil_le.1 hn.1
  have hnb : (n : ℝ) + 1 ≤ b := by
    have : n + 1 ≤ ⌊b⌋ := Int.add_one_le_iff.2 hn.2
    exact_mod_cast (Int.cast_le.2 this).trans (Int.floor_le b)
  have hsub_cc : Icc (n : ℝ) ((n : ℝ) + 1) ⊆ Icc a b :=
    fun x hx ↦ ⟨han.trans hx.1, hx.2.trans hnb⟩
  have hsub_oo : Ioo (n : ℝ) ((n : ℝ) + 1) ⊆ Ioo a b :=
    fun x hx ↦ ⟨han.trans_lt hx.1, hx.2.trans_le hnb⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : (n : ℝ) < (n : ℝ) + 1)
    (hcont.mono hsub_cc) (fun x hx ↦ hderiv x (hsub_oo hx))
  refine ⟨ξ, hξ, hsub_oo hξ, ?_⟩
  simpa only [add_sub_cancel_left, div_one] using hslope.symm

-- proof-specific: transfers derivative monotonicity to integer differences on `Ico ⌈a⌉ ⌊b⌋`.
/-- If `f` is continuous on `[a, b]` with monotone derivative `f'` on `(a, b)`, then its
consecutive integer differences `n ↦ f (n + 1) - f n` are monotone on `Ico ⌈a⌉ ⌊b⌋`. -/
private theorem monotoneOn_diff_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo a b)) :
    MonotoneOn (fun n : ℤ ↦ f (n + 1) - f n) (Ico ⌈a⌉ ⌊b⌋) := by
  intro m hm n hn hmn
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  obtain ⟨ξ₁, hξ₁, hξ₁ab, heq₁⟩ := mvt_diff_of_hasDerivAt hcont hderiv hm
  obtain ⟨ξ₂, hξ₂, hξ₂ab, heq₂⟩ := mvt_diff_of_hasDerivAt hcont hderiv hn
  have hξle : ξ₁ ≤ ξ₂ := by
    have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.2 hlt
    linarith [hξ₁.2, hξ₂.1]
  simpa only [Int.cast_add, Int.cast_one, heq₁, heq₂] using hmono hξ₁ab hξ₂ab hξle

/-- **Asymmetric first-derivative Kusmin–Landau inequality on `[a, b]`.** If `f` is continuous on
`[a, b]` and has derivative `f'` on `(a, b)` that is monotone or antitone and satisfies
`k + α ≤ f' x ≤ k + 1 - β` (`0 < α`, `0 < β`, `α + β ≤ 1`), then
`‖intervalExpSum f a b‖ ≤ (cot (π α / 2) + cot (π β / 2)) / 2`. -/
theorem norm_intervalExpSum_le_cot_of_hasDerivAt {f f' : ℝ → ℝ} {a b α β : ℝ} {k : ℤ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β ≤ 1)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo a b) ∨ AntitoneOn f' (Ioo a b))
    (hbd : ∀ x ∈ Ioo a b, α ≤ f' x - k ∧ f' x - k ≤ 1 - β) :
    ‖intervalExpSum f a b‖ ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  have hdiff_bd : ∀ n : ℤ, n ∈ Ico ⌈a⌉ ⌊b⌋ →
      α ≤ f ((n : ℝ) + 1) - f n - k ∧ f ((n : ℝ) + 1) - f n - k ≤ 1 - β := fun n hn ↦ by
    obtain ⟨ξ, _, hξab, heq⟩ := mvt_diff_of_hasDerivAt hcont hderiv hn
    simpa only [heq] using hbd ξ hξab
  rcases hmono with hm | ha
  · exact norm_intervalExpSum_le_cot_of_monotoneOn_diff hα hβ hαβ
      (monotoneOn_diff_of_hasDerivAt hcont hderiv hm) hdiff_bd
  · refine norm_intervalExpSum_le_cot_of_antitoneOn_diff hα hβ hαβ ?_ hdiff_bd
    have hneg := monotoneOn_diff_of_hasDerivAt hcont.neg
      (fun x hx ↦ (hderiv x hx).neg) ha.neg
    intro m hm n hn hmn
    have hle := hneg hm hn hmn
    simp only [Pi.neg_apply] at hle
    linarith

/-- **Landau's sharp Kusmin–Landau inequality on `[a, b]`.** If `f` is continuous on `[a, b]` with
monotone or antitone derivative `f'` on `(a, b)` satisfying `θ ≤ f' x - k ≤ 1 - θ`
(`0 < θ ≤ 1 / 2`), then `‖intervalExpSum f a b‖ ≤ Real.cot (π * θ / 2)`. -/
theorem norm_intervalExpSum_le_cot {f f' : ℝ → ℝ} {a b θ : ℝ} {k : ℤ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1 / 2)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo a b) ∨ AntitoneOn f' (Ioo a b))
    (hbd : ∀ x ∈ Ioo a b, θ ≤ f' x - k ∧ f' x - k ≤ 1 - θ) :
    ‖intervalExpSum f a b‖ ≤ Real.cot (π * θ / 2) := by
  have h := norm_intervalExpSum_le_cot_of_hasDerivAt hθ₀ hθ₀ (by linarith) hcont hderiv hmono hbd
  linarith

/-- **Landau's sharp Kusmin–Landau inequality on `(X, X + Y]`.** For `0 < θ ≤ 1`, if `f` is
continuous on `(X, X + Y]` with monotone or antitone derivative `f'` on `(X, X + Y)` satisfying
`θ ≤ f' x - k ≤ 1 - θ`, then `‖∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, expTwoPiI (f n)‖ ≤ cot (π * θ / 2)`.

Note that `θ ≤ 1 / 2` is derived automatically whenever `0 < Y` (when `Y ≤ 0` the sum is empty and
`0 ≤ cot (π * θ / 2)` uses `θ ≤ 1`). See Arias de Reyna (2024), Lemma 1. -/
theorem norm_sum_Ioc_expTwoPiI_le_cot {f f' : ℝ → ℝ} {X Y θ : ℝ} {k : ℤ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hcont : ContinuousOn f (Ioc X (X + Y)))
    (hderiv : ∀ x ∈ Ioo X (X + Y), HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo X (X + Y)) ∨ AntitoneOn f' (Ioo X (X + Y)))
    (hbd : ∀ x ∈ Ioo X (X + Y), θ ≤ f' x - k ∧ f' x - k ≤ 1 - θ) :
    ‖∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, expTwoPiI (f n)‖ ≤ Real.cot (π * θ / 2) := by
  rcases le_or_gt Y 0 with hY | hY
  · have hfl : ⌊X + Y⌋ ≤ ⌊X⌋ := Int.floor_mono (by linarith)
    rw [Finset.Ioc_eq_empty (not_lt.2 hfl), Finset.sum_empty, norm_zero]
    rcases eq_or_lt_of_le hθ₁ with rfl | hlt
    · rw [mul_one, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
    · exact ((Real.cot_pos_iff_of_mem_Ioo ⟨by positivity, by nlinarith [Real.pi_pos]⟩).2
        (by nlinarith [Real.pi_pos])).le
  · have hθhalf : θ ≤ 1 / 2 := by
      have ⟨h1, h2⟩ := hbd (X + Y / 2) ⟨by linarith, by linarith⟩
      linarith
    have hXlt : X < (⌊X⌋ : ℝ) + 1 := Int.lt_floor_add_one X
    have hsub_cc : Icc ((⌊X⌋ : ℝ) + 1) (X + Y) ⊆ Ioc X (X + Y) :=
      fun x hx ↦ ⟨hXlt.trans_le hx.1, hx.2⟩
    have hsub_oo : Ioo ((⌊X⌋ : ℝ) + 1) (X + Y) ⊆ Ioo X (X + Y) :=
      fun x hx ↦ ⟨hXlt.trans hx.1, hx.2⟩
    rw [← intervalExpSum_intCast_add_one]
    exact norm_intervalExpSum_le_cot hθ₀ hθhalf (hcont.mono hsub_cc)
      (fun x hx ↦ hderiv x (hsub_oo hx))
      (hmono.imp (fun h ↦ h.mono hsub_oo) (fun h ↦ h.mono hsub_oo))
      (fun x hx ↦ hbd x (hsub_oo hx))

/-- **Kusmin–Landau `2 / (π θ)` bound on `(X, X + Y]`.** Combining
`norm_sum_Ioc_expTwoPiI_le_cot` with `Real.cot_le_inv` removes the upper bound on `θ`:
for every `θ > 0`, `‖∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, expTwoPiI (f n)‖ ≤ 2 / (π * θ)`.
See Arias de Reyna (2024), Remark 2. -/
theorem norm_sum_Ioc_expTwoPiI_le_two_div_pi_mul {f f' : ℝ → ℝ} {X Y θ : ℝ} {k : ℤ}
    (hθ₀ : 0 < θ)
    (hcont : ContinuousOn f (Ioc X (X + Y)))
    (hderiv : ∀ x ∈ Ioo X (X + Y), HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo X (X + Y)) ∨ AntitoneOn f' (Ioo X (X + Y)))
    (hbd : ∀ x ∈ Ioo X (X + Y), θ ≤ f' x - k ∧ f' x - k ≤ 1 - θ) :
    ‖∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, expTwoPiI (f n)‖ ≤ 2 / (π * θ) := by
  rcases le_or_gt Y 0 with hY | hY
  · have hfl : ⌊X + Y⌋ ≤ ⌊X⌋ := Int.floor_mono (by linarith)
    rw [Finset.Ioc_eq_empty (not_lt.2 hfl), Finset.sum_empty, norm_zero]
    positivity
  · have hθhalf : θ ≤ 1 / 2 := by
      have ⟨h1, h2⟩ := hbd (X + Y / 2) ⟨by linarith, by linarith⟩
      linarith
    calc ‖∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, expTwoPiI (f n)‖
        ≤ Real.cot (π * θ / 2) :=
          norm_sum_Ioc_expTwoPiI_le_cot hθ₀ (by linarith) hcont hderiv hmono hbd
      _ ≤ (π * θ / 2)⁻¹ := Real.cot_le_inv (by positivity) (by nlinarith [Real.pi_pos])
      _ = 2 / (π * θ) := inv_div _ _

/-! ### Hiary–Patel–Yang asymmetric `(U + V) / π` Kusmin–Landau inequalities -/

/-- **Asymmetric Kusmin–Landau `(U + V) / π` bound on `[a, b]`.** For `0 < U`, `0 < V`,
`1 / U + 1 / V ≤ 1`, if `f` is continuous on `[a, b]` with monotone or antitone derivative `f'` on
`(a, b)` satisfying `ℓ + 1 / U ≤ f' x ≤ ℓ + 1 - 1 / V`, then
`‖intervalExpSum f a b‖ ≤ (U + V) / π`. -/
theorem norm_intervalExpSum_le_add_div_pi {f f' : ℝ → ℝ} {a b U V : ℝ} {ℓ : ℤ}
    (hU : 0 < U) (hV : 0 < V) (hUV : 1 / U + 1 / V ≤ 1)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo a b) ∨ AntitoneOn f' (Ioo a b))
    (hbd : ∀ x ∈ Ioo a b, (ℓ : ℝ) + 1 / U ≤ f' x ∧ f' x ≤ (ℓ : ℝ) + 1 - 1 / V) :
    ‖intervalExpSum f a b‖ ≤ (U + V) / π := by
  have hα : 0 < 1 / U := by positivity
  have hβ : 0 < 1 / V := by positivity
  have hcot := norm_intervalExpSum_le_cot_of_hasDerivAt hα hβ hUV hcont hderiv hmono
    (k := ℓ) fun x hx ↦ by
      have ⟨h1, h2⟩ := hbd x hx
      constructor <;> linarith
  have hUcot : Real.cot (π * (1 / U) / 2) ≤ 2 * U / π :=
    (Real.cot_le_inv (by positivity) (by nlinarith [Real.pi_pos])).trans_eq (by field_simp)
  have hVcot : Real.cot (π * (1 / V) / 2) ≤ 2 * V / π :=
    (Real.cot_le_inv (by positivity) (by nlinarith [Real.pi_pos])).trans_eq (by field_simp)
  calc ‖intervalExpSum f a b‖ ≤ (Real.cot (π * (1 / U) / 2) + Real.cot (π * (1 / V) / 2)) / 2 :=
        hcot
    _ ≤ (2 * U / π + 2 * V / π) / 2 := by linarith
    _ = (U + V) / π := by ring

/-- **Hiary–Patel–Yang asymmetric Kusmin–Landau inequality on `[a, b)`.** For integers `a, b : ℤ`
and `0 < U`, `0 < V`, if `f` is continuous on `[a, b)` with monotone or antitone derivative `f'` on
`(a, b)` satisfying `ℓ + 1 / U ≤ f' x ≤ ℓ + 1 - 1 / V`, then
`‖∑ n ∈ Finset.Ico a b, expTwoPiI (f n)‖ ≤ (U + V) / π`.

When `a < b`, the condition `1 / U + 1 / V ≤ 1` (hence `1 < U` and `1 < V`) is derived
automatically from evaluating the derivative bound inside `(a, b)`; when `b ≤ a` the sum is empty.
See Hiary–Patel–Yang (2024), Lemma 2.3. -/
theorem norm_sum_Ico_expTwoPiI_le_add_div_pi {f f' : ℝ → ℝ} {a b : ℤ} {U V : ℝ} {ℓ : ℤ}
    (hU : 0 < U) (hV : 0 < V)
    (hcont : ContinuousOn f (Ico (a : ℝ) b))
    (hderiv : ∀ x ∈ Ioo (a : ℝ) b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo (a : ℝ) b) ∨ AntitoneOn f' (Ioo (a : ℝ) b))
    (hbd : ∀ x ∈ Ioo (a : ℝ) b, (ℓ : ℝ) + 1 / U ≤ f' x ∧ f' x ≤ (ℓ : ℝ) + 1 - 1 / V) :
    ‖∑ n ∈ Finset.Ico a b, expTwoPiI (f n)‖ ≤ (U + V) / π := by
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty (not_lt.2 hba), Finset.sum_empty, norm_zero]
    positivity
  · have habR : (a : ℝ) < b := by exact_mod_cast hab
    have hUV : 1 / U + 1 / V ≤ 1 := by
      have ⟨h1, h2⟩ := hbd (((a : ℝ) + b) / 2) ⟨by linarith, by linarith⟩
      linarith
    have hsum : ∑ n ∈ Finset.Ico a b, expTwoPiI (f n) = intervalExpSum f a (b - 1 : ℤ) := by
      rw [intervalExpSum_intCast, ← Finset.Ico_add_one_right_eq_Icc, sub_add_cancel]
    have hsub_cc : Icc (a : ℝ) ((b - 1 : ℤ) : ℝ) ⊆ Ico (a : ℝ) b :=
      fun x hx ↦ ⟨hx.1, hx.2.trans_lt (by push_cast; linarith)⟩
    have hsub_oo : Ioo (a : ℝ) ((b - 1 : ℤ) : ℝ) ⊆ Ioo (a : ℝ) b :=
      fun x hx ↦ ⟨hx.1, hx.2.trans_le (by push_cast; linarith)⟩
    rw [hsum]
    exact norm_intervalExpSum_le_add_div_pi hU hV hUV (hcont.mono hsub_cc)
      (fun x hx ↦ hderiv x (hsub_oo hx))
      (hmono.imp (fun h ↦ h.mono hsub_oo) (fun h ↦ h.mono hsub_oo))
      (fun x hx ↦ hbd x (hsub_oo hx))

end TauCeti
