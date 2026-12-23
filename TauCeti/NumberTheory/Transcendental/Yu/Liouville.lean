/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Evaluation
public import TauCeti.NumberTheory.Transcendental.Yu.AnalyticBound
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Yu's arithmetic lower bound and the extrapolation step

In the main inductive argument of Yu's `p`-adic method for linear forms in logarithms, each step
of Yu's Lemma 2.3 compares two bounds for the values of the auxiliary function

`φ(y; τ₀, τ) = ∑_λ p(λ) Δ(u y + λ₋₁; L₋₁ + 1, λ₀ + 1, τ₀)`
`  ∏ j, Δ(b_n λ_j - b_j λ_n; τ_j) exp (y ∑ j, λ_j log (β_j ^ N ζ ^ r_j))`

at a natural number `y = s`. The analytic upper bound,
`TauCeti.Yu.norm_sum_mul_aeval_hasseDeriv_mul_exp_le_max_norm_factorial_pow`, holds at every
`p`-adic integer once `φ` vanishes on Yu's grid. This file proves the other half, a lower bound for
a nonzero value at a natural number `s` (Yu 1990, Lemma 1.3, as used in the proof of Lemma 2.3),
and combines the two.

* **The value is algebraic.** Let `β_j` and the root of unity `ζ` lie in a number field `F`
  embedded in the `p`-adic field `K` by `σ`. When each `σ(β_j) ^ N σ(ζ) ^ r_j` lies in the
  exponential disc,
  `exp (s ∑ j, λ_j log (σ(β_j) ^ N σ(ζ) ^ r_j)) = ∏ j, σ(β_j ^ N ζ ^ r_j) ^ (λ_j s)`
  (`Finset.exp_sum_intCast_mul_log`). So for integer coefficients `p(λ)` and rational evaluation
  points `u s + λ₋₁ = x_λ`, the value `φ(s; τ₀, τ)` is the image under `σ` of
  `y = ∑_λ p(λ) Λ_λ ∏ j, (β_j ^ N ζ ^ r_j) ^ (λ_j s)` with rational `Λ_λ`.
* **Denominators.** If `d x_λ` is an integer, then `D Λ_λ` is an integer for
  `D = (L₋₁ + 1)! ^ E d ^ ((L₋₁ + 1) E)` when every `λ₀ + 1 ≤ E`
  (`TauCeti.factorial_pow_mul_pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast`),
  since `Δ(w; k)` is an integer at integers `w`.
* **Liouville's inequality.** At a finite place `w` of `F`,
  `NumberField.FinitePlace.neg_log_apply_sum_mul_prod_pow_le` bounds `-log w(D y)`, and
  `w(D) ≤ 1`. The height of `β_j ^ N ζ ^ r_j` is at most `N h(β_j)` because `ζ` has height zero.
  If `w(z) ^ ρ ≤ ‖σ z‖` for all `z ∈ F`, this gives
  `log ‖φ(s; τ₀, τ)‖ ≥ -ρ ([F : ℚ] log (D ∑_λ |p(λ)| |Λ_λ|) + s N ∑ j, L_j h(β_j))`
  (`TauCeti.Yu.neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp`).

For `K` a finite extension of `ℚ_p` with the norm extending that of `ℚ_p`, and `σ` inducing the
place `w`, one can take `ρ = 1 / (e f)`, where `e` and `f` are the ramification index and residue
degree of `w` over `p`.

Comparing with the analytic upper bound gives the extrapolation step
(`TauCeti.Yu.sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt`): if `φ` vanishes on Yu's grid to
order `T`, and the analytic bound at a natural number `s` is smaller than
`exp (-ρ ([F : ℚ] log (D ∑_λ |p(λ)| |Λ_λ|) + s N ∑ j, L_j h(β_j)))`, then `φ(s; τ₀, τ) = 0`.

## Main results

* `TauCeti.Yu.neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp`: Yu's arithmetic lower bound
  for the values of the auxiliary function at natural numbers.
* `TauCeti.Yu.sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt`: the extrapolation step of Yu's
  Lemma 2.3.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §1,
  Lemma 1.3, and §2.4, the proof of Lemma 2.3 following (2.80)–(2.87).
-/

public section

open Finset NormedSpace NumberField Polynomial
open scoped Nat

namespace TauCeti.Yu

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  {ι κ : Type*} [Fintype ι]

/-- At a natural number `s`, the exponential factors of Yu's auxiliary function are the images of
products of powers in `F`. -/
private theorem exp_natCast_mul_sum_eq [CompleteSpace K] {F : Type*} [Field F] (σ : F →+* K)
    {γ : Option ι → F} (hγ : ∀ j, ‖σ (γ j) - 1‖ < amiceRadius p 0) {l : Option ι → ℤ}
    (hl : ∀ j, 0 ≤ l j) (s : ℕ) :
    exp ((s : K) * ∑ j, (l j : K) * log (σ (γ j))) = σ (∏ j, γ j ^ (l j * s).toNat) := by
  have h := Finset.exp_sum_intCast_mul_log (p := p) univ (fun j _ ↦ hγ j) fun j ↦ l j * s
  simp only [Int.cast_mul, Int.cast_natCast] at h
  rw [mul_sum, map_prod]
  convert h using 2 with j _
  · exact sum_congr rfl fun j _ ↦ by ring
  · rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg (mul_nonneg (hl j) (Nat.cast_nonneg s))]

include p in
/-- The exponent `ρ` comparing a finite place `w` with the norm of `K` is positive: at `z = 0`
the inequality `w(z) ^ ρ ≤ ‖σ z‖` excludes `ρ = 0`, and at the norm `n` of the prime of `w`, where
`w(n) < 1` and `‖σ n‖ ≤ 1`, it excludes `ρ < 0`. -/
private theorem pos_of_forall_rpow_le_norm {F : Type*} [Field F] [NumberField F] (σ : F →+* K)
    (w : FinitePlace F) {ρ : ℝ} (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) : 0 < ρ := by
  rcases lt_trichotomy ρ 0 with hρ | rfl | hρ
  · set n := Ideal.absNorm (FinitePlace.maximalIdeal w).asIdeal
    have hn : w (n : F) < 1 := by
      simpa using (FinitePlace.mk_apply_coe_lt_one_iff (FinitePlace.maximalIdeal w) (n : 𝓞 F)).2
        (Ideal.absNorm_mem _)
    have hn0 : 0 < w (n : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (by
      have := HeightOneSpectrum.one_lt_absNorm_nnreal (FinitePlace.maximalIdeal w)
      exact_mod_cast (zero_lt_one.trans this).ne'))
    have hσn : ‖σ (n : F)‖ ≤ 1 := by
      rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', ← Int.cast_natCast]
      exact Padic.norm_int_le_one _
    exact absurd ((Real.one_lt_rpow_of_pos_of_lt_one_of_neg hn0 hn hρ).trans_le
      ((hσ _).trans hσn)) (lt_irrefl 1)
  · have h := hσ 0
    norm_num at h
  · exact hρ

include p in
/-- **Liouville's inequality through `σ`.** If `-log w(D y) ≤ B` for a natural number `D ≠ 0`,
then `-ρ B ≤ log ‖σ y‖`, since `w(D) ≤ 1`. -/
private theorem neg_mul_le_log_norm_of_neg_log_le {F : Type*} [Field F] [NumberField F]
    (σ : F →+* K) (w : FinitePlace F) {ρ : ℝ} (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {D : ℕ} (hD : D ≠ 0)
    {y : F} {B : ℝ} (hB : -Real.log (w ((D : F) * y)) ≤ B) : -(ρ * B) ≤ Real.log ‖σ y‖ := by
  have hρ := pos_of_forall_rpow_le_norm (p := p) σ w hσ
  rcases eq_or_ne y 0 with rfl | hy
  · have hB0 : 0 ≤ B := by simpa using hB
    simpa using mul_nonneg hρ.le hB0
  have hwy : 0 < w y := FinitePlace.pos_iff.2 hy
  have hle : -Real.log (w y) ≤ B := by
    refine le_trans ?_ hB
    rw [neg_le_neg_iff, map_mul]
    refine Real.log_le_log (mul_pos (FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hD)) hwy) ?_
    exact mul_le_of_le_one_left (apply_nonneg w y) (by simpa using FinitePlace.apply_le_one w D)
  refine le_trans ?_ (Real.log_le_log (Real.rpow_pos_of_pos hwy ρ) (hσ y))
  rw [Real.log_rpow hwy, neg_mul_eq_mul_neg]
  exact mul_le_mul_of_nonneg_left (neg_le.1 hle) hρ.le

/-- `D Λ` is an integer for `D = k! ^ E d ^ (k E)` and
`Λ = Δ(x; k, e, τ₀) ∏ j, Δ(w_j; τ_j)` with `e ≤ E`, integers `w_j` and `d x ∈ ℤ`. -/
private theorem exists_intCast_eq_mul_eval_mul_prod_eval (k : ℕ) {e E : ℕ} (he : e ≤ E)
    (τ₀ : ℕ) (τ : ι → ℕ) {d : ℕ} {x : ℚ} (hx : (d : ℚ) * x ∈ Set.range (Int.cast : ℤ → ℚ))
    (w : ι → ℤ) : ∃ z : ℤ, (z : ℚ) = ((k ! ^ E * d ^ (k * E) : ℕ) : ℚ) *
      ((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) k ^ e)).eval x *
        ∏ j, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval ((w j : ℤ) : ℚ)) := by
  obtain ⟨z, hz⟩ :=
    factorial_pow_mul_pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast k e τ₀ hx
  -- `Δ(w_j; τ_j)` is an integer, by the denominator bound with `l = 1` and `m = 0`.
  have hcj (j : ι) : ∃ c : ℤ, (c : ℚ) = (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval (w j : ℚ) := by
    obtain ⟨c, hc⟩ := lcm_pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast
      (τ j) 1 0 (w j)
    exact ⟨c, by simpa using hc⟩
  choose cj hcj using hcj
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le he
  refine ⟨((k ! ^ c * d ^ (k * c) : ℕ) : ℤ) * z * ∏ j, cj j, ?_⟩
  simp only [Int.cast_mul, Int.cast_prod, hz, hcj, Nat.cast_mul, Nat.cast_pow, mul_add, pow_add]
  push_cast
  ring

/-- At a natural number `s`, Yu's auxiliary function is the image under `σ` of an element of
`F`. -/
private theorem sum_mul_aeval_hasseDeriv_mul_exp_eq_map [CompleteSpace K] {F : Type*} [Field F]
    (σ : F →+* K) {t : Finset κ} (a : κ → ℤ) (β : Option ι → F) (ζ : F) {N : ℕ} {r : Option ι → ℕ}
    (hα : ∀ j, ‖σ (β j) ^ N * σ ζ ^ r j - 1‖ < amiceRadius p 0) (b : Option ι → ℤ)
    {l : κ → Option ι → ℤ} (hl : ∀ i ∈ t, ∀ j, 0 ≤ l i j) (u : ℤ_[p]) (m : κ → ℤ_[p])
    (L₁ : ℕ) (e : κ → ℕ) (s : ℕ) {x : κ → ℚ} (hx : ∀ i ∈ t, ((u * s + m i : ℤ_[p]) : ℚ_[p]) = x i)
    (τ₀ : ℕ) (τ : ι → ℕ) :
    ∑ i ∈ t, (a i : K) * algebraMap ℚ_[p] K
        (aeval ((u * s + m i : ℤ_[p]) : ℚ_[p])
            (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
          ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
            (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
        exp ((s : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) =
      σ (∑ i ∈ t, (a i : F) *
        (((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval (x i) *
          ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
            ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ) : ℚ) : F) *
        ∏ j, (β j ^ N * ζ ^ r j) ^ (l i j * s).toNat) := by
  rw [map_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hexp := exp_natCast_mul_sum_eq σ (γ := fun j ↦ β j ^ N * ζ ^ r j)
    (fun j ↦ by simpa using hα j) (fun j ↦ hl i hi j) s
  simp only [map_mul, map_pow] at hexp
  -- The rational factor, through `ℚ → ℚ_[p] → K`.
  have hprod : ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
      (Ring.multichoose (X + 1 : ℚ[X]) (τ j)) = algebraMap ℚ ℚ_[p]
        (∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
          ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ)) := by
    rw [map_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← map_intCast (algebraMap ℚ ℚ_[p]), aeval_algebraMap_apply_eq_algebraMap_eval]
  have hΔ : aeval (x i : ℚ_[p]) (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) =
      algebraMap ℚ ℚ_[p] ((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval
        (x i)) := by
    rw [← eq_ratCast (algebraMap ℚ ℚ_[p]), aeval_algebraMap_apply_eq_algebraMap_eval]
  -- Both sides are `a_i Λ_i ∏ j, σ(γ_j) ^ (l_{i j} s)`, with `Λ_i` cast along `ℚ → ℚ_[p] → K`.
  rw [hexp, hx i hi, hΔ, hprod, ← map_mul, eq_ratCast, map_ratCast]
  simp only [map_mul, map_intCast, map_ratCast]

/-- **Yu's arithmetic lower bound** (Yu 1990, Lemma 1.3 in the proof of Lemma 2.3). Let `F`
be a number field with a finite place `w`, and `σ : F →+* K` an embedding into the `p`-adic field
`K` with `w(z) ^ ρ ≤ ‖σ z‖` for some real `ρ` (necessarily `ρ > 0`). Let `β_j ∈ F`, let `ζ ∈ F`
have finite order, and suppose that each `σ(β_j) ^ N σ(ζ) ^ r_j` lies in the exponential disc.
Consider, at a natural number `s`, the value

`φ(s; τ₀, τ) = ∑_{i ∈ t} a_i Δ(u s + m_i; L₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`
`  exp (s ∑ j, l_{i j} log (σ(β_j) ^ N σ(ζ) ^ r_j))`

with integer coefficients `a_i`, exponents `0 ≤ l_{i j} ≤ L_j` and `e_i ≤ E`. Suppose that the
`p`-adic integers `u s + m_i` are rational numbers `x_i` with `d x_i ∈ ℤ` for some `d > 0`, and let
`Λ_i = Δ(x_i; L₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j) ∈ ℚ` and
`D = (L₁ + 1)! ^ E d ^ ((L₁ + 1) E)`. Then

`log ‖φ(s; τ₀, τ)‖ ≥ -ρ ([F : ℚ] log (D ∑_{i ∈ t} |a_i| |Λ_i|) + s N ∑ j, L_j h(β_j))`,

where `h` is the logarithmic height `logHeight₁`, relative to `F`. The bound is meaningful for
`φ(s; τ₀, τ) ≠ 0`; for `φ(s; τ₀, τ) = 0` the left side is `0`.

In Yu's application `u = q⁻ᴶ`, `m_i = λ₋₁`, `e_i = λ₀ + 1`, `d = q ^ J`, and `none` is the index
`n`. -/
theorem neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp [CompleteSpace K] {F : Type*} [Field F]
    [NumberField F] (σ : F →+* K) (w : FinitePlace F) {ρ : ℝ} (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖)
    {t : Finset κ} (a : κ → ℤ) (β : Option ι → F) {ζ : F} (hζ : IsOfFinOrder ζ) {N : ℕ}
    {r : Option ι → ℕ} (hα : ∀ j, ‖σ (β j) ^ N * σ ζ ^ r j - 1‖ < amiceRadius p 0)
    (b : Option ι → ℤ) {l : κ → Option ι → ℤ} {L : Option ι → ℕ}
    (hl : ∀ i ∈ t, ∀ j, 0 ≤ l i j ∧ l i j ≤ L j) (u : ℤ_[p]) (m : κ → ℤ_[p]) (L₁ : ℕ)
    {e : κ → ℕ} {E : ℕ} (he : ∀ i ∈ t, e i ≤ E) (s : ℕ) {x : κ → ℚ}
    (hx : ∀ i ∈ t, ((u * s + m i : ℤ_[p]) : ℚ_[p]) = x i) {d : ℕ} (hd : 0 < d)
    (hdx : ∀ i ∈ t, (d : ℚ) * x i ∈ Set.range (Int.cast : ℤ → ℚ)) (τ₀ : ℕ) (τ : ι → ℕ) :
    -(ρ * (Module.finrank ℚ F * Real.log ((L₁ + 1)! ^ E * d ^ ((L₁ + 1) * E) *
        ∑ i ∈ t, |(a i : ℝ)| *
          |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval (x i) *
            ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
              ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ) : ℚ) : ℝ)|) +
        s * N * ∑ j, L j * Height.logHeight₁ (β j))) ≤
      Real.log ‖∑ i ∈ t, (a i : K) * algebraMap ℚ_[p] K
          (aeval ((u * s + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp ((s : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j))‖ := by
  classical
  -- The rational factors `Λ_i`, kept opaque, and the integers `z_i = D Λ_i`.
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : κ → ℚ, ∀ i, Λ i =
      (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval (x i) *
        ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
          ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ) := ⟨_, fun _ ↦ rfl⟩
  set D : ℕ := (L₁ + 1)! ^ E * d ^ ((L₁ + 1) * E)
  have hint (i : κ) (hi : i ∈ t) : ∃ z : ℤ, (z : ℚ) = D * Λ i := by
    rw [hΛ]
    exact exists_intCast_eq_mul_eval_mul_prod_eval (L₁ + 1) (he i hi) τ₀ τ (hdx i hi) _
  choose! z hz using hint
  rw [sum_mul_aeval_hasseDeriv_mul_exp_eq_map σ a β ζ hα b (fun i hi j ↦ (hl i hi j).1) u m L₁ e s
    hx τ₀ τ]
  simp only [← hΛ]
  refine neg_mul_le_log_norm_of_neg_log_le (p := p) σ w hσ (D := D) (by positivity) ?_
  -- Liouville's inequality for `D y = ∑_i a_i z_i ∏ j, γ_j ^ (l_{i j} s)`.
  have hDy :
      (D : F) * ∑ i ∈ t, (a i : F) * (Λ i : F) * ∏ j, (β j ^ N * ζ ^ r j) ^ (l i j * s).toNat =
      ∑ i ∈ t, ((a i * z i : ℤ) : F) * ∏ j, (β j ^ N * ζ ^ r j) ^ (l i j * s).toNat := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have := congrArg (Rat.cast : ℚ → F) (hz i hi)
    push_cast at this ⊢
    rw [this]
    ring
  rw [hDy]
  refine (FinitePlace.neg_log_apply_sum_mul_prod_pow_le w t (fun i ↦ a i * z i)
    (e := fun i j ↦ (l i j * s).toNat) (L := fun j ↦ L j * s) (fun i hi j ↦ by
      rw [Int.toNat_le]
      push_cast
      exact mul_le_mul_of_nonneg_right (hl i hi j).2 (Nat.cast_nonneg s)) _).trans_eq ?_
  -- The coefficient sum is `D ∑_i |a_i| |Λ_i|`, and `h(β_j ^ N ζ ^ r_j) = N h(β_j)`.
  congr 1
  · congr 2
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have := congrArg (Rat.cast : ℚ → ℝ) (hz i hi)
    push_cast at this ⊢
    rw [abs_mul, this, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ D by positivity)]
    simp only [D]
    push_cast
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Height.logHeight₁_mul_of_isOfFinOrder _ (hζ.pow), Height.logHeight₁_pow]
    push_cast
    ring

/-- **The extrapolation step of Yu's Lemma 2.3.** Assume the hypotheses of Yu's analytic upper
bound `TauCeti.Yu.norm_sum_mul_aeval_hasseDeriv_mul_exp_le_max_norm_factorial_pow` for the
auxiliary function

`φ(y; τ₀, τ) = ∑_{i ∈ t} a_i Δ(u y + m_i; L₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`
`  exp (y ∑ j, l_{i j} log (σ(β_j) ^ N σ(ζ) ^ r_j))`,

in particular its vanishing at the integers `0 ≤ j < N'` not divisible by `q`, to order `T`. Assume
moreover the hypotheses of Yu's arithmetic lower bound
`TauCeti.Yu.neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp` at a natural number `s`: the
data `β_j`, `ζ` and the integer coefficients `a_i` come from a number field `F` with a finite place
`w` and an embedding `σ : F →+* K` with `w(z) ^ ρ ≤ ‖σ z‖`, the exponents satisfy
`0 ≤ l_{i j} ≤ L_j`, and the `p`-adic integers `u s + m_i` are rational numbers `x_i` with
`d x_i ∈ ℤ`. If the analytic upper bound at `s` is smaller than the arithmetic lower bound

`exp (-ρ ([F : ℚ] log (D ∑_{i ∈ t} |a_i| |Λ_i|) + s N ∑ j, L_j h(β_j)))`,

with `D = (L₁ + 1)! ^ E d ^ ((L₁ + 1) E)` and
`Λ_i = Δ(x_i; L₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`, then `φ(s; τ₀, τ) = 0`.

This is how each step of Yu's Lemma 2.3 enlarges the set of zeros of `φ_{J,t}` (Yu 1990,
§2.4, the proof of Lemma 2.3). -/
theorem sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt [CompleteSpace K]
    {F : Type*} [Field F] [NumberField F] (σ : F →+* K) (w : FinitePlace F) {ρ : ℝ}
    (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {t : Finset κ} {β : Option ι → F} {ζ : F} (hζ : IsOfFinOrder ζ)
    {N : ℕ} {r : Option ι → ℕ} (hα : ∀ j, ‖σ (β j) ^ N * σ ζ ^ r j - 1‖ < amiceRadius p 0)
    {b : Option ι → ℤ} (hb : (b none : K) ≠ 0)
    (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    {l : κ → Option ι → ℤ} {L : Option ι → ℕ} (hl : ∀ i ∈ t, ∀ j, 0 ≤ l i j ∧ l i j ≤ L j)
    {c : ℝ} (hc : 1 ≤ c)
    (hγ : ∀ i ∈ t, ‖∑ j : ι, ((l i (some j) : K) - (b (some j) : K) / (b none : K) *
      (l i none : K)) * log (σ (β (some j)) ^ N * σ ζ ^ r (some j))‖ * c <
        (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hℓ : ∀ j : ι, ‖log (σ (β (some j)) ^ N * σ ζ ^ r (some j))‖ ≤
      Ξ * ‖(b none : K)‖ * (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → ℤ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i ∈ t, ‖(a i : K)‖ ≤ C) {u : ℤ_[p]} (hu : ‖u‖ = 1)
    {m : κ → ℤ_[p]} {L₁ : ℕ} {e : κ → ℕ} {E : ℕ} (he : ∀ i ∈ t, e i ≤ E) {q : ℕ}
    (hq : p.Coprime q) {N' T : ℕ}
    (hzero : ∀ j < N', ¬q ∣ j → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ i ∈ t, (a i : K) * algebraMap ℚ_[p] K
          (aeval ((u * j + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp ((j : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) = 0)
    {τ₀ : ℕ} {τ : ι → ℕ} (hτ : τ₀ + ∑ i, τ i ≤ T) (s : ℕ) {x : κ → ℚ}
    (hx : ∀ i ∈ t, ((u * s + m i : ℤ_[p]) : ℚ_[p]) = x i) {d : ℕ} (hd : 0 < d)
    (hdx : ∀ i ∈ t, (d : ℚ) * x i ∈ Set.range (Int.cast : ℤ → ℚ))
    (hlt : max (max (c⁻¹ ^ τ₀ * (C * (c ^ (L₁ + 1) / ‖((L₁ + 1)! : ℤ_[p])‖) ^ E) *
          (‖((N' / q)! : ℤ_[p])‖ ^ (q - 1) / c ^ ((range N').filter (¬q ∣ ·)).card) ^
            (T + 1 - (τ₀ + ∑ i, τ i)))
        (C * (L₁ + 1) ^ T * ‖∏ j, σ (β j) ^ b j - 1‖ / ‖(b none : K)‖ *
          (c ^ (((range N').filter (¬q ∣ ·)).card - 1) / ‖((N' - 1)! : ℤ_[p])‖) ^
            (T + 1 - (τ₀ + ∑ i, τ i)) * (Ξ * c * max (N' : ℝ) 1) ^ (T - (τ₀ + ∑ i, τ i))))
        (C * (L₁ + 1) ^ T * ‖∏ j, σ (β j) ^ b j - 1‖ / ‖(b none : K)‖) <
      Real.exp (-(ρ * (Module.finrank ℚ F * Real.log ((L₁ + 1)! ^ E * d ^ ((L₁ + 1) * E) *
        ∑ i ∈ t, |(a i : ℝ)| *
          |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)).eval (x i) *
            ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
              ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ) : ℚ) : ℝ)|) +
        s * N * ∑ j, L j * Height.logHeight₁ (β j))))) :
    ∑ i ∈ t, (a i : K) * algebraMap ℚ_[p] K
        (aeval ((u * s + m i : ℤ_[p]) : ℚ_[p])
            (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
          ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
            (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
        exp ((s : K) * ∑ j, (l i j : K) * log (σ (β j) ^ N * σ ζ ^ r j)) = 0 := by
  by_contra hne
  -- The analytic bound is stated over a `ℚ`-algebra; any `ℚ`-algebra structure on `K` will do.
  let : Algebra ℚ K := ((algebraMap ℚ_[p] K).comp (algebraMap ℚ ℚ_[p])).toAlgebra
  have hup := norm_sum_mul_aeval_hasseDeriv_mul_exp_le_max_norm_factorial_pow
    (σ.toMonoidHom.isOfFinOrder hζ) hα hb hb_le hc hγ hΞ hℓ hC ha hu he hq hzero hτ (s : ℤ_[p])
  simp only [PadicInt.coe_natCast, map_natCast] at hup
  have hlow := neg_mul_le_log_norm_sum_mul_aeval_hasseDeriv_mul_exp σ w hσ a β hζ hα b hl u m L₁
    he s hx hd hdx τ₀ τ
  rw [Real.le_log_iff_exp_le (norm_pos_iff.2 hne)] at hlow
  exact (hlow.trans hup).not_gt hlt

end TauCeti.Yu
