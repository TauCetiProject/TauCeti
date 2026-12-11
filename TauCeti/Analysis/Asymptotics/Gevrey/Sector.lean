/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Gevrey asymptotics on sectors, flatness and optimal truncation

A sector `{x | α < arg x < β, 0 < |x| < ρ}` at the singular point `x = 0`, of any opening, also
wider than `2π`, is described in the logarithmic coordinate `x = exp ζ` as the half-strip
`logSector α β ρ = {ζ | Re ζ < log ρ, α < Im ζ < β}`; the term `aₙ xⁿ` of a series becomes
`cexp (n * ζ) • a n` and `|x| = exp (Re ζ)`. A proper subsector is `α < α' ≤ Im ζ ≤ β' < β`,
`Re ζ ≤ log ρ'` with `0 < ρ' < ρ`.

A function `f` is Gevrey asymptotic of order `s` to `∑ aₙ xⁿ` on the sector
(`IsGevreyAsymp s a f α β ρ`) when it is holomorphic there and on every proper subsector the
remainder after `N` terms is at most `C A^N (N!)^s |x|^N` for all `N`; it is exponentially flat of
order `k` (`IsExpFlat k f α β ρ`) when on every proper subsector `‖f x‖ ≤ K exp(−A/|x|^k)` with
`A > 0`.

For `s > 0`, the functions Gevrey asymptotic of order `s` to the zero series are exactly the
holomorphic functions exponentially flat of order `1/s` (`isGevreyAsymp_zero_iff`), and
truncating a Gevrey asymptotic series after `⌊(B |x|)^(−1/s)⌋` terms leaves a remainder at most
`C exp(−(B |x|)^(−1/s))` (`IsGevreyAsymp.optimal_truncation`; for `s ≤ 0` the number of terms is
bounded on a proper subsector and the statement holds trivially). Both rest on two real estimates:
for `N^s e A r ≤ 1`, as for `N = ⌊(e A r)^(−1/s)⌋`, `(N!)^s ≤ N^(sN)` gives
`A^N (N!)^s r^N ≤ e^(−N)` (`pow_mul_factorial_rpow_mul_pow_le_exp`), and `y^N/N! ≤ e^y` gives
`exp(−A u) ≤ (N!)^s (s/A)^(sN) u^(−sN)` (`exp_neg_mul_le_factorial_rpow_mul`).

## Main definitions

* `TauCeti.logSector α β ρ`: the sector in logarithmic coordinates.
* `TauCeti.IsGevreyAsymp s a f α β ρ`: `f` is Gevrey asymptotic of order `s` to `a` on the sector.
* `TauCeti.IsExpFlat k f α β ρ`: `f` is exponentially flat of order `k` on the sector.

## Main results

* `TauCeti.isGevreyAsymp_zero_iff`: Gevrey asymptotic to `0` of order `s` is holomorphic and
  exponentially flat of order `1/s`.
* `TauCeti.IsGevreyAsymp.optimal_truncation`: optimal truncation.
* `TauCeti.pow_mul_factorial_rpow_mul_pow_le_exp`, `TauCeti.exp_neg_mul_le_factorial_rpow_mul`:
  the two real estimates.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II*, Lecture Notes in
  Mathematics 2154, Springer, 2016, Definitions 1.2.7 and 1.2.15, (1.13), and Proposition 1.2.17,
  pp. 16–21.
-/

public section

noncomputable section

open Set Complex
open scoped Nat

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The sector `{x | α < arg x < β, 0 < |x| < ρ}` of the Riemann surface of the logarithm, in the
coordinate `x = exp ζ`: the half-strip `Re ζ < log ρ`, `α < Im ζ < β`. -/
def logSector (α β ρ : ℝ) : Set ℂ :=
  {ζ | ζ.re < Real.log ρ ∧ ζ.im ∈ Ioo α β}

/-- Membership in `logSector α β ρ`. -/
@[simp]
theorem mem_logSector {α β ρ : ℝ} {ζ : ℂ} :
    ζ ∈ logSector α β ρ ↔ ζ.re < Real.log ρ ∧ ζ.im ∈ Ioo α β := Iff.rfl

/-- A sector with `β ≤ α` is empty. -/
theorem logSector_eq_empty {α β ρ : ℝ} (h : β ≤ α) : logSector α β ρ = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hζ ↦ (hζ.2.1.trans hζ.2.2).not_ge h

/-- `f` is holomorphic on `logSector α β ρ` and Gevrey asymptotic of order `s` to `∑ aₙ xⁿ` on it:
on every proper subsector the remainder after `N` terms is at most `C A^N (N!)^s |x|^N`
(Loday-Richaud, Definition 1.2.7, (1.13)). -/
def IsGevreyAsymp (s : ℝ) (a : ℕ → E) (f : ℂ → E) (α β ρ : ℝ) : Prop :=
  DifferentiableOn ℂ f (logSector α β ρ) ∧
    ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ →
      ∃ C A : ℝ, ∀ (N : ℕ) (ζ : ℂ), ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
        ‖f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n‖ ≤
          C * A ^ N * (N ! : ℝ) ^ s * Real.exp (N * ζ.re)

/-- `f` is exponentially flat of order `k` on `logSector α β ρ`: on every proper subsector,
`‖f x‖ ≤ K exp(−A/|x|^k)` with `A > 0` (Loday-Richaud, Definition 1.2.15). -/
def IsExpFlat (k : ℝ) (f : ℂ → E) (α β ρ : ℝ) : Prop :=
  ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ →
    ∃ K A : ℝ, 0 < A ∧ ∀ ζ : ℂ, ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
      ‖f ζ‖ ≤ K * Real.exp (-A * Real.exp (-k * ζ.re))

/-- **The optimal-truncation estimate**: for `s ≥ 0`, `A, r ≥ 0` and `N` with
`N^s · e A r ≤ 1`, `A^N (N!)^s r^N ≤ e^(−N)`, because `(N!)^s ≤ (N^s)^N` and `A N^s r ≤ 1/e`. -/
theorem pow_mul_factorial_rpow_mul_pow_le_exp {s A r : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) (hr : 0 ≤ r)
    {N : ℕ} (hN : (N : ℝ) ^ s * (Real.exp 1 * A * r) ≤ 1) :
    A ^ N * (N ! : ℝ) ^ s * r ^ N ≤ Real.exp (-N) := by
  -- `(N!)^s ≤ (N^s)^N`, from `N! ≤ N^N`
  have hfac : ((N ! : ℕ) : ℝ) ^ s ≤ ((N : ℝ) ^ s) ^ N := by
    rw [Real.rpow_pow_comm (Nat.cast_nonneg N)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.factorial_le_pow N) hs
  have hle : A * (N : ℝ) ^ s * r ≤ Real.exp (-1) := by
    have he := Real.exp_pos 1
    calc A * (N : ℝ) ^ s * r = (N : ℝ) ^ s * (Real.exp 1 * A * r) / Real.exp 1 := by
          field_simp
      _ ≤ 1 / Real.exp 1 := div_le_div_of_nonneg_right hN he.le
      _ = Real.exp (-1) := by rw [Real.exp_neg, one_div]
  calc A ^ N * ((N ! : ℕ) : ℝ) ^ s * r ^ N ≤ A ^ N * ((N : ℝ) ^ s) ^ N * r ^ N := by gcongr
    _ = (A * (N : ℝ) ^ s * r) ^ N := by ring
    _ ≤ Real.exp (-1) ^ N := pow_le_pow_left₀ (by positivity) hle N
    _ = Real.exp (-N) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- **The flatness estimate**: for `s > 0`, `A > 0` and every `N`,
`exp(−A exp(−x/s)) ≤ (N!)^s ((s/A)^s)^N exp(N x)`, from `y^N/N! ≤ e^y` at
`y = (A/s) exp(−x/s)`. -/
theorem exp_neg_mul_le_factorial_rpow_mul {s A : ℝ} (hs : 0 < s) (hA : 0 < A) (N : ℕ) (x : ℝ) :
    Real.exp (-A * Real.exp (-(1 / s) * x)) ≤
      (N ! : ℝ) ^ s * ((s / A) ^ s) ^ N * Real.exp (N * x) := by
  set y := A / s * Real.exp (-(1 / s) * x) with hy
  have hy0 : 0 < y := by positivity
  -- `exp(−A u) = exp(−y)^s` and `exp(−y) ≤ N!/y^N`
  have h1 : Real.exp (-A * Real.exp (-(1 / s) * x)) = Real.exp (-y) ^ s := by
    rw [← Real.exp_mul, hy]; congr 1; field_simp
  have h2 : Real.exp (-y) ≤ (N ! : ℝ) / y ^ N := exp_neg_le_factorial_div_pow hy0 N
  -- `y^s = (A/s)^s exp(−x)`
  have h3 : y ^ s = (A / s) ^ s * Real.exp (-x) := by
    rw [hy, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; field_simp
  rw [h1]
  calc Real.exp (-y) ^ s ≤ ((N ! : ℝ) / y ^ N) ^ s :=
        Real.rpow_le_rpow (Real.exp_pos _).le h2 hs.le
    _ = (N ! : ℝ) ^ s / (y ^ s) ^ N := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_pow_comm hy0.le]
    _ = (N ! : ℝ) ^ s * ((s / A) ^ s) ^ N * Real.exp (N * x) := by
        have hu : (A / s) ^ s * Real.exp (-x) = ((s / A) ^ s * Real.exp x)⁻¹ := by
          rw [mul_inv, Real.exp_neg, ← Real.inv_rpow (by positivity), inv_div]
        rw [h3, hu, inv_pow, div_inv_eq_mul, mul_pow, Real.exp_natCast_mul, mul_assoc]

/-- Optimal truncation for `s ≤ 0`: then `⌊|x|^(−1/s)⌋` is bounded on a proper subsector, and so
is the remainder. -/
private theorem IsGevreyAsymp.optimal_truncation_of_nonpos {s α β ρ : ℝ} (hs : s ≤ 0)
    {a : ℕ → E} {f : ℂ → E} (h : IsGevreyAsymp s a f α β ρ) (α' β' ρ' : ℝ) (hα : α < α')
    (hβ : β' < β) (hρ' : 0 < ρ') (hρ : ρ' < ρ) :
    ∃ C : ℝ, ∀ ζ : ℂ, ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
      ‖f ζ - ∑ n ∈ Finset.range ⌊(1 * Real.exp ζ.re) ^ (-1 / s)⌋₊, cexp (n * ζ) • a n‖ ≤
        C * Real.exp (-(1 * Real.exp ζ.re) ^ (-1 / s)) := by
  obtain ⟨C, A, hCA⟩ := h.2 α' β' ρ' hα hβ hρ' hρ
  have he : 0 ≤ -1 / s := div_nonneg_of_nonpos (by norm_num) hs
  set M := ⌊ρ' ^ (-1 / s)⌋₊
  set D := max |A| 1 * max ρ' 1
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
  refine ⟨|C| * D ^ M * Real.exp (ρ' ^ (-1 / s)), fun ζ hre him ↦ ?_⟩
  rw [one_mul]
  set r := Real.exp ζ.re
  have hr : r ≤ ρ' := (Real.exp_le_exp.2 hre).trans_eq (Real.exp_log hρ')
  set N := ⌊r ^ (-1 / s)⌋₊
  have hNM : N ≤ M := Nat.floor_le_floor (Real.rpow_le_rpow (Real.exp_pos _).le hr he)
  calc _ ≤ C * A ^ N * (N ! : ℝ) ^ s * Real.exp (N * ζ.re) := hCA N ζ hre him
    _ ≤ |C| * (|A| ^ N * (1 * max ρ' 1 ^ N)) := by
        rw [Real.exp_natCast_mul]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ ^ s),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ N), mul_assoc, mul_assoc]
        have h1 : (N ! : ℝ) ^ s ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 N.factorial_pos) hs
        have h2 : r ^ N ≤ max ρ' 1 ^ N :=
          pow_le_pow_left₀ (Real.exp_pos _).le (hr.trans (le_max_left _ _)) N
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 (by positivity) zero_le_one) (by positivity)) (abs_nonneg _)
    _ ≤ |C| * D ^ M := by
        gcongr
        rw [one_mul, ← mul_pow]
        calc (|A| * max ρ' 1) ^ N ≤ D ^ N :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) N
          _ ≤ D ^ M := pow_le_pow_right₀ hD hNM
    _ ≤ |C| * D ^ M * Real.exp (ρ' ^ (-1 / s) - r ^ (-1 / s)) := by
        refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp (sub_nonneg.2 ?_))
        exact Real.rpow_le_rpow (Real.exp_pos _).le hr he
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- **Optimal truncation**: on every proper subsector there are `C` and `B > 0` such that
truncating a Gevrey asymptotic series of order `s` after `⌊(B |x|)^(−1/s)⌋` terms leaves a
remainder at most `C exp(−(B |x|)^(−1/s))`. For `s > 0`, `B = e A` and `C = e |C₀|` from the
defining bound `C₀ A^N (N!)^s |x|^N` with `A ≥ 1`. -/
theorem IsGevreyAsymp.optimal_truncation {s α β ρ : ℝ} {a : ℕ → E} {f : ℂ → E}
    (h : IsGevreyAsymp s a f α β ρ) :
    ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ →
      ∃ C B : ℝ, 0 < B ∧ ∀ ζ : ℂ, ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
        ‖f ζ - ∑ n ∈ Finset.range ⌊(B * Real.exp ζ.re) ^ (-1 / s)⌋₊, cexp (n * ζ) • a n‖ ≤
          C * Real.exp (-(B * Real.exp ζ.re) ^ (-1 / s)) := by
  intro α' β' ρ' hα hβ hρ' hρ
  rcases le_or_gt s 0 with hs | hs
  · obtain ⟨C, hC⟩ := h.optimal_truncation_of_nonpos hs α' β' ρ' hα hβ hρ' hρ
    exact ⟨C, 1, one_pos, hC⟩
  obtain ⟨C, A, hCA⟩ := h.2 α' β' ρ' hα hβ hρ' hρ
  -- replace `C` by `|C|` and `A` by `max |A| 1`
  set A₀ := max |A| 1
  have hA₀ : 0 < A₀ := lt_max_of_lt_right one_pos
  refine ⟨|C| * Real.exp 1, Real.exp 1 * A₀, by positivity, fun ζ hre him ↦ ?_⟩
  set B := Real.exp 1 * A₀ * Real.exp ζ.re
  have hB : 0 < B := by positivity
  set t := B ^ (-1 / s)
  set N := ⌊t⌋₊
  -- `N^s B ≤ t^s B = 1`
  have hN : (N : ℝ) ^ s * B ≤ 1 := by
    have hts : t ^ s = B⁻¹ := by
      rw [← Real.rpow_mul hB.le, div_mul_cancel₀ _ hs.ne', Real.rpow_neg_one]
    calc (N : ℝ) ^ s * B ≤ t ^ s * B := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = 1 := by rw [hts, inv_mul_cancel₀ hB.ne']
  calc _ ≤ C * A ^ N * (N ! : ℝ) ^ s * Real.exp (N * ζ.re) := hCA N ζ hre him
    _ ≤ |C| * A₀ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N := by
        rw [Real.exp_natCast_mul]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ ^ s),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.exp ζ.re ^ N)]
        gcongr
        exact le_max_left |A| 1
    _ = |C| * (A₀ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N) := by ring
    _ ≤ |C| * Real.exp (1 - t) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (pow_mul_factorial_rpow_mul_pow_le_exp hs.le hA₀.le (Real.exp_pos _).le hN).trans ?_
        exact Real.exp_le_exp.2 (by linarith [Nat.lt_floor_add_one t])
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- **Flat equals exponentially flat**: for `s > 0`, `f` is Gevrey asymptotic of order `s` to the
zero series on `logSector α β ρ` exactly when it is holomorphic there and exponentially flat of
order `1/s` (Loday-Richaud, Proposition 1.2.17). -/
theorem isGevreyAsymp_zero_iff {s α β ρ : ℝ} (hs : 0 < s) {f : ℂ → E} :
    IsGevreyAsymp s (fun _ ↦ (0 : E)) f α β ρ ↔
      DifferentiableOn ℂ f (logSector α β ρ) ∧ IsExpFlat (1 / s) f α β ρ := by
  constructor
  · refine fun h ↦ ⟨h.1, fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
    obtain ⟨C, B, hB, hCB⟩ := h.optimal_truncation α' β' ρ' hα hβ hρ' hρ
    refine ⟨C, B ^ (-1 / s), Real.rpow_pos_of_pos hB _, fun ζ hre him ↦ ?_⟩
    -- `(B |x|)^(−1/s) = B^(−1/s) exp(−Re ζ / s)`
    have hrw : (B * Real.exp ζ.re) ^ (-1 / s) = B ^ (-1 / s) * Real.exp (-(1 / s) * ζ.re) := by
      rw [Real.mul_rpow hB.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    simpa [hrw] using hCB ζ hre him
  · rintro ⟨hf, hflat⟩
    refine ⟨hf, fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
    obtain ⟨K, A, hA, hKA⟩ := hflat α' β' ρ' hα hβ hρ' hρ
    refine ⟨K, (s / A) ^ s, fun N ζ hre him ↦ ?_⟩
    have hK := hKA ζ hre him
    have hK0 : 0 ≤ K := by
      by_contra! hK0
      exact (norm_nonneg _).not_gt (hK.trans_lt (mul_neg_of_neg_of_pos hK0 (Real.exp_pos _)))
    simp only [smul_zero, Finset.sum_const_zero, sub_zero]
    exact hK.trans ((mul_le_mul_of_nonneg_left (exp_neg_mul_le_factorial_rpow_mul hs hA N ζ.re)
      hK0).trans_eq (by ring))

end TauCeti
