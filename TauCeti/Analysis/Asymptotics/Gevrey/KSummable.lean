/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Asymptotics.Gevrey.Basic
public import TauCeti.Analysis.Asymptotics.Gevrey.Sector
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Asymptotics.Gevrey.Poincare
import TauCeti.Analysis.Asymptotics.Gevrey.Watson

/-!
# Ramis's `k`-summability on arcs and directions

A formal power series `∑ aₙ xⁿ` is *`k`-summable* on a closed arc `[α, β]` (`TauCeti.IsKSummableOn`)
when `π / k ≤ β - α` and there exists `f` Gevrey asymptotic of order `1 / k` to `a` on an open
sector `TauCeti.logSector α' β' ρ` containing `[α, β]` (`α' < α`, `β < β'`, `0 < ρ`). Such `f` is a
*`k`-sum* of `a` on `[α, β]` (`TauCeti.IsKSumOn`). Summability in a direction `θ`
(`TauCeti.IsKSummable`) is summability on `[θ - π / (2 k), θ + π / (2 k)]`.

By Watson uniqueness (`TauCeti.isGevreyAsymp_unique`), any two `k`-sums of a series on `[α, β]`
agree on an open sector containing `[α, β]` (`TauCeti.IsKSumOn.eventuallyEq`). When `α ≤ β`
(automatic for `0 ≤ k`), a `k`-sum uniquely determines its formal series
(`TauCeti.IsKSumOn.eq_coeff`, `TauCeti.IsKSumOn.eq_coeff_of_eventuallyEq`), which is Gevrey of
order `1 / k` (`TauCeti.IsKSumOn.isGevrey`). Conversely, every convergent series
(`TauCeti.IsGevrey 0`) in a complete space is `k`-summable on every `k`-wide arc for `0 ≤ k`
(`TauCeti.IsGevrey.isKSumOn`). On a fixed arc, `k`-summable series form a differential algebra
(sums, scalar multiples, Cauchy products in a normed `ℂ`-algebra, and `d/dx = exp (-ζ) d/dζ` in a
complete space), and ramification `x = t^r` (`TauCeti.ramify`, `0 < r`) identifies `k`-summability
on `[α, β]` with `(r * k)`-summability on `[α / r, β / r]` (`TauCeti.isKSumOn_ramify_iff`).

## Main definitions

* `TauCeti.IsKSumOn`, `TauCeti.IsKSummableOn`, `TauCeti.IsKSummable`, `TauCeti.ramify`.

## Main results

* `TauCeti.IsKSumOn.eventuallyEq`, `TauCeti.IsKSumOn.eq_coeff`,
  `TauCeti.IsKSumOn.eq_coeff_of_eventuallyEq`: uniqueness of `k`-sums and injectivity on germs.
* `TauCeti.IsKSumOn.isGevrey`, `TauCeti.IsGevrey.isKSumOn`: Gevrey growth and convergent series.
* `TauCeti.IsKSumOn.add`, `TauCeti.IsKSumOn.sub`, `TauCeti.IsKSumOn.const_smul`,
  `TauCeti.IsKSumOn.mul`, `TauCeti.IsKSumOn.exp_neg_smul_deriv`,
  `TauCeti.IsKSumOn.exp_neg_mul_deriv`: differential algebra closure.
* `TauCeti.isKSumOn_ramify_iff`, `TauCeti.isKSummableOn_ramify_iff`,
  `TauCeti.isKSummable_ramify_iff`: ramification compatibility.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Definitions 5.1.2 and 5.1.6,
  Propositions 5.1.10 and 5.1.11, pp. 135–138.
-/

public section

noncomputable section

open Set Complex Filter
open scoped Nat Real Topology

namespace TauCeti

section PrivateSectorHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {s t α β ρ α₁ β₁ ρ₁ α₂ β₂ ρ₂ : ℝ} {a b : ℕ → E} {f g : ℂ → E}

private theorem arc_width_dir (k θ : ℝ) : π / k ≤ θ + π / (2 * k) - (θ - π / (2 * k)) :=
  (by ring : θ + π / (2 * k) - (θ - π / (2 * k)) = π / k).ge

private theorem logSector_mono (hα : α₁ ≤ α₂) (hβ : β₂ ≤ β₁) (hρ₂ : 0 < ρ₂) (hρ : ρ₂ ≤ ρ₁) :
    logSector α₂ β₂ ρ₂ ⊆ logSector α₁ β₁ ρ₁ := fun _ hζ ↦
  let ⟨hre, hlo, hhi⟩ := mem_logSector.1 hζ
  mem_logSector.2 ⟨hre.trans_le (Real.log_le_log hρ₂ hρ), hα.trans_lt hlo, lt_of_lt_of_le hhi hβ⟩

private theorem isGevreyAsymp_mono_sector (hf : IsGevreyAsymp s a f α₁ β₁ ρ₁) (hα : α₁ ≤ α₂)
    (hβ : β₂ ≤ β₁) (hρ₂ : 0 < ρ₂) (hρ : ρ₂ ≤ ρ₁) : IsGevreyAsymp s a f α₂ β₂ ρ₂ :=
  isGevreyAsymp_iff.2 ⟨hf.differentiableOn.mono (logSector_mono hα hβ hρ₂ hρ),
    fun _ _ _ hα' hβ' hρ' hρ'' ↦
      hf.exists_bound (hα.trans_lt hα') (hβ'.trans_le hβ) hρ' (hρ''.trans_le hρ)⟩
private theorem isGevreyAsymp_congr (hf : IsGevreyAsymp s a f α β ρ)
    (hfg : EqOn f g (logSector α β ρ)) : IsGevreyAsymp s a g α β ρ :=
  isGevreyAsymp_iff.2 ⟨hf.differentiableOn.congr fun _ hζ ↦ (hfg hζ).symm,
    fun α' β' ρ' hα hβ hρ' hρ ↦ let ⟨C, A, hCA⟩ := hf.exists_bound hα hβ hρ' hρ
      ⟨C, A, fun N ζ hre him ↦ by
        rw [← hfg (mem_logSector.2 ⟨hre.trans_lt (Real.log_lt_log hρ' hρ),
          hα.trans_le him.left, him.right.trans_lt hβ⟩)]; exact hCA N ζ hre him⟩⟩
private theorem isGevreyAsymp_mono_order (hf : IsGevreyAsymp s a f α β ρ) (hst : s ≤ t) :
    IsGevreyAsymp t a f α β ρ :=
  isGevreyAsymp_iff.2 ⟨hf.differentiableOn, fun α' β' ρ' hα hβ hρ' hρ ↦
    let ⟨C, A, hC, hA, hCA⟩ := hf.exists_bound_nonneg hα hβ hρ' hρ
    ⟨C, A, fun N ζ hre him ↦ (hCA N ζ hre him).trans (by
      rw [Real.exp_natCast_mul]
      have h1 : (1 : ℝ) ≤ N ! := by exact_mod_cast N.factorial_pos
      have := Real.rpow_le_rpow_of_exponent_le h1 hst
      have : 0 ≤ A := zero_le_one.trans hA; gcongr)⟩⟩
private theorem isGevreyAsymp_zero : IsGevreyAsymp s (0 : ℕ → E) (0 : ℂ → E) α β ρ :=
  isGevreyAsymp_iff.2 ⟨differentiableOn_const 0, fun _ _ _ _ _ _ _ ↦ ⟨0, 1, fun _ _ _ _ ↦ by simp⟩⟩
private theorem isGevreyAsymp_neg (hf : IsGevreyAsymp s a f α β ρ) :
    IsGevreyAsymp s (-a) (-f) α β ρ := by simpa only [zero_sub] using isGevreyAsymp_zero.sub hf
private theorem isGevreyAsymp_add (hf : IsGevreyAsymp s a f α β ρ)
    (hg : IsGevreyAsymp s b g α β ρ) : IsGevreyAsymp s (a + b) (f + g) α β ρ := by
  simpa only [sub_neg_eq_add] using hf.sub (isGevreyAsymp_neg hg)
private theorem isGevreyAsymp_const_smul (c : ℂ) (hf : IsGevreyAsymp s a f α β ρ) :
    IsGevreyAsymp s (c • a) (c • f) α β ρ :=
  isGevreyAsymp_iff.2 ⟨hf.differentiableOn.const_smul c, fun α' β' ρ' hα hβ hρ' hρ ↦
    let ⟨C, A, hCA⟩ := hf.exists_bound hα hβ hρ' hρ
    ⟨‖c‖ * C, A, fun N ζ hre him ↦ by
      have hrw : (c • f) ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • (c • a) n =
          c • (f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n) := by
        simp only [Pi.smul_apply, smul_sub, Finset.smul_sum, smul_comm c]
      rw [hrw, norm_smul]
      exact (mul_le_mul_of_nonneg_left (hCA N ζ hre him) (norm_nonneg c)).trans_eq (by ring)⟩⟩

private theorem factorial_succ_rpow_le (n : ℕ) (s : ℝ) :
    ((n + 1)! : ℝ) ^ s ≤ ((2 : ℝ) ^ |s|) ^ n * (n ! : ℝ) ^ s := by
  have hn : ((n + 1 : ℕ) : ℝ) ^ s ≤ ((2 : ℝ) ^ |s|) ^ n :=
    Real.rpow_le_two_rpow_abs_pow (by exact_mod_cast Nat.succ_pos n)
      (by exact_mod_cast n.lt_two_pow_self) s
  rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]; gcongr
private theorem isGevrey_of_bound_at {ρ' C A : ℝ} (hρ' : 0 < ρ') (hC : 0 ≤ C) (hA : 1 ≤ A)
    {ζ : ℂ} (hre : ζ.re = Real.log ρ')
    (hCA : ∀ N : ℕ, ‖f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n‖ ≤
      C * A ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N) :
    ∃ Ca Aa : ℝ, 0 ≤ Ca ∧ 1 ≤ Aa ∧ ∀ n : ℕ, ‖a n‖ ≤ Ca * Aa ^ n * (n ! : ℝ) ^ s := by
  have : 0 ≤ A := zero_le_one.trans hA
  have hexp : Real.exp ζ.re = ρ' := by rw [hre, Real.exp_log hρ']
  have h2s : 1 ≤ (2 : ℝ) ^ |s| := Real.one_le_rpow (by norm_num) (abs_nonneg s)
  refine ⟨C * (1 + A * ρ'), A * 2 ^ |s|, by positivity, one_le_mul_of_one_le_of_one_le hA h2s,
    fun n ↦ ?_⟩
  have hnorm := norm_sub_le_of_le (hCA n) (hCA (n + 1))
  rw [show (f ζ - ∑ k ∈ Finset.range n, cexp (k * ζ) • a k) -
      (f ζ - ∑ k ∈ Finset.range (n + 1), cexp (k * ζ) • a k) = cexp (n * ζ) • a n by
      rw [Finset.sum_range_succ]; abel,
    norm_smul, Complex.norm_exp, mul_re, natCast_re, natCast_im, zero_mul, sub_zero,
    Real.exp_natCast_mul, hexp] at hnorm
  have hdiv : ‖a n‖ ≤ C * A ^ n * (n ! : ℝ) ^ s + C * A ^ (n + 1) * ((n + 1)! : ℝ) ^ s * ρ' :=
    le_of_mul_le_mul_left (hnorm.trans_eq (by rw [pow_succ]; ring)) (pow_pos hρ' n)
  have h2pow : (1 : ℝ) ≤ ((2 : ℝ) ^ |s|) ^ n := one_le_pow₀ h2s
  have hfac := factorial_succ_rpow_le n s
  exact (hdiv.trans (add_le_add (le_mul_of_one_le_right (by positivity) h2pow)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity))
      hρ'.le))).trans_eq (by rw [pow_succ, mul_pow]; ring)
private theorem cauchyProduct_sub_eq {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]
    (a b : ℕ → 𝔸) (f g : ℂ → 𝔸) (ζ : ℂ) (N : ℕ) :
    f ζ * g ζ - ∑ k ∈ Finset.range N,
        cexp (k * ζ) • (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) =
      (f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n) * g ζ +
        ∑ n ∈ Finset.range N,
          (cexp (n * ζ) • a n) * (g ζ - ∑ m ∈ Finset.range (N - n), cexp (m * ζ) • b m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep : ∑ n ∈ Finset.range N, (cexp (n * ζ) • a n) *
          (g ζ - ∑ m ∈ Finset.range (N + 1 - n), cexp (m * ζ) • b m) =
        (∑ n ∈ Finset.range N, (cexp (n * ζ) • a n) *
          (g ζ - ∑ m ∈ Finset.range (N - n), cexp (m * ζ) • b m)) -
        ∑ n ∈ Finset.range N, cexp (N * ζ) • (a n * b (N - n)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hlt : n < N := Finset.mem_range.1 hn
      rw [show N + 1 - n = (N - n) + 1 by omega, Finset.sum_range_succ, sub_add_eq_sub_sub,
        mul_sub, smul_mul_smul_comm, ← Complex.exp_add,
        show (n : ℂ) * ζ + ((N - n : ℕ) : ℂ) * ζ = (N : ℂ) * ζ by
          rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hlt.le]]
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun n ↦ cexp (n * ζ) • a n),
      Finset.sum_range_succ (f := fun n ↦ (cexp (n * ζ) • a n) *
        (g ζ - ∑ m ∈ Finset.range (N + 1 - n), cexp (m * ζ) • b m)),
      hstep, Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.cast_zero, zero_mul,
      Complex.exp_zero, one_smul, Finset.sum_range_succ (f := fun i ↦ a i * b (N - i)),
      Nat.sub_self, smul_add, Finset.smul_sum, sub_add_eq_sub_sub, ih]
    simp only [sub_add_eq_sub_sub, sub_mul, mul_sub, smul_mul_assoc]; abel
private theorem cauchyProduct_tail_bound {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    {Ca Aa C₂ A₂ : ℝ} {a b : ℕ → 𝔸} {g : ℂ → 𝔸} {ζ : ℂ} (hCa : 0 ≤ Ca) (hAa : 1 ≤ Aa)
    (hC₂ : 0 ≤ C₂) (hA₂ : 1 ≤ A₂) (ha : ∀ n : ℕ, ‖a n‖ ≤ Ca * Aa ^ n * (n ! : ℝ) ^ s)
    (hg : ∀ m : ℕ, ‖g ζ - ∑ j ∈ Finset.range m, cexp (j * ζ) • b j‖ ≤
      C₂ * A₂ ^ m * (m ! : ℝ) ^ s * Real.exp ζ.re ^ m) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, (cexp (n * ζ) • a n) *
        (g ζ - ∑ m ∈ Finset.range (N - n), cexp (m * ζ) • b m)‖ ≤
      Ca * C₂ * (2 * (max Aa A₂ * 2 ^ |s|)) ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N := by
  set M := max Aa A₂; have : 0 ≤ M := zero_le_one.trans (hAa.trans (le_max_left _ _))
  have hsum : ∀ n ∈ Finset.range N, ‖(cexp (n * ζ) • a n) *
        (g ζ - ∑ m ∈ Finset.range (N - n), cexp (m * ζ) • b m)‖ ≤
      Ca * C₂ * (M * 2 ^ |s|) ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N := fun n hn ↦ by
    have hle : n ≤ N := (Finset.mem_range.1 hn).le
    have h1 : ‖cexp (n * ζ) • a n‖ ≤ Ca * Aa ^ n * (n ! : ℝ) ^ s * Real.exp ζ.re ^ n := by
      rw [norm_smul, Complex.norm_exp, mul_re, natCast_re, natCast_im, zero_mul, sub_zero,
        Real.exp_natCast_mul]
      exact (mul_le_mul_of_nonneg_left (ha n) (by positivity)).trans_eq (by ring)
    have hpow : Aa ^ n * A₂ ^ (N - n) ≤ M ^ N := by
      have : 0 ≤ Aa := zero_le_one.trans hAa; have : 0 ≤ A₂ := zero_le_one.trans hA₂
      calc Aa ^ n * A₂ ^ (N - n) ≤ M ^ n * M ^ (N - n) := by
            gcongr; · exact le_max_left _ _
            · exact le_max_right _ _
        _ = M ^ N := by rw [← pow_add, Nat.add_sub_of_le hle]
    have hre : Real.exp ζ.re ^ n * Real.exp ζ.re ^ (N - n) = Real.exp ζ.re ^ N := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hfac := Real.factorial_rpow_mul_factorial_rpow_le hle s
    exact ((((norm_mul_le _ _).trans (mul_le_mul h1 (hg (N - n)) (norm_nonneg _)
      (by positivity))).trans_eq (by rw [← hre]; ring)).trans (by gcongr :
        Ca * C₂ * (Aa ^ n * A₂ ^ (N - n)) * ((n ! : ℝ) ^ s * ((N - n)! : ℝ) ^ s) *
          Real.exp ζ.re ^ N ≤ Ca * C₂ * M ^ N * (((2 : ℝ) ^ |s|) ^ N * (N ! : ℝ) ^ s) *
            Real.exp ζ.re ^ N)).trans_eq (by rw [mul_pow]; ring)
  have hN2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast N.lt_two_pow_self.le
  exact (((norm_sum_le _ _).trans (by
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hsum)).trans
    (by gcongr : (N : ℝ) * (Ca * C₂ * (M * 2 ^ |s|) ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N) ≤
      (2 : ℝ) ^ N * (Ca * C₂ * (M * 2 ^ |s|) ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N))).trans_eq
    (by rw [mul_pow 2]; ring)
private theorem isGevreyAsymp_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    {a b : ℕ → 𝔸} {f g : ℂ → 𝔸} (hf : IsGevreyAsymp s a f α β ρ)
    (hg : IsGevreyAsymp s b g α β ρ) :
    IsGevreyAsymp s (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) (f * g) α β ρ := by
  refine isGevreyAsymp_iff.2 ⟨hf.differentiableOn.mul hg.differentiableOn,
    fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  rcases lt_or_ge β' α' with hbad | hαβ'
  · exact ⟨0, 1, fun _ _ _ him ↦ absurd (him.left.trans him.right) hbad.not_ge⟩
  obtain ⟨C₁, A₁, hC₁, hA₁, h₁⟩ := hf.exists_bound_nonneg hα hβ hρ' hρ
  obtain ⟨C₂, A₂, hC₂, hA₂, h₂⟩ := hg.exists_bound_nonneg hα hβ hρ' hρ
  set ζ₀ : ℂ := Real.log ρ' + α' * I
  obtain ⟨Ca, Aa, hCa, hAa, ha⟩ := isGevrey_of_bound_at hρ' hC₁ hA₁ (by simp [ζ₀])
    (fun N ↦ h₁ N ζ₀ (by simp [ζ₀]) (by simp [ζ₀, hαβ']))
  set B : ℝ := max A₁ (2 * (max Aa A₂ * 2 ^ |s|))
  refine ⟨C₁ * C₂ + Ca * C₂, B, fun N ζ hre him ↦ ?_⟩
  rw [Pi.mul_apply, cauchyProduct_sub_eq, Real.exp_natCast_mul]
  have : 0 ≤ A₁ := zero_le_one.trans hA₁
  have : 0 ≤ max Aa A₂ := zero_le_one.trans (hAa.trans (le_max_left _ _))
  have hg0 : ‖g ζ‖ ≤ C₂ := by simpa using h₂ 0 ζ hre him
  have ht1 : ‖(f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n) * g ζ‖ ≤
      C₁ * C₂ * B ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N :=
    calc _ ≤ C₁ * C₂ * A₁ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N :=
          ((norm_mul_le _ _).trans (mul_le_mul (h₁ N ζ hre him) hg0 (norm_nonneg _)
            (by positivity))).trans_eq (by ring)
      _ ≤ C₁ * C₂ * B ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N := by gcongr; exact le_max_left _ _
  have ht2 : ‖∑ n ∈ Finset.range N, (cexp (n * ζ) • a n) *
        (g ζ - ∑ m ∈ Finset.range (N - n), cexp (m * ζ) • b m)‖ ≤
      Ca * C₂ * B ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N :=
    (cauchyProduct_tail_bound hCa hAa hC₂ hA₂ ha (fun m ↦ h₂ m ζ hre him) N).trans (by
      gcongr; exact le_max_right _ _)
  exact (norm_add_le_of_le ht1 ht2).trans_eq (by ring)
private theorem deriv_rem_eq {ζ : ℂ} (hf : DifferentiableAt ℂ f ζ) (N : ℕ) :
    cexp (-ζ) • deriv (fun w ↦ f w - ∑ n ∈ Finset.range (N + 1), cexp (n * w) • a n) ζ =
      cexp (-ζ) • deriv f ζ - ∑ m ∈ Finset.range N, cexp (m * ζ) • ((m + 1) • a (m + 1)) := by
  have hsum_deriv : HasDerivAt (fun w ↦ ∑ n ∈ Finset.range (N + 1), cexp (n * w) • a n)
      (∑ n ∈ Finset.range (N + 1), ((n : ℂ) * cexp (n * ζ)) • a n) ζ :=
    HasDerivAt.fun_sum fun n _ ↦ by
      simpa only [mul_comm (n : ℂ)] using (by simpa using
        ((hasDerivAt_id ζ).const_mul (n : ℂ)).cexp :
          HasDerivAt (fun w ↦ cexp ((n : ℂ) * w)) (cexp ((n : ℂ) * ζ) * (n : ℂ)) ζ).smul_const (a n)
  rw [(hf.hasDerivAt.fun_sub hsum_deriv).deriv, smul_sub, Finset.sum_range_succ', Nat.cast_zero,
    zero_mul, zero_smul, add_zero, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_smul, ← mul_assoc, mul_comm (cexp (-ζ)), mul_assoc, ← Complex.exp_add,
    show -ζ + ((m + 1 : ℕ) : ℂ) * ζ = (m : ℂ) * ζ by push_cast; ring, mul_comm, ← smul_smul,
    ← Nat.cast_smul_eq_nsmul ℂ (m + 1)]
private theorem exists_widen_subsector {α' β' ρ' : ℝ} (hα : α < α') (hβ : β' < β)
    (hρ' : 0 < ρ') (hρ : ρ' < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ α < α' - δ ∧ β' + δ < β ∧ ρ' * Real.exp δ < ρ := by
  let d₁ := min ((α' - α) / 2) ((β - β') / 2); let d₂ := (Real.log ρ - Real.log ρ') / 2
  have := (min_le_left d₁ d₂).trans (min_le_left _ _)
  have := (min_le_left d₁ d₂).trans (min_le_right _ _)
  have : min d₁ d₂ ≤ (Real.log ρ - Real.log ρ') / 2 := min_le_right d₁ d₂
  refine ⟨min d₁ d₂, lt_min (lt_min (by linarith) (by linarith))
    (half_pos (sub_pos.2 (Real.log_lt_log hρ' hρ))), by linarith, by linarith, ?_⟩
  rw [← Real.log_lt_log_iff (by positivity) (hρ'.trans hρ),
    Real.log_mul hρ'.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith [Real.log_lt_log hρ' hρ]
private theorem mem_closedBall_subsector {α' β' ρ' δ : ℝ} {ζ w : ℂ} (hρ' : 0 < ρ')
    (hre : ζ.re ≤ Real.log ρ') (him : ζ.im ∈ Icc α' β') (hw : w ∈ Metric.closedBall ζ δ) :
    w.re ≤ ζ.re + δ ∧ w.re ≤ Real.log (ρ' * Real.exp δ) ∧ w.im ∈ Icc (α' - δ) (β' + δ) := by
  have hdist : ‖w - ζ‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hrew : w.re ≤ ζ.re + δ := by
    linarith [(Complex.re_le_norm (w - ζ)).trans hdist, Complex.sub_re w ζ]
  exact ⟨hrew, by rw [Real.log_mul hρ'.ne' (Real.exp_pos δ).ne', Real.log_exp]; linarith,
    by linarith [(Complex.im_le_norm (ζ - w)).trans (norm_sub_rev w ζ ▸ hdist),
      Complex.sub_im ζ w, him.left],
    by linarith [(Complex.im_le_norm (w - ζ)).trans hdist, Complex.sub_im w ζ, him.right]⟩
private theorem isGevreyAsymp_deriv [CompleteSpace E] (hf : IsGevreyAsymp s a f α β ρ) :
    IsGevreyAsymp s (fun n ↦ (n + 1) • a (n + 1)) (fun ζ ↦ cexp (-ζ) • deriv f ζ) α β ρ := by
  refine isGevreyAsymp_iff.2 ⟨(differentiableOn_id.neg.cexp).smul
    (hf.differentiableOn.deriv isOpen_logSector), fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  obtain ⟨δ, hδ, hα₁, hβ₁, hρ₁_lt⟩ := exists_widen_subsector hα hβ hρ' hρ
  have hρ₁_pos : 0 < ρ' * Real.exp δ := by positivity
  obtain ⟨C, A, hC, hA, hCA⟩ := hf.exists_bound_nonneg hα₁ hβ₁ hρ₁_pos hρ₁_lt
  have : 0 ≤ A := zero_le_one.trans hA
  refine ⟨C * A * Real.exp δ / δ, A * Real.exp δ * 2 ^ |s|, fun N ζ hre him ↦ ?_⟩
  have hball : Metric.closedBall ζ δ ⊆ logSector α β ρ := fun w hw ↦
    let ⟨_, hlog, hlo, hhi⟩ := mem_closedBall_subsector hρ' hre him hw
    mem_logSector.2 ⟨hlog.trans_lt (Real.log_lt_log hρ₁_pos hρ₁_lt), hα₁.trans_le hlo,
      hhi.trans_lt hβ₁⟩
  have hfζ := hf.differentiableOn.differentiableAt
    (isOpen_logSector.mem_nhds (hball (Metric.mem_closedBall_self hδ.le)))
  rw [← deriv_rem_eq hfζ N, norm_smul, Complex.norm_exp, neg_re, Real.exp_neg, Real.exp_natCast_mul]
  have hRdiff : DifferentiableOn ℂ (fun w ↦ f w - ∑ n ∈ Finset.range (N + 1), cexp (n * w) • a n)
      (Metric.closedBall ζ δ) := (hf.differentiableOn.mono hball).sub
    (DifferentiableOn.fun_sum fun n _ ↦ ((differentiableOn_id.const_mul (n : ℂ)).cexp).smul_const _)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    (hRdiff.diffContOnCl_ball Subset.rfl)
    (C := C * A ^ (N + 1) * ((N + 1)! : ℝ) ^ s * (Real.exp δ * Real.exp ζ.re) ^ (N + 1))
    fun w hw ↦ by
      obtain ⟨hrew, hlog, himw⟩ :=
        mem_closedBall_subsector hρ' hre him (Metric.sphere_subset_closedBall hw)
      have hex : Real.exp w.re ≤ Real.exp δ * Real.exp ζ.re := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      exact (hCA (N + 1) w hlog himw).trans (by gcongr)
  have hfac := factorial_succ_rpow_le N s; have hpos : Real.exp ζ.re ≠ 0 := (Real.exp_pos _).ne'
  exact (((mul_le_mul_of_nonneg_left hcauchy (by positivity)).trans_eq
    (by rw [pow_succ, pow_succ, mul_pow]; field_simp; ring)).trans (by gcongr :
      C * A * Real.exp δ / δ * (A * Real.exp δ) ^ N * ((N + 1)! : ℝ) ^ s * Real.exp ζ.re ^ N ≤
        C * A * Real.exp δ / δ * (A * Real.exp δ) ^ N * (((2 : ℝ) ^ |s|) ^ N * (N ! : ℝ) ^ s) *
          Real.exp ζ.re ^ N)).trans_eq (by rw [mul_pow]; ring)

end PrivateSectorHelpers

/-! ### Definitions -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {k α β θ : ℝ} {a : ℕ → E} {f : ℂ → E}

/-- `f` is a `k`-sum of `∑ aₙ xⁿ` on the closed `k`-wide arc `[α, β]` (`π / k ≤ β - α`): it is
Gevrey asymptotic of order `1 / k` to the series on a sector containing the arc (Loday-Richaud,
Definitions 5.1.2 and 5.1.6). -/
def IsKSumOn (k α β : ℝ) (a : ℕ → E) (f : ℂ → E) : Prop :=
  π / k ≤ β - α ∧
    ∃ α' β' ρ : ℝ, α' < α ∧ β < β' ∧ 0 < ρ ∧ IsGevreyAsymp (1 / k) a f α' β' ρ
/-- `∑ aₙ xⁿ` is `k`-summable on the closed arc `[α, β]`. -/
def IsKSummableOn (k α β : ℝ) (a : ℕ → E) : Prop := ∃ f : ℂ → E, IsKSumOn k α β a f
/-- `∑ aₙ xⁿ` is `k`-summable in the direction `θ` (Loday-Richaud, Definition 5.1.6). -/
def IsKSummable (k θ : ℝ) (a : ℕ → E) : Prop :=
  IsKSummableOn k (θ - π / (2 * k)) (θ + π / (2 * k)) a
/-- The coefficients of `∑ aₙ t^(r n)`, obtained by the ramification `x = t^r`. -/
def ramify {F : Type*} [Zero F] (r : ℕ) (a : ℕ → F) (m : ℕ) : F :=
  if r ∣ m then a (m / r) else 0
theorem isKSumOn_iff : IsKSumOn k α β a f ↔ π / k ≤ β - α ∧
    ∃ α' β' ρ : ℝ, α' < α ∧ β < β' ∧ 0 < ρ ∧ IsGevreyAsymp (1 / k) a f α' β' ρ := Iff.rfl
theorem isKSummableOn_iff : IsKSummableOn k α β a ↔ ∃ f : ℂ → E, IsKSumOn k α β a f := Iff.rfl
theorem isKSummable_iff :
    IsKSummable k θ a ↔ IsKSummableOn k (θ - π / (2 * k)) (θ + π / (2 * k)) a := Iff.rfl
theorem IsKSumOn.le_sub (h : IsKSumOn k α β a f) : π / k ≤ β - α := h.left
theorem IsKSumOn.le_of_nonneg (hk : 0 ≤ k) (h : IsKSumOn k α β a f) : α ≤ β := by
  linarith [h.le_sub, div_nonneg Real.pi_pos.le hk]
theorem IsKSumOn.isKSummableOn (h : IsKSumOn k α β a f) : IsKSummableOn k α β a := ⟨f, h⟩
@[simp] theorem ramify_zero_idx {F : Type*} [Zero F] (r : ℕ) (a : ℕ → F) :
    ramify r a 0 = a 0 := by simp [ramify]
theorem ramify_mul {F : Type*} [Zero F] {r : ℕ} (hr : 0 < r) (a : ℕ → F) (n : ℕ) :
    ramify r a (r * n) = a n := by simp [ramify, Nat.mul_div_cancel_left n hr]
theorem ramify_of_not_dvd {F : Type*} [Zero F] {r m : ℕ} (a : ℕ → F) (h : ¬ r ∣ m) :
    ramify r a m = 0 := by simp [ramify, h]
end Defs

/-! ### Restriction, congruence and uniqueness -/

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {k k₁ k₂ α β θ α₁ β₁ α₀ β₀ ρ₀ : ℝ} {a b : ℕ → E} {f g : ℂ → E}

private theorem isKSumOn_common_sector (hf : IsKSumOn k α β a f) (hg : IsKSumOn k α β b g) :
    π / k ≤ β - α ∧ ∃ α' β' ρ : ℝ, α' < α ∧ β < β' ∧ 0 < ρ ∧
      IsGevreyAsymp (1 / k) a f α' β' ρ ∧ IsGevreyAsymp (1 / k) b g α' β' ρ := by
  obtain ⟨harc, α₁, β₁, ρ₁, hα₁, hβ₁, hρ₁, hfa⟩ := hf
  obtain ⟨-, α₂, β₂, ρ₂, hα₂, hβ₂, hρ₂, hga⟩ := hg
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  exact ⟨harc, max α₁ α₂, min β₁ β₂, min ρ₁ ρ₂, max_lt hα₁ hα₂, lt_min hβ₁ hβ₂, hρ,
    isGevreyAsymp_mono_sector hfa (le_max_left α₁ α₂) (min_le_left β₁ β₂) hρ (min_le_left ρ₁ ρ₂),
    isGevreyAsymp_mono_sector hga (le_max_right α₁ α₂) (min_le_right β₁ β₂) hρ (min_le_right ρ₁ ρ₂)⟩

/-- A `k`-sum on `[α, β]` restricts to every `k`-wide closed subarc `[α₁, β₁]`. -/
theorem IsKSumOn.mono_arc (h : IsKSumOn k α β a f) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (harc : π / k ≤ β₁ - α₁) : IsKSumOn k α₁ β₁ a f :=
  let ⟨_, α', β', ρ, hα', hβ', hρ, hf⟩ := h
  ⟨harc, α', β', ρ, hα'.trans_le hα, hβ.trans_lt hβ', hρ, hf⟩
theorem IsKSummableOn.mono_arc (h : IsKSummableOn k α β a) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (harc : π / k ≤ β₁ - α₁) : IsKSummableOn k α₁ β₁ a :=
  let ⟨f, hf⟩ := h; ⟨f, hf.mono_arc hα hβ harc⟩
theorem IsKSummableOn.isKSummable (h : IsKSummableOn k α β a) (hα : α ≤ θ - π / (2 * k))
    (hβ : θ + π / (2 * k) ≤ β) : IsKSummable k θ a := h.mono_arc hα hβ (arc_width_dir k θ)

/-- Replacing a `k`-sum by a function agreeing with it on an open sector containing `[α, β]`
yields a `k`-sum of the same series on `[α, β]`. -/
theorem IsKSumOn.congr (hf : IsKSumOn k α β a f) (hα₀ : α₀ < α) (hβ₀ : β < β₀) (hρ₀ : 0 < ρ₀)
    (hfg : EqOn f g (logSector α₀ β₀ ρ₀)) : IsKSumOn k α β a g := by
  obtain ⟨harc, α', β', ρ, hα', hβ', hρ, hfa⟩ := hf; have hρm : 0 < min ρ ρ₀ := lt_min hρ hρ₀
  exact ⟨harc, max α' α₀, min β' β₀, min ρ ρ₀, max_lt hα' hα₀, lt_min hβ' hβ₀, hρm,
    isGevreyAsymp_congr
      (isGevreyAsymp_mono_sector hfa (le_max_left α' α₀) (min_le_left β' β₀) hρm (min_le_left ρ ρ₀))
      (hfg.mono (logSector_mono (le_max_right α' α₀) (min_le_right β' β₀) hρm (min_le_right ρ ρ₀)))⟩

/-- **Uniqueness of `k`-sums.** Any two `k`-sums of a series on `[α, β]` agree near `[α, β]`. -/
theorem IsKSumOn.eventuallyEq (hf : IsKSumOn k α β a f) (hg : IsKSumOn k α β a g) :
    ∃ α' β' ρ : ℝ, α' < α ∧ β < β' ∧ 0 < ρ ∧ EqOn f g (logSector α' β' ρ) := by
  obtain ⟨harc, α', β', ρ, hα', hβ', hρ, hfa, hga⟩ := isKSumOn_common_sector hf hg
  exact ⟨α', β', ρ, hα', hβ', hρ, isGevreyAsymp_unique (by linarith) hρ hfa hga⟩

/-- **Injectivity on sectorial germs.** If `α ≤ β` and two sums agree near `[α, β]`, their formal
series are equal, even across different levels. -/
theorem IsKSumOn.eq_coeff_of_eventuallyEq (hαβ : α ≤ β) (hf : IsKSumOn k₁ α β a f)
    (hg : IsKSumOn k₂ α β b g) (hα₀ : α₀ < α) (hβ₀ : β < β₀) (hρ₀ : 0 < ρ₀)
    (hfg : EqOn f g (logSector α₀ β₀ ρ₀)) : a = b := by
  obtain ⟨-, α₁, β₁, ρ₁, hα₁, hβ₁, hρ₁, hfa⟩ := hf; obtain ⟨-, α₂, β₂, ρ₂, hα₂, hβ₂, hρ₂, hga⟩ := hg
  set α' := max (max α₁ α₂) α₀; set β' := min (min β₁ β₂) β₀; set ρ := min (min ρ₁ ρ₂) ρ₀
  have hα' : α' < α := max_lt (max_lt hα₁ hα₂) hα₀; have hβ' : β < β' := lt_min (lt_min hβ₁ hβ₂) hβ₀
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) hρ₀
  have hf' := isGevreyAsymp_mono_sector hfa ((le_max_left α₁ α₂).trans (le_max_left _ α₀))
    ((min_le_left _ β₀).trans (min_le_left β₁ β₂)) hρ ((min_le_left _ ρ₀).trans (min_le_left ρ₁ ρ₂))
  have hg' := isGevreyAsymp_congr (isGevreyAsymp_mono_sector hga
    ((le_max_right α₁ α₂).trans (le_max_left _ α₀)) ((min_le_left _ β₀).trans (min_le_right β₁ β₂))
    hρ ((min_le_left _ ρ₀).trans (min_le_right ρ₁ ρ₂)))
    ((hfg.mono (logSector_mono (le_max_right _ α₀) (min_le_right _ β₀) hρ
      (min_le_right _ ρ₀))).symm)
  exact hf'.eq_coeff hg' (hα'.trans (hαβ.trans_lt hβ')) hρ
theorem IsKSumOn.eq_coeff (hαβ : α ≤ β) (hf : IsKSumOn k₁ α β a f) (hg : IsKSumOn k₂ α β b f) :
    a = b :=
  hf.eq_coeff_of_eventuallyEq hαβ hg (sub_one_lt α) (lt_add_one β) one_pos (eqOn_refl _ _)
end Uniqueness

/-! ### Gevrey growth and convergent series -/

section GevreyAndConvergent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {k α β θ : ℝ} {a : ℕ → E} {f : ℂ → E}

/-- A series with a `k`-sum on a nonempty closed arc `α ≤ β` is Gevrey of order `1 / k`. -/
theorem IsKSumOn.isGevrey (hαβ : α ≤ β) (h : IsKSumOn k α β a f) : IsGevrey (1 / k) a := by
  obtain ⟨-, α', β', ρ, hα', hβ', hρ, hf⟩ := h
  obtain ⟨C, A, hC, hA, hCA⟩ := hf.exists_bound_nonneg (by linarith : α' < (α' + β') / 2)
    (by linarith : (α' + β') / 2 < β') (half_pos hρ) (half_lt_self hρ)
  set ζ : ℂ := Real.log (ρ / 2) + ((α' + β') / 2 : ℝ) * I
  obtain ⟨Ca, Aa, -, -, hCa⟩ := isGevrey_of_bound_at (half_pos hρ) hC hA (by simp [ζ])
    (fun N ↦ hCA N ζ (by simp [ζ]) (by simp [ζ]))
  exact isGevrey_iff.2 ⟨Ca, Aa, hCa⟩
theorem IsKSummableOn.isGevrey (hαβ : α ≤ β) (h : IsKSummableOn k α β a) : IsGevrey (1 / k) a :=
  let ⟨_, hf⟩ := h; hf.isGevrey hαβ
theorem IsKSummable.isGevrey (hk : 0 ≤ k) (h : IsKSummable k θ a) : IsGevrey (1 / k) a :=
  let ⟨_, hf⟩ := h; hf.isGevrey (hf.le_of_nonneg hk)

private theorem isGevreyAsymp_zero_tsum [CompleteSpace E] {C A α' β' : ℝ} (hC : 0 ≤ C)
    (hA : 1 ≤ A) (ha : ∀ n : ℕ, ‖a n‖ ≤ C * A ^ n) :
    IsGevreyAsymp 0 a (fun ζ ↦ ∑' n : ℕ, cexp (n * ζ) • a n) α' β' (2 * A)⁻¹ := by
  have hApos : 0 < A := zero_lt_one.trans_le hA; set ρ : ℝ := (2 * A)⁻¹
  have hρ : 0 < ρ := by positivity
  have hterm : ∀ (n : ℕ) (ζ : ℂ), ‖cexp (n * ζ) • a n‖ ≤ C * (A * Real.exp ζ.re) ^ n := fun n ζ ↦ by
    rw [norm_smul, Complex.norm_exp, mul_re, natCast_re, natCast_im, zero_mul, sub_zero,
      Real.exp_natCast_mul, mul_pow]
    exact (mul_le_mul_of_nonneg_left (ha n) (by positivity)).trans_eq (by ring)
  have hhalf : ∀ ζ : ℂ, ζ.re ≤ Real.log ρ → A * Real.exp ζ.re ≤ (2 : ℝ)⁻¹ := fun ζ hre ↦
    (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 hre).trans_eq (Real.exp_log hρ))
      hApos.le).trans_eq (by dsimp [ρ]; field_simp)
  have hsum_half : Summable (fun n : ℕ ↦ C * ((2 : ℝ)⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left C
  have hdiff : DifferentiableOn ℂ (fun ζ ↦ ∑' n : ℕ, cexp (n * ζ) • a n) (logSector α' β' ρ) :=
    differentiableOn_tsum_of_summable_norm hsum_half
      (fun n ↦ ((differentiableOn_id.const_mul (n : ℂ)).cexp).smul_const (a n)) isOpen_logSector
      fun n ζ hζ ↦ (hterm n ζ).trans (by have := hhalf ζ (mem_logSector.1 hζ).left.le; gcongr)
  refine isGevreyAsymp_iff.2 ⟨hdiff, fun _ _ ρ' _ _ hρ' hρ'' ↦ ⟨2 * C, A, fun N ζ hre _ ↦ ?_⟩⟩
  have hle_half := hhalf ζ (hre.trans (Real.log_le_log hρ' hρ''.le))
  have hnorm : Summable (fun n : ℕ ↦ ‖cexp (n * ζ) • a n‖) :=
    hsum_half.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ (hterm n ζ).trans (by gcongr)
  rw [← hnorm.of_norm.sum_add_tsum_nat_add N, add_sub_cancel_left, Real.rpow_zero, mul_one,
    Real.exp_natCast_mul]
  have htail : Summable (fun m : ℕ ↦ C * (A * Real.exp ζ.re) ^ N * ((2 : ℝ)⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  exact ((norm_tsum_le_tsum_norm (hnorm.comp_injective (add_left_injective N))).trans
    ((hnorm.comp_injective (add_left_injective N)).tsum_le_tsum (fun m ↦
      ((hterm (m + N) ζ).trans_eq (by rw [pow_add]; ring)).trans (by gcongr :
        C * (A * Real.exp ζ.re) ^ N * (A * Real.exp ζ.re) ^ m ≤ _)) htail)).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num), mul_pow]; ring)

/-- Every convergent power series (`IsGevrey 0`) in a complete space is `k`-summable on every
`k`-wide arc `[α, β]` for `0 ≤ k`, with `k`-sum `ζ ↦ ∑' n, cexp (n * ζ) • a n`. -/
theorem IsGevrey.isKSumOn [CompleteSpace E] (hk : 0 ≤ k) (harc : π / k ≤ β - α)
    (ha : IsGevrey 0 a) : IsKSumOn k α β a (fun ζ ↦ ∑' n : ℕ, cexp (n * ζ) • a n) := by
  obtain ⟨C, A, hC, hA, ha⟩ := ha.exists_nonneg_one_le
  simp only [Real.rpow_zero, mul_one] at ha; have : 0 < A := zero_lt_one.trans_le hA
  exact ⟨harc, α - 1, β + 1, (2 * A)⁻¹, sub_one_lt α, lt_add_one β, by positivity,
    isGevreyAsymp_mono_order (isGevreyAsymp_zero_tsum hC hA ha) (one_div_nonneg.2 hk)⟩

theorem IsGevrey.isKSummableOn [CompleteSpace E] (hk : 0 ≤ k) (harc : π / k ≤ β - α)
    (ha : IsGevrey 0 a) : IsKSummableOn k α β a := (ha.isKSumOn hk harc).isKSummableOn
theorem IsGevrey.isKSummable [CompleteSpace E] (hk : 0 ≤ k) (ha : IsGevrey 0 a) :
    IsKSummable k θ a := ha.isKSummableOn hk (arc_width_dir k θ)
end GevreyAndConvergent

/-! ### Differential algebra of `k`-summable series -/

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {k α β θ : ℝ} {a b : ℕ → E} {f g : ℂ → E}

/-- The zero function is a `k`-sum of the zero series on every `k`-wide arc. -/
theorem isKSumOn_zero (harc : π / k ≤ β - α) : IsKSumOn k α β (0 : ℕ → E) (0 : ℂ → E) :=
  ⟨harc, α - 1, β + 1, 1, sub_one_lt α, lt_add_one β, one_pos, isGevreyAsymp_zero⟩
theorem isKSummableOn_zero (harc : π / k ≤ β - α) : IsKSummableOn k α β (0 : ℕ → E) :=
  (isKSumOn_zero harc).isKSummableOn
theorem isKSummable_zero : IsKSummable k θ (0 : ℕ → E) := isKSummableOn_zero (arc_width_dir k θ)

/-- A constant function `c` is a `k`-sum of the constant series on every `k`-wide arc. -/
theorem isKSumOn_single_zero (c : E) (harc : π / k ≤ β - α) :
    IsKSumOn k α β (fun n ↦ if n = 0 then c else 0) (fun _ ↦ c) := by
  refine ⟨harc, α - 1, β + 1, 1, sub_one_lt α, lt_add_one β, one_pos,
    isGevreyAsymp_iff.2 ⟨differentiableOn_const c, fun _ _ _ _ _ _ _ ↦ ⟨‖c‖, 1, fun N ζ _ _ ↦ ?_⟩⟩⟩
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, smul_zero, Finset.sum_const_zero, zero_add,
      Nat.cast_zero, zero_mul, Complex.exp_zero, one_smul, sub_self, norm_zero]; positivity

theorem isKSummableOn_single_zero (c : E) (harc : π / k ≤ β - α) :
    IsKSummableOn k α β (fun n ↦ if n = 0 then c else 0) :=
  (isKSumOn_single_zero c harc).isKSummableOn
theorem IsKSumOn.neg (hf : IsKSumOn k α β a f) : IsKSumOn k α β (-a) (-f) :=
  let ⟨harc, α', β', ρ, hα', hβ', hρ, hfa⟩ := hf
  ⟨harc, α', β', ρ, hα', hβ', hρ, isGevreyAsymp_neg hfa⟩
theorem IsKSummableOn.neg (ha : IsKSummableOn k α β a) : IsKSummableOn k α β (-a) :=
  let ⟨_, hf⟩ := ha; hf.neg.isKSummableOn
theorem IsKSummable.neg (ha : IsKSummable k θ a) : IsKSummable k θ (-a) := IsKSummableOn.neg ha
theorem IsKSumOn.add (hf : IsKSumOn k α β a f) (hg : IsKSumOn k α β b g) :
    IsKSumOn k α β (a + b) (f + g) :=
  let ⟨harc, α', β', ρ, hα', hβ', hρ, hfa, hga⟩ := isKSumOn_common_sector hf hg
  ⟨harc, α', β', ρ, hα', hβ', hρ, isGevreyAsymp_add hfa hga⟩
theorem IsKSummableOn.add (ha : IsKSummableOn k α β a) (hb : IsKSummableOn k α β b) :
    IsKSummableOn k α β (a + b) := let ⟨_, hf⟩ := ha; let ⟨_, hg⟩ := hb; (hf.add hg).isKSummableOn
theorem IsKSummable.add (ha : IsKSummable k θ a) (hb : IsKSummable k θ b) :
    IsKSummable k θ (a + b) := IsKSummableOn.add ha hb
theorem IsKSumOn.sub (hf : IsKSumOn k α β a f) (hg : IsKSumOn k α β b g) :
    IsKSumOn k α β (a - b) (f - g) := by simpa only [sub_eq_add_neg] using hf.add hg.neg
theorem IsKSummableOn.sub (ha : IsKSummableOn k α β a) (hb : IsKSummableOn k α β b) :
    IsKSummableOn k α β (a - b) := let ⟨_, hf⟩ := ha; let ⟨_, hg⟩ := hb; (hf.sub hg).isKSummableOn
theorem IsKSummable.sub (ha : IsKSummable k θ a) (hb : IsKSummable k θ b) :
    IsKSummable k θ (a - b) := IsKSummableOn.sub ha hb
theorem IsKSumOn.const_smul (c : ℂ) (hf : IsKSumOn k α β a f) : IsKSumOn k α β (c • a) (c • f) :=
  let ⟨harc, α', β', ρ, hα', hβ', hρ, hfa⟩ := hf
  ⟨harc, α', β', ρ, hα', hβ', hρ, isGevreyAsymp_const_smul c hfa⟩
theorem IsKSummableOn.const_smul (c : ℂ) (ha : IsKSummableOn k α β a) :
    IsKSummableOn k α β (c • a) := let ⟨_, hf⟩ := ha; (hf.const_smul c).isKSummableOn
theorem IsKSummable.const_smul (c : ℂ) (ha : IsKSummable k θ a) : IsKSummable k θ (c • a) :=
  IsKSummableOn.const_smul c ha

/-- **Differentiation of `k`-sums** (Loday-Richaud, Proposition 5.1.10). In a complete space,
`d/dx = exp (-ζ) d/dζ` sends a `k`-sum of `a` to a `k`-sum of `(n + 1) • a (n + 1)`. -/
theorem IsKSumOn.exp_neg_smul_deriv [CompleteSpace E] (hf : IsKSumOn k α β a f) :
    IsKSumOn k α β (fun n ↦ (n + 1) • a (n + 1)) (fun ζ ↦ cexp (-ζ) • deriv f ζ) :=
  let ⟨harc, α', β', ρ, hα', hβ', hρ, hfa⟩ := hf
  ⟨harc, α', β', ρ, hα', hβ', hρ, isGevreyAsymp_deriv hfa⟩
theorem IsKSummableOn.succ_nsmul_succ [CompleteSpace E] (ha : IsKSummableOn k α β a) :
    IsKSummableOn k α β (fun n ↦ (n + 1) • a (n + 1)) :=
  let ⟨_, hf⟩ := ha; hf.exp_neg_smul_deriv.isKSummableOn
theorem IsKSummable.succ_nsmul_succ [CompleteSpace E] (ha : IsKSummable k θ a) :
    IsKSummable k θ (fun n ↦ (n + 1) • a (n + 1)) := IsKSummableOn.succ_nsmul_succ ha
/-- Complex-valued form of `IsKSumOn.exp_neg_smul_deriv`. -/
theorem IsKSumOn.exp_neg_mul_deriv {a : ℕ → ℂ} {f : ℂ → ℂ} (hf : IsKSumOn k α β a f) :
    IsKSumOn k α β (fun n ↦ ((n : ℂ) + 1) * a (n + 1)) (fun ζ ↦ cexp (-ζ) * deriv f ζ) := by
  simpa only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul] using hf.exp_neg_smul_deriv
theorem IsKSummableOn.exp_neg_mul_deriv {a : ℕ → ℂ} (ha : IsKSummableOn k α β a) :
    IsKSummableOn k α β (fun n ↦ ((n : ℂ) + 1) * a (n + 1)) :=
  let ⟨_, hf⟩ := ha; hf.exp_neg_mul_deriv.isKSummableOn
theorem IsKSummable.exp_neg_mul_deriv {a : ℕ → ℂ} (ha : IsKSummable k θ a) :
    IsKSummable k θ (fun n ↦ ((n : ℂ) + 1) * a (n + 1)) := IsKSummableOn.exp_neg_mul_deriv ha
section NormedAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {a b : ℕ → 𝔸} {f g : ℂ → 𝔸}
theorem isKSumOn_one (harc : π / k ≤ β - α) :
    IsKSumOn k α β (fun n ↦ if n = 0 then (1 : 𝔸) else 0) (1 : ℂ → 𝔸) :=
  isKSumOn_single_zero (1 : 𝔸) harc
theorem isKSummableOn_one (harc : π / k ≤ β - α) :
    IsKSummableOn k α β (fun n ↦ if n = 0 then (1 : 𝔸) else 0) := (isKSumOn_one harc).isKSummableOn
theorem isKSummable_one : IsKSummable k θ (fun n ↦ if n = 0 then (1 : 𝔸) else 0) :=
  isKSummableOn_one (arc_width_dir k θ)
/-- **Products of `k`-sums** (Loday-Richaud, Proposition 5.1.10). In a normed `ℂ`-algebra, the
pointwise product of `k`-sums of `a` and `b` on `[α, β]` is a `k`-sum of their Cauchy product. -/
theorem IsKSumOn.mul (hf : IsKSumOn k α β a f) (hg : IsKSumOn k α β b g) :
    IsKSumOn k α β (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) (f * g) :=
  let ⟨harc, α', β', ρ, hα', hβ', hρ, hfa, hga⟩ := isKSumOn_common_sector hf hg
  ⟨harc, α', β', ρ, hα', hβ', hρ, isGevreyAsymp_mul hfa hga⟩
theorem IsKSummableOn.mul (ha : IsKSummableOn k α β a) (hb : IsKSummableOn k α β b) :
    IsKSummableOn k α β (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) :=
  let ⟨_, hf⟩ := ha; let ⟨_, hg⟩ := hb; (hf.mul hg).isKSummableOn
theorem IsKSummable.mul (ha : IsKSummable k θ a) (hb : IsKSummable k θ b) :
    IsKSummable k θ (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) :=
  IsKSummableOn.mul ha hb
end NormedAlgebra
end Algebra

/-! ### Ramification -/

section Ramification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {k α β θ : ℝ} {a : ℕ → E} {f g : ℂ → E}

private theorem ceil_div_le_self {r : ℕ} (hr : 0 < r) (M : ℕ) : (M + r - 1) / r ≤ M := by
  cases M with
  | zero => simp [Nat.div_eq_of_lt (by omega : r - 1 < r)]
  | succ m => rw [show m + 1 + r - 1 = m + r by omega]; exact Nat.div_le_of_le_mul (by nlinarith)
private theorem le_mul_ceil_div {r : ℕ} (hr : 0 < r) (M : ℕ) : M ≤ r * ((M + r - 1) / r) := by
  cases M with
  | zero => exact Nat.zero_le _
  | succ m =>
    rw [show m + 1 + r - 1 = m + r by omega]
    have hlt := Nat.lt_mul_div_succ (m + r) hr; rw [Nat.mul_succ] at hlt; omega
private theorem factorial_pow_le_mul_factorial (r n : ℕ) : n ! ^ r ≤ (r * n)! := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ ih).trans
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _))
private theorem mul_factorial_le_pow_mul_factorial_pow (r n : ℕ) :
    (r * n)! ≤ (r ^ r) ^ n * n ! ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ j ≤ r, (r * n + j)! ≤ (r * (n + 1)) ^ j * (r * n)! := fun j hj ↦ by
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [Nat.add_succ, Nat.factorial_succ, pow_succ', mul_assoc]
        exact Nat.mul_le_mul (by nlinarith) (ihj (Nat.le_of_succ_le hj))
    rw [Nat.mul_succ]
    exact ((hstep r le_rfl).trans (Nat.mul_le_mul_left _ ih)).trans_eq
      (by rw [Nat.factorial_succ, mul_pow, mul_pow, pow_succ]; ring)
private theorem ceil_div_factorial_pow_le {r : ℕ} (hr : 0 < r) (M : ℕ) :
    ((M + r - 1) / r)! ^ r ≤ (2 ^ r) ^ M * M ! := by
  cases M with
  | zero => simp [Nat.div_eq_of_lt (by omega : r - 1 < r)]
  | succ m =>
    set N := (m + 1 + r - 1) / r; have hNM : N ≤ m + 1 := ceil_div_le_self hr (m + 1)
    have hNpos : 1 ≤ N := Nat.div_pos (by omega) hr
    have hrN : r * (N - 1) ≤ m + 1 := by
      have : r * N ≤ m + 1 + r - 1 := Nat.mul_div_le _ _
      have : r * (N - 1) + r = r * N := by rw [← Nat.mul_succ]; congr 1; omega
      omega
    have h1 : N ! ^ r = N ^ r * (N - 1)! ^ r := by
      rw [← mul_pow, ← Nat.mul_factorial_pred (by omega : N ≠ 0)]
    have h2 := (factorial_pow_le_mul_factorial r (N - 1)).trans (Nat.factorial_le hrN)
    have h3 : N ^ r ≤ (2 ^ r) ^ (m + 1) :=
      (Nat.pow_le_pow_left (hNM.trans (m + 1).lt_two_pow_self.le) r).trans_eq
        (by rw [← pow_mul, ← pow_mul, mul_comm])
    exact h1 ▸ Nat.mul_le_mul h3 h2
private theorem rpow_pow_div {x : ℝ} (hx : 0 < x) {r : ℕ} (hr : 0 < r) (k : ℝ) :
    (x ^ r) ^ (1 / (r * k)) = x ^ (1 / k) := by
  have : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; field_simp
private theorem rpow_pow_pow_div {x : ℝ} (hx : 0 < x) {r : ℕ} (hr : 0 < r) (M : ℕ) (k : ℝ) :
    ((x ^ r) ^ M) ^ (1 / (r * k)) = (x ^ (1 / k)) ^ M := by
  have : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hx.le]; congr 1; push_cast; field_simp
private theorem factorial_ceil_div_rpow_le {r : ℕ} (hr : 0 < r) (k : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ M : ℕ,
      (((M + r - 1) / r)! : ℝ) ^ (1 / k) ≤ B ^ M * (M ! : ℝ) ^ (1 / (r * k)) := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · refine ⟨(r : ℝ) ^ (-(1 / k)),
      Real.one_le_rpow (by exact_mod_cast hr) (neg_nonneg.2 (one_div_nonpos.2 hk.le)), fun M ↦ ?_⟩
    set N := (M + r - 1) / r
    have hnat : (M ! : ℝ) ≤ ((r : ℝ) ^ r) ^ M * ((N ! : ℝ) ^ r) := by
      have h3 := Nat.pow_le_pow_right (Nat.pow_pos hr : 0 < r ^ r) (ceil_div_le_self hr M)
      exact_mod_cast (Nat.factorial_le (le_mul_ceil_div hr M)).trans
        ((mul_factorial_le_pow_mul_factorial_pow r N).trans (Nat.mul_le_mul_right _ h3))
    have hdiv : (M ! : ℝ) / ((r : ℝ) ^ r) ^ M ≤ (N ! : ℝ) ^ r :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hdiv
      (one_div_neg.2 (mul_neg_of_pos_of_neg hrR hk)).le
    rw [rpow_pow_div (by positivity) hr k, Real.div_rpow (by positivity) (by positivity),
      rpow_pow_pow_div hrR hr M k] at hrpow
    rwa [Real.rpow_neg hrR.le, inv_pow, ← div_eq_inv_mul]
  · exact ⟨1, le_rfl, fun _ ↦ by simp⟩
  · refine ⟨(2 : ℝ) ^ (1 / k), Real.one_le_rpow (by norm_num) (one_div_nonneg.2 hk.le), fun M ↦ ?_⟩
    have hnat : ((((M + r - 1) / r)! : ℝ)) ^ r ≤ ((2 : ℝ) ^ r) ^ M * (M ! : ℝ) := by
      exact_mod_cast ceil_div_factorial_pow_le hr M
    have hrpow := Real.rpow_le_rpow (by positivity) hnat (one_div_pos.2 (mul_pos hrR hk)).le
    rwa [rpow_pow_div (by positivity) hr k, Real.mul_rpow (by positivity) (by positivity),
      rpow_pow_pow_div (by norm_num) hr M k] at hrpow
private theorem factorial_mul_rpow_le {r : ℕ} (hr : 0 < r) (k : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ,
      ((r * N)! : ℝ) ^ (1 / (r * k)) ≤ B ^ N * (N ! : ℝ) ^ (1 / k) := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · refine ⟨1, le_rfl, fun N ↦ ?_⟩; rw [one_pow, one_mul]
    have hnat : (N ! : ℝ) ^ r ≤ ((r * N)! : ℝ) := by
      exact_mod_cast factorial_pow_le_mul_factorial r N
    have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hnat
      (one_div_neg.2 (mul_neg_of_pos_of_neg hrR hk)).le
    rwa [rpow_pow_div (by positivity) hr k] at hrpow
  · exact ⟨1, le_rfl, fun _ ↦ by simp⟩
  · refine ⟨(r : ℝ) ^ (1 / k), Real.one_le_rpow (by exact_mod_cast hr) (one_div_nonneg.2 hk.le),
      fun N ↦ ?_⟩
    have hnat : ((r * N)! : ℝ) ≤ ((r : ℝ) ^ r) ^ N * (N ! : ℝ) ^ r := by
      exact_mod_cast mul_factorial_le_pow_mul_factorial_pow r N
    have hrpow := Real.rpow_le_rpow (by positivity) hnat (one_div_pos.2 (mul_pos hrR hk)).le
    rwa [Real.mul_rpow (by positivity) (by positivity), rpow_pow_div (by positivity) hr k,
      rpow_pow_pow_div hrR hr N k] at hrpow
private theorem sum_range_ramify {r : ℕ} (hr : 0 < r) (a : ℕ → E) (ζ : ℂ) (M : ℕ) :
    ∑ m ∈ Finset.range M, cexp (m * ζ) • ramify r a m =
      ∑ n ∈ Finset.range ((M + r - 1) / r), cexp (n * ((r : ℂ) * ζ)) • a n := by
  rw [← Finset.sum_filter_of_ne (p := (r ∣ ·)) fun m _ hm ↦ by
    by_contra h; exact hm (by simp [ramify_of_not_dvd a h])]
  refine (Finset.sum_nbij (fun n ↦ r * n) (fun n hn ↦ ?_)
    (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hr h) (fun m hm ↦ ?_)
    (fun n _ ↦ by rw [ramify_mul hr, Nat.cast_mul, mul_assoc, mul_left_comm (r : ℂ)])).symm
  · simp only [Finset.mem_filter, Finset.mem_range, dvd_mul_right, and_true] at hn ⊢
    have h1 := (Nat.le_div_iff_mul_le hr).1 (Nat.succ_le_of_lt hn)
    rw [Nat.succ_mul, mul_comm] at h1; omega
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨q, rfl⟩ := hm.right
    exact ⟨q, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_of_succ_le
      ((Nat.le_div_iff_mul_le hr).2 (by rw [Nat.succ_mul, mul_comm]; omega)))), rfl⟩

private theorem isGevreyAsymp_ramify {r : ℕ} (hr : 0 < r) {α' β' ρ : ℝ} (hρ : 0 < ρ)
    (hf : IsGevreyAsymp (1 / k) a f α' β' ρ) :
    IsGevreyAsymp (1 / (r * k)) (ramify r a) (fun ζ ↦ f ((r : ℂ) * ζ))
      (α' / r) (β' / r) (ρ ^ (1 / (r : ℝ))) := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hre_m : ∀ ζ : ℂ, ((r : ℂ) * ζ).re = r * ζ.re := fun ζ ↦ by
    rw [← Complex.ofReal_natCast, re_ofReal_mul]
  have him_m : ∀ ζ : ℂ, ((r : ℂ) * ζ).im = r * ζ.im := fun ζ ↦ by
    rw [← Complex.ofReal_natCast, im_ofReal_mul]
  have hmaps : MapsTo (fun ζ : ℂ ↦ (r : ℂ) * ζ)
      (logSector (α' / r) (β' / r) (ρ ^ (1 / (r : ℝ)))) (logSector α' β' ρ) := fun ζ hζ ↦ by
    obtain ⟨hre, hlo, hhi⟩ := mem_logSector.1 hζ; rw [Real.log_rpow hρ] at hre
    rw [mem_logSector, hre_m, him_m]
    exact ⟨by have := mul_lt_mul_of_pos_left hre hrR; field_simp at this; linarith,
      (div_lt_iff₀' hrR).1 hlo, (lt_div_iff₀' hrR).1 hhi⟩
  refine isGevreyAsymp_iff.2 ⟨hf.differentiableOn.comp (differentiableOn_id.const_mul _) hmaps,
    fun α'' β'' ρ'' hα'' hβ'' hρ'' hρ''_lt ↦ ?_⟩
  have hρr : ρ'' ^ r < ρ := (pow_lt_pow_left₀ hρ''_lt hρ''.le hr.ne').trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, one_div_mul_cancel hrR.ne', Real.rpow_one])
  obtain ⟨C, A, hC, hA, hCA⟩ := hf.exists_bound_nonneg ((div_lt_iff₀' hrR).1 hα'')
    ((lt_div_iff₀' hrR).1 hβ'') (pow_pos hρ'' r) hρr
  obtain ⟨B, hB, hfac⟩ := factorial_ceil_div_rpow_le hr k
  refine ⟨C * max ρ'' 1 ^ r, A * B, fun M ζ hre him ↦ ?_⟩
  rw [sum_range_ramify hr, Real.exp_natCast_mul]; set N := (M + r - 1) / r
  have hexp_split : Real.exp ((r : ℂ) * ζ).re ^ N ≤ max ρ'' 1 ^ r * Real.exp ζ.re ^ M := by
    have hrNM : r * N - M ≤ r := by have : r * N ≤ M + r - 1 := Nat.mul_div_le _ _; omega
    rw [hre_m, Real.exp_natCast_mul, ← pow_mul, ← Nat.sub_add_cancel (le_mul_ceil_div hr M),
      pow_add]
    have := (pow_le_pow_left₀ (Real.exp_pos _).le
      (((Real.exp_le_exp.2 hre).trans_eq (Real.exp_log hρ'')).trans (le_max_left _ _))
      (r * N - M)).trans (pow_le_pow_right₀ (le_max_right _ _) hrNM); gcongr
  have hAN := pow_le_pow_right₀ hA (ceil_div_le_self hr M)
  have : 0 ≤ A := zero_le_one.trans hA; have : 0 ≤ B := zero_le_one.trans hB
  exact (hCA N ((r : ℂ) * ζ)
    (by rw [hre_m, Real.log_pow]; exact mul_le_mul_of_nonneg_left hre hrR.le)
    (by rw [him_m]; exact ⟨mul_le_mul_of_nonneg_left him.left hrR.le,
      mul_le_mul_of_nonneg_left him.right hrR.le⟩)).trans ((by have := hfac M; gcongr :
    C * A ^ N * (N ! : ℝ) ^ (1 / k) * Real.exp ((r : ℂ) * ζ).re ^ N ≤
      C * A ^ M * (B ^ M * (M ! : ℝ) ^ (1 / (r * k))) *
        (max ρ'' 1 ^ r * Real.exp ζ.re ^ M)).trans_eq (by rw [mul_pow]; ring))
private theorem isGevreyAsymp_of_ramify {r : ℕ} (hr : 0 < r) {α' β' ρ : ℝ} (hρ : 0 < ρ)
    (hg : IsGevreyAsymp (1 / (r * k)) (ramify r a) g α' β' ρ) :
    IsGevreyAsymp (1 / k) a (fun ζ ↦ g (ζ / (r : ℂ))) (r * α') (r * β') (ρ ^ r) := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr; have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hre_d : ∀ ζ : ℂ, (ζ / (r : ℂ)).re = ζ.re / r := fun ζ ↦ by
    rw [← Complex.ofReal_natCast, div_ofReal_re]
  have him_d : ∀ ζ : ℂ, (ζ / (r : ℂ)).im = ζ.im / r := fun ζ ↦ by
    rw [← Complex.ofReal_natCast, div_ofReal_im]
  have hmaps : MapsTo (fun ζ : ℂ ↦ ζ / (r : ℂ)) (logSector (r * α') (r * β') (ρ ^ r))
      (logSector α' β' ρ) := fun ζ hζ ↦ by
    obtain ⟨hre, hlo, hhi⟩ := mem_logSector.1 hζ; rw [Real.log_pow] at hre
    rw [mem_logSector]; dsimp only; rw [hre_d, him_d]
    exact ⟨(div_lt_iff₀' hrR).2 hre, (lt_div_iff₀' hrR).2 hlo, (div_lt_iff₀' hrR).2 hhi⟩
  refine isGevreyAsymp_iff.2 ⟨hg.differentiableOn.comp (differentiableOn_id.div_const _) hmaps,
    fun α'' β'' ρ'' hα'' hβ'' hρ'' hρ''_lt ↦ ?_⟩
  have hρ1 : ρ'' ^ (1 / (r : ℝ)) < ρ := (Real.rpow_lt_rpow hρ''.le hρ''_lt (by positivity)).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, mul_one_div_cancel hrR.ne', Real.rpow_one])
  obtain ⟨C, A, hC, hA, hCA⟩ := hg.exists_bound_nonneg ((lt_div_iff₀' hrR).2 hα'')
    ((div_lt_iff₀' hrR).2 hβ'') (Real.rpow_pos_of_pos hρ'' _) hρ1
  obtain ⟨B, -, hfac⟩ := factorial_mul_rpow_le hr k
  refine ⟨C, A ^ r * B, fun N ζ hre him ↦ ?_⟩
  rw [show ∑ n ∈ Finset.range N, cexp (n * ζ) • a n =
      ∑ m ∈ Finset.range (r * N), cexp (m * (ζ / (r : ℂ))) • ramify r a m by
    rw [sum_range_ramify hr, mul_div_cancel₀ _ hrC, show (r * N + r - 1) / r = N by
      rw [show r * N + r - 1 = r * N + (r - 1) by omega, Nat.mul_add_div hr,
        Nat.div_eq_of_lt (by omega), add_zero]]]
  have hexp : Real.exp (ζ / (r : ℂ)).re ^ (r * N) = Real.exp (N * ζ.re) := by
    rw [hre_d, ← Real.exp_natCast_mul, Nat.cast_mul]; congr 1; field_simp
  have : 0 ≤ A := zero_le_one.trans hA
  exact (hCA (r * N) (ζ / (r : ℂ))
    (by rw [hre_d, Real.log_rpow hρ'', one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hre hrR.le)
    (by rw [him_d]; exact ⟨div_le_div_of_nonneg_right him.left hrR.le,
      div_le_div_of_nonneg_right him.right hrR.le⟩)).trans ((by
    rw [pow_mul, hexp]; have := hfac N; gcongr :
      C * A ^ (r * N) * ((r * N)! : ℝ) ^ (1 / (r * k)) * Real.exp (ζ / (r : ℂ)).re ^ (r * N) ≤
        C * (A ^ r) ^ N * (B ^ N * (N ! : ℝ) ^ (1 / k)) * Real.exp (N * ζ.re)).trans_eq
    (by rw [mul_pow]; ring))

/-- Ramification `x = t^r` sends a `k`-sum `f` of `a` on `[α, β]` to an `(r * k)`-sum
`ζ ↦ f (r * ζ)` of `ramify r a` on `[α / r, β / r]` (Loday-Richaud, Proposition 5.1.11). -/
theorem IsKSumOn.ramify {r : ℕ} (hr : 0 < r) (hf : IsKSumOn k α β a f) :
    IsKSumOn (r * k) (α / r) (β / r) (TauCeti.ramify r a) (fun ζ ↦ f ((r : ℂ) * ζ)) := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr
  obtain ⟨harc, α', β', ρ, hα', hβ', hρ, hfa⟩ := hf
  exact ⟨by rw [mul_comm (r : ℝ) k, ← div_div, ← sub_div]
            exact div_le_div_of_nonneg_right harc hrR.le,
    α' / r, β' / r, ρ ^ (1 / (r : ℝ)), div_lt_div_of_pos_right hα' hrR,
    div_lt_div_of_pos_right hβ' hrR, Real.rpow_pos_of_pos hρ _, isGevreyAsymp_ramify hr hρ hfa⟩
/-- Inverse of ramification: an `(r * k)`-sum `g` of `ramify r a` on `[α / r, β / r]` induces a
`k`-sum `ζ ↦ g (ζ / r)` of `a` on `[α, β]`. -/
theorem IsKSumOn.of_ramify {r : ℕ} (hr : 0 < r)
    (hg : IsKSumOn (r * k) (α / r) (β / r) (TauCeti.ramify r a) g) :
    IsKSumOn k α β a (fun ζ ↦ g (ζ / (r : ℂ))) := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr
  obtain ⟨harc, α', β', ρ, hα', hβ', hρ, hga⟩ := hg
  exact ⟨by rw [← sub_div, mul_comm (r : ℝ) k, ← div_div] at harc
            exact (div_le_div_iff_of_pos_right hrR).1 harc,
    r * α', r * β', ρ ^ r, (lt_div_iff₀' hrR).1 hα', (div_lt_iff₀' hrR).1 hβ',
    pow_pos hρ r, isGevreyAsymp_of_ramify hr hρ hga⟩

/-- **Ramification of `k`-sums** (Loday-Richaud, Proposition 5.1.11). -/
theorem isKSumOn_ramify_iff {r : ℕ} (hr : 0 < r) :
    IsKSumOn k α β a f ↔
      IsKSumOn (r * k) (α / r) (β / r) (ramify r a) (fun ζ ↦ f ((r : ℂ) * ζ)) :=
  ⟨fun h ↦ h.ramify hr, fun h ↦ by
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
    simpa only [mul_div_cancel₀ _ hrC] using h.of_ramify hr⟩
theorem isKSummableOn_ramify_iff {r : ℕ} (hr : 0 < r) :
    IsKSummableOn k α β a ↔ IsKSummableOn (r * k) (α / r) (β / r) (ramify r a) :=
  ⟨fun ⟨_, hf⟩ ↦ ⟨_, hf.ramify hr⟩, fun ⟨_, hg⟩ ↦ ⟨_, hg.of_ramify hr⟩⟩
theorem isKSummable_ramify_iff {r : ℕ} (hr : 0 < r) :
    IsKSummable k θ a ↔ IsKSummable (r * k) (θ / r) (ramify r a) := by
  have h1 : (θ - π / (2 * k)) / r = θ / r - π / (2 * (r * k)) := by ring
  have h2 : (θ + π / (2 * k)) / r = θ / r + π / (2 * (r * k)) := by ring
  rw [isKSummable_iff, isKSummable_iff, isKSummableOn_ramify_iff hr, h1, h2]

end Ramification

/-! ### Sharpness examples -/

section Sharpness
/-- Necessity of `α ≤ β` in `IsKSumOn.eq_coeff`: on `(-1, 0, -π)` the empty sector makes `0` a
`(-1)`-sum of both `0` and `1`. -/
example : IsKSumOn (-1) 0 (-π) (0 : ℕ → ℂ) 0 ∧ IsKSumOn (-1) 0 (-π) (fun _ ↦ (1 : ℂ)) 0 ∧
    (0 : ℕ → ℂ) ≠ fun _ ↦ 1 := by
  have harc : π / (-1 : ℝ) ≤ -π - 0 := by linarith
  refine ⟨isKSumOn_zero harc, ⟨harc, -π / 3, -2 * π / 3, 1, by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], one_pos, isGevreyAsymp_iff.2 ⟨?_, ?_⟩⟩,
    fun h ↦ zero_ne_one (congr_fun h 0)⟩
  · rw [logSector_eq_empty (by linarith [Real.pi_pos])]; exact differentiableOn_empty (𝕜 := ℂ)
  · exact fun _ _ _ hα' hβ' _ _ ↦
      ⟨0, 1, fun _ _ _ him ↦ absurd (him.left.trans him.right) (by linarith [Real.pi_pos])⟩
/-- Necessity of `π / k ≤ β - α` in `IsKSumOn`. -/
example : ¬ IsKSumOn 1 0 0 (0 : ℕ → ℂ) 0 := fun h ↦ by linarith [h.le_sub, Real.pi_pos]
private theorem not_forall_factorial_le_mul_pow (C A : ℝ) : ¬ ∀ n : ℕ, (n ! : ℝ) ≤ C * A ^ n := by
  have hpow_nat : ∀ k j : ℕ, k ^ j ≤ (k + j)! := fun k j ↦ by
    induction j with
    | zero => exact Nat.factorial_pos k
    | succ j ih =>
      rw [pow_succ', Nat.add_succ, Nat.factorial_succ]; exact Nat.mul_le_mul (by omega) ih
  intro h; set D := max |C| 1; set B := max |A| 1
  have hD : 1 ≤ D := le_max_right _ _; have hB : 1 ≤ B := le_max_right _ _
  obtain ⟨k, hk⟩ := exists_nat_gt (D * B ^ 2)
  have hk1 : 1 ≤ k := by
    exact_mod_cast ((one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hB)).trans_lt hk).le
  have hpow : (k : ℝ) ^ k ≤ ((2 * k)! : ℝ) := by
    have := hpow_nat k k; rw [← two_mul] at this; exact_mod_cast this
  have hbound : C * A ^ (2 * k) < (k : ℝ) ^ k :=
    calc C * A ^ (2 * k) ≤ |C| * |A| ^ (2 * k) :=
          (le_abs_self _).trans_eq (by rw [abs_mul, abs_pow])
      _ ≤ D * (B ^ 2) ^ k := by rw [← pow_mul]; gcongr; · exact le_max_left _ _
                                · exact le_max_left _ _
      _ ≤ (D * B ^ 2) ^ k := by rw [mul_pow]; gcongr; exact le_self_pow₀ hD (by omega)
      _ < (k : ℝ) ^ k := pow_lt_pow_left₀ hk (by positivity) (by omega)
  linarith [h (2 * k)]
/-- Necessity of `0 ≤ k` in `IsGevrey.isKSummableOn` and `0 < r` in `isKSummableOn_ramify_iff`. -/
example : (IsGevrey 0 (fun _ ↦ (1 : ℂ)) ∧ ¬ IsKSummableOn (-1) 0 1 (fun _ ↦ (1 : ℂ))) ∧
    (¬ IsKSummableOn 1 0 π (fun n ↦ ((n ! : ℂ) ^ 2)) ∧
      IsKSummableOn ((0 : ℕ) * 1) (0 / (0 : ℕ)) (π / (0 : ℕ))
        (ramify 0 (fun n ↦ ((n ! : ℂ) ^ 2)))) := by
  refine ⟨⟨isGevrey_iff.2 ⟨1, 1, fun _ ↦ by simp⟩, fun h ↦ ?_⟩, fun h ↦ ?_, ?_⟩
  · obtain ⟨C, A, -, -, hCA⟩ := (h.isGevrey (by norm_num)).exists_nonneg_one_le
    refine not_forall_factorial_le_mul_pow C A fun n ↦ ?_
    have hn := hCA n
    rw [norm_one, div_neg, div_one, Real.rpow_neg (by positivity), Real.rpow_one,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hn; simpa only [one_mul] using hn
  · obtain ⟨C, A, -, -, hCA⟩ := (h.isGevrey Real.pi_pos.le).exists_nonneg_one_le
    refine not_forall_factorial_le_mul_pow C A fun n ↦ ?_
    have hn := hCA n; rw [norm_pow, Complex.norm_natCast, div_one, Real.rpow_one, sq] at hn
    exact le_of_mul_le_mul_right hn (Nat.cast_pos.2 n.factorial_pos)
  · rw [show ramify 0 (fun n : ℕ ↦ ((n ! : ℂ) ^ 2)) = fun n ↦ if n = 0 then (1 : ℂ) else 0 by
      ext n; cases n <;> simp [ramify]]
    exact isKSummableOn_single_zero (1 : ℂ) (by simp)
end Sharpness

end TauCeti
