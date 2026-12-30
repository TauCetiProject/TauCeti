/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Gevrey asymptotics on sectors, flatness and optimal truncation

For `0 < ρ`, a sector `{x | α < arg x < β, 0 < |x| < ρ}` at the singular point `x = 0`, of any
opening, also wider than `2π`, is described in the logarithmic coordinate `x = exp ζ` as the
half-strip `logSector α β ρ = {ζ | Re ζ < log ρ, α < Im ζ < β}` (the definition uses
`Real.log ρ` for every `ρ`, so for `ρ ≤ 0` it is a half-strip that corresponds to no such
sector); the term `aₙ xⁿ` of a series becomes `cexp (n * ζ) • a n` and `|x| = exp (Re ζ)`. A
proper subsector is `α < α' ≤ Im ζ ≤ β' < β`, `Re ζ ≤ log ρ'` with `0 < ρ' < ρ`.

A function `f` is Gevrey asymptotic of order `s` to `∑ aₙ xⁿ` on the sector
(`IsGevreyAsymp s a f α β ρ`) when it is holomorphic there and on every proper subsector the
remainder after `N` terms is at most `C A^N (N!)^s |x|^N` for all `N`; it is exponentially flat of
order `k` (`IsExpFlat k f α β ρ`) when on every proper subsector `‖f x‖ ≤ K exp(−A/|x|^k)` with
`A > 0`.

For `s > 0`, the functions Gevrey asymptotic of order `s` to the zero series are exactly the
holomorphic functions exponentially flat of order `1/s` (`isGevreyAsymp_zero_iff`), and
truncating a Gevrey asymptotic series after `⌊(B |x|)^(−1/s)⌋` terms leaves a remainder at most
`C exp(−(B |x|)^(−1/s))` (`IsGevreyAsymp.optimal_truncation`; for `s ≤ 0` the number of terms is
bounded on a proper subsector and the statement holds trivially). Both rest on two real estimates
from `TauCeti.Analysis.SpecialFunctions.Exp.Bounds`: for `N^s e A r ≤ 1`, as for
`N = ⌊(e A r)^(−1/s)⌋`, `A^N (N!)^s r^N ≤ e^(−N)` (`TauCeti.pow_mul_factorial_rpow_mul_pow_le_exp`),
and `exp(−A u) ≤ (N!)^s (s/A)^(sN) u^(−sN)` (`TauCeti.exp_neg_mul_le_factorial_rpow_mul`).

## Main definitions

* `TauCeti.logSector α β ρ`: the sector in logarithmic coordinates.
* `TauCeti.IsGevreyAsymp s a f α β ρ`: `f` is Gevrey asymptotic of order `s` to `a` on the sector.
* `TauCeti.IsExpFlat k f α β ρ`: `f` is exponentially flat of order `k` on the sector.

## Main results

* `TauCeti.isGevreyAsymp_zero_iff`: Gevrey asymptotic to `0` of order `s` is holomorphic and
  exponentially flat of order `1/s`.
* `TauCeti.IsGevreyAsymp.optimal_truncation`: optimal truncation.
* `TauCeti.IsGevreyAsymp.add`, `TauCeti.IsGevreyAsymp.sub`, `TauCeti.IsGevreyAsymp.neg`,
  `TauCeti.IsGevreyAsymp.const_smul`, `TauCeti.isGevreyAsymp_zero`: the Gevrey asymptotic
  functions of a given order on a sector form a vector space over `ℂ`, and the map to the series
  is linear; `TauCeti.isGevreyAsymp_of_le`: an empty sector imposes no condition.
* `TauCeti.IsGevreyAsymp.mono_order`, `TauCeti.IsGevreyAsymp.mono_logSector`: a larger order, and
  a smaller sector of positive radius (`TauCeti.logSector_subset_logSector`);
  `TauCeti.IsGevreyAsymp.congr`: only the values on the sector matter.
* `TauCeti.isOpen_logSector`, `TauCeti.convex_logSector`,
  `DifferentiableOn.eqOn_zero_logSector`: the half-strip `logSector` in the coordinate `ζ` is open
  and convex. A holomorphic function on it that vanishes near `x = 0` on one ray vanishes throughout
  the half-strip.
* `TauCeti.isGevreyAsymp_iff`, `TauCeti.isExpFlat_iff`: the defining conditions, with the
  accessors `TauCeti.IsGevreyAsymp.differentiableOn` and `TauCeti.IsGevreyAsymp.exists_bound`.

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

/-- The half-strip `Re ζ < log ρ`, `α < Im ζ < β`. For `0 < ρ` it is the sector
`{x | α < arg x < β, 0 < |x| < ρ}` of the Riemann surface of the logarithm, in the coordinate
`x = exp ζ`; the definition uses `Real.log ρ` for every `ρ`, so for `ρ ≤ 0` (where `Real.log ρ`
is `Real.log |ρ|`) it corresponds to no such sector. -/
def logSector (α β ρ : ℝ) : Set ℂ :=
  {ζ | ζ.re < Real.log ρ ∧ ζ.im ∈ Ioo α β}

/-- Membership in `logSector α β ρ`. -/
@[simp]
theorem mem_logSector {α β ρ : ℝ} {ζ : ℂ} :
    ζ ∈ logSector α β ρ ↔ ζ.re < Real.log ρ ∧ ζ.im ∈ Ioo α β := Iff.rfl

/-- A sector with `β ≤ α` is empty. -/
theorem logSector_eq_empty {α β ρ : ℝ} (h : β ≤ α) : logSector α β ρ = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hζ ↦ (hζ.2.1.trans hζ.2.2).not_ge h

open scoped Real in
/-- For `k ≤ 0`, an opening `β - α ≤ π / k` forces `β ≤ α`: the sector is empty. -/
theorem le_of_sub_le_pi_div_of_nonpos {k α β : ℝ} (hopen : β - α ≤ π / k) (hk : k ≤ 0) :
    β ≤ α := by
  have : π / k ≤ 0 := div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hk
  linarith

open scoped Real in
/-- On a proper subsector `α' ≤ y ≤ β'` of a sector `α < y < β` of opening at most `π / k`, the
angle `k (θ - y)` to the bisector `θ` stays in `(-π / 2, π / 2)` and its cosine is bounded below
by a positive constant. -/
theorem exists_pos_le_cos_mul_sub_sector_bisector
    {k α β α' β' : ℝ} (hopen : β - α ≤ π / k) (hα : α < α')
    (hβ : β' < β) :
    ∃ c > 0, ∀ y ∈ Icc α' β',
      |k * ((α + β) / 2 - y)| < π / 2 ∧ c ≤ Real.cos (k * ((α + β) / 2 - y)) := by
  rcases le_or_gt k 0 with hk | hk
  · -- For `k ≤ 0` the opening is `β - α ≤ π / k ≤ 0`, so `Icc α' β'` is empty.
    exact ⟨1, one_pos, fun y hy ↦ absurd ((hα.trans_le (hy.1.trans hy.2)).trans hβ)
      (le_of_sub_le_pi_div_of_nonpos hopen hk).not_gt⟩
  have h (y : ℝ) (hy : y ∈ Icc α' β') : |k * ((α + β) / 2 - y)| < π / 2 := by
    rw [abs_mul, abs_of_pos hk]
    calc k * |(α + β) / 2 - y| < k * ((β - α) / 2) := by
          apply mul_lt_mul_of_pos_left _ hk
          exact abs_lt.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
      _ = (β - α) * k / 2 := by ring
      _ ≤ π / 2 := by gcongr; exact (le_div_iff₀ hk).1 hopen
  obtain ⟨c, hc, hcos⟩ := isCompact_Icc.exists_forall_le'
    (f := fun y ↦ Real.cos (k * ((α + β) / 2 - y))) (by fun_prop) (a := 0)
    fun y hy ↦ Real.cos_pos_of_mem_Ioo (abs_lt.1 (h y hy))
  exact ⟨c, hc, fun y hy ↦ ⟨h y hy, hcos y hy⟩⟩

/-- A sector is open. -/
theorem isOpen_logSector {α β ρ : ℝ} : IsOpen (logSector α β ρ) :=
  (isOpen_lt continuous_re continuous_const).inter (isOpen_Ioo.preimage continuous_im)

/-- A sector is convex in the logarithmic coordinate. -/
theorem convex_logSector {α β ρ : ℝ} : Convex ℝ (logSector α β ρ) :=
  (convex_halfSpace_re_lt _).inter ((convex_Ioo α β).is_linear_preimage imLm.isLinear)

/-- **Identity theorem on a sector.** A holomorphic function on `logSector α β ρ` that vanishes
near `x = 0` on one ray `arg x = c`, `α < c < β`, vanishes on the sector. -/
theorem _root_.DifferentiableOn.eqOn_zero_logSector {f : ℂ → E} {α β ρ c T : ℝ}
    (hf : DifferentiableOn ℂ f (logSector α β ρ)) (hc : c ∈ Ioo α β)
    (h : ∀ t : ℝ, t < T → f (t + c * I) = 0) : EqOn f 0 (logSector α β ρ) := by
  -- Translate the ray to the real axis.
  let τ : ℂ → ℂ := fun ζ ↦ ζ + c * I
  have hτ : Continuous τ := by fun_prop
  have hconv : Convex ℝ (τ ⁻¹' logSector α β ρ) := convex_logSector.translate_preimage_left _
  obtain ⟨t₀, ht₀⟩ := exists_lt (min T (Real.log ρ))
  have hzero := (hf.comp (by fun_prop) (mapsTo_preimage τ _)).eqOn_of_frequently_ofReal_eq
    (g := 0) (differentiableOn_const 0) (isOpen_logSector.preimage hτ) hconv.isPreconnected
    (t₀ := t₀) (by simpa [τ] using And.intro (ht₀.trans_le (min_le_right _ _)) hc)
    (eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds (ht₀.trans_le (min_le_left _ _))).mono h)).frequently
  intro ζ hζ
  simpa [τ] using hzero (x := ζ - c * I) (by simpa [τ] using hζ)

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

/-- Unfolding lemma for `IsGevreyAsymp`. -/
theorem isGevreyAsymp_iff {s : ℝ} {a : ℕ → E} {f : ℂ → E} {α β ρ : ℝ} :
    IsGevreyAsymp s a f α β ρ ↔ DifferentiableOn ℂ f (logSector α β ρ) ∧
      ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ →
        ∃ C A : ℝ, ∀ (N : ℕ) (ζ : ℂ), ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
          ‖f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n‖ ≤
            C * A ^ N * (N ! : ℝ) ^ s * Real.exp (N * ζ.re) :=
  Iff.rfl

/-- A function Gevrey asymptotic on `logSector α β ρ` is holomorphic there. -/
theorem IsGevreyAsymp.differentiableOn {s : ℝ} {a : ℕ → E} {f : ℂ → E} {α β ρ : ℝ}
    (h : IsGevreyAsymp s a f α β ρ) : DifferentiableOn ℂ f (logSector α β ρ) :=
  h.1

/-- The Gevrey bound of a Gevrey asymptotic function on a proper subsector. -/
theorem IsGevreyAsymp.exists_bound {s : ℝ} {a : ℕ → E} {f : ℂ → E} {α β ρ : ℝ}
    (h : IsGevreyAsymp s a f α β ρ) {α' β' ρ' : ℝ} (hα : α < α') (hβ : β' < β) (hρ' : 0 < ρ')
    (hρ : ρ' < ρ) :
    ∃ C A : ℝ, ∀ (N : ℕ) (ζ : ℂ), ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
      ‖f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n‖ ≤
        C * A ^ N * (N ! : ℝ) ^ s * Real.exp (N * ζ.re) :=
  h.2 α' β' ρ' hα hβ hρ' hρ

omit [NormedSpace ℂ E] in
/-- Unfolding lemma for `IsExpFlat`. -/
theorem isExpFlat_iff {k : ℝ} {f : ℂ → E} {α β ρ : ℝ} :
    IsExpFlat k f α β ρ ↔ ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ →
      ∃ K A : ℝ, 0 < A ∧ ∀ ζ : ℂ, ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
        ‖f ζ‖ ≤ K * Real.exp (-A * Real.exp (-k * ζ.re)) :=
  Iff.rfl

/-- The Gevrey bound of `IsGevreyAsymp.exists_bound` with `0 ≤ C`, `1 ≤ A` and `|x|^N` written as
`(exp (Re ζ))^N`. -/
theorem IsGevreyAsymp.exists_bound_nonneg {s : ℝ} {a : ℕ → E} {f : ℂ → E} {α β ρ : ℝ}
    (h : IsGevreyAsymp s a f α β ρ) {α' β' ρ' : ℝ} (hα : α < α') (hβ : β' < β) (hρ' : 0 < ρ')
    (hρ : ρ' < ρ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 1 ≤ A ∧ ∀ (N : ℕ) (ζ : ℂ), ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
      ‖f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n‖ ≤
        C * A ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N := by
  obtain ⟨C, A, hCA⟩ := h.exists_bound hα hβ hρ' hρ
  refine ⟨|C|, max |A| 1, abs_nonneg C, le_max_right _ _, fun N ζ hre him ↦ ?_⟩
  have hCA' : C * A ^ N ≤ |C| * max |A| 1 ^ N := by
    calc C * A ^ N ≤ |C| * |A| ^ N := (le_abs_self _).trans_eq (by rw [abs_mul, abs_pow])
      _ ≤ |C| * max |A| 1 ^ N := by gcongr; exact le_max_left _ _
  calc _ ≤ C * A ^ N * (N ! : ℝ) ^ s * Real.exp (N * ζ.re) := hCA N ζ hre him
    _ = C * A ^ N * ((N ! : ℝ) ^ s * Real.exp ζ.re ^ N) := by rw [Real.exp_natCast_mul]; ring
    _ ≤ |C| * max |A| 1 ^ N * ((N ! : ℝ) ^ s * Real.exp ζ.re ^ N) := by gcongr
    _ = _ := by ring

/-- The difference of two functions Gevrey asymptotic of the same order on the same sector is Gevrey
asymptotic of that order to the difference of the series. -/
theorem IsGevreyAsymp.sub {s : ℝ} {a b : ℕ → E} {f g : ℂ → E} {α β ρ : ℝ}
    (hf : IsGevreyAsymp s a f α β ρ) (hg : IsGevreyAsymp s b g α β ρ) :
    IsGevreyAsymp s (a - b) (f - g) α β ρ := by
  refine ⟨hf.differentiableOn.sub hg.differentiableOn, fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  obtain ⟨C₁, A₁, hC₁, hA₁, h₁⟩ := hf.exists_bound_nonneg hα hβ hρ' hρ
  obtain ⟨C₂, A₂, hC₂, hA₂, h₂⟩ := hg.exists_bound_nonneg hα hβ hρ' hρ
  refine ⟨C₁ + C₂, max A₁ A₂, fun N ζ hre him ↦ ?_⟩
  have hrw : (f - g) ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • (a - b) n =
      (f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n) -
        (g ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • b n) := by
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hrw, Real.exp_natCast_mul]
  calc _ ≤ C₁ * A₁ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N +
        C₂ * A₂ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N :=
        norm_sub_le_of_le (h₁ N ζ hre him) (h₂ N ζ hre him)
    _ ≤ C₁ * max A₁ A₂ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N +
        C₂ * max A₁ A₂ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := by ring

/-- On an empty sector, `β ≤ α`, every function is Gevrey asymptotic of every order to every
series. -/
theorem isGevreyAsymp_of_le {s α β ρ : ℝ} {a : ℕ → E} {f : ℂ → E} (h : β ≤ α) :
    IsGevreyAsymp s a f α β ρ := by
  refine ⟨logSector_eq_empty h ▸ differentiableOn_empty, fun _ _ _ hα hβ _ _ ↦
    ⟨0, 0, fun _ _ _ him ↦ ?_⟩⟩
  exact absurd ((hα.trans_le (him.1.trans him.2)).trans hβ) h.not_gt

/-- The zero function is Gevrey asymptotic of every order to the zero series. -/
@[simp]
theorem isGevreyAsymp_zero {s α β ρ : ℝ} : IsGevreyAsymp s (0 : ℕ → E) (0 : ℂ → E) α β ρ :=
  ⟨differentiableOn_const 0, fun _ _ _ _ _ _ _ ↦ ⟨0, 0, fun N ζ _ _ ↦ by simp⟩⟩

/-- A constant multiple of a Gevrey asymptotic function is Gevrey asymptotic of the same order to
the same multiple of the series. -/
theorem IsGevreyAsymp.const_smul {s : ℝ} {a : ℕ → E} {f : ℂ → E} {α β ρ : ℝ}
    (hf : IsGevreyAsymp s a f α β ρ) (c : ℂ) : IsGevreyAsymp s (c • a) (c • f) α β ρ := by
  refine ⟨hf.differentiableOn.const_smul c, fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  obtain ⟨C, A, hCA⟩ := hf.exists_bound hα hβ hρ' hρ
  refine ⟨‖c‖ * C, A, fun N ζ hre him ↦ ?_⟩
  have hrw : (c • f) ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • (c • a) n =
      c • (f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n) := by
    simp only [Pi.smul_apply, smul_sub, Finset.smul_sum, smul_comm c]
  rw [hrw, norm_smul, mul_assoc, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hCA N ζ hre him)
    (norm_nonneg c)

/-- The negative of a Gevrey asymptotic function is Gevrey asymptotic of the same order to the
negative of the series. -/
theorem IsGevreyAsymp.neg {s : ℝ} {a : ℕ → E} {f : ℂ → E} {α β ρ : ℝ}
    (hf : IsGevreyAsymp s a f α β ρ) : IsGevreyAsymp s (-a) (-f) α β ρ := by
  simpa only [neg_one_smul] using hf.const_smul (-1)

/-- The sum of two functions Gevrey asymptotic of the same order on the same sector is Gevrey
asymptotic of that order to the sum of the series. -/
theorem IsGevreyAsymp.add {s : ℝ} {a b : ℕ → E} {f g : ℂ → E} {α β ρ : ℝ}
    (hf : IsGevreyAsymp s a f α β ρ) (hg : IsGevreyAsymp s b g α β ρ) :
    IsGevreyAsymp s (a + b) (f + g) α β ρ := by
  simpa only [sub_neg_eq_add] using hf.sub hg.neg

/-- A Gevrey asymptotic function of order `s` is Gevrey asymptotic of every larger order `t`. -/
theorem IsGevreyAsymp.mono_order {s t : ℝ} {a : ℕ → E} {f : ℂ → E} {α β ρ : ℝ}
    (hf : IsGevreyAsymp s a f α β ρ) (hst : s ≤ t) : IsGevreyAsymp t a f α β ρ := by
  refine ⟨hf.differentiableOn, fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  obtain ⟨C, A, hC, hA, hCA⟩ := hf.exists_bound_nonneg hα hβ hρ' hρ
  refine ⟨C, A, fun N ζ hre him ↦ (hCA N ζ hre him).trans ?_⟩
  rw [Real.exp_natCast_mul]
  gcongr
  exact Nat.one_le_cast.2 N.factorial_pos

/-- A smaller sector of positive radius lies in a larger one. -/
theorem logSector_subset_logSector {α β ρ α₁ β₁ ρ₁ : ℝ} (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ) : logSector α₁ β₁ ρ₁ ⊆ logSector α β ρ := fun ζ hζ ↦ by
  rw [mem_logSector] at hζ ⊢
  exact ⟨hζ.1.trans_le (Real.log_le_log hρ₁ hρ), hα.trans_lt hζ.2.1, hζ.2.2.trans_le hβ⟩

/-- A function Gevrey asymptotic on a sector is Gevrey asymptotic, of the same order and to the
same series, on every smaller sector of positive radius. -/
theorem IsGevreyAsymp.mono_logSector {s : ℝ} {a : ℕ → E} {f : ℂ → E} {α β ρ α₁ β₁ ρ₁ : ℝ}
    (hf : IsGevreyAsymp s a f α β ρ) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ) :
    IsGevreyAsymp s a f α₁ β₁ ρ₁ :=
  ⟨hf.differentiableOn.mono (logSector_subset_logSector hα hβ hρ₁ hρ),
    fun _ _ _ hα' hβ' hρ' hρ'' ↦
      hf.exists_bound (hα.trans_lt hα') (hβ'.trans_le hβ) hρ' (hρ''.trans_le hρ)⟩

/-- A function that agrees on the sector with a Gevrey asymptotic function is Gevrey asymptotic of
the same order to the same series. -/
theorem IsGevreyAsymp.congr {s : ℝ} {a : ℕ → E} {f g : ℂ → E} {α β ρ : ℝ}
    (hf : IsGevreyAsymp s a f α β ρ) (h : EqOn f g (logSector α β ρ)) :
    IsGevreyAsymp s a g α β ρ := by
  refine ⟨hf.differentiableOn.congr h.symm, fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  obtain ⟨C, A, hCA⟩ := hf.exists_bound hα hβ hρ' hρ
  refine ⟨C, A, fun N ζ hre him ↦ ?_⟩
  rw [← h (mem_logSector.2 ⟨hre.trans_lt (Real.log_lt_log hρ' hρ), hα.trans_le him.1,
    him.2.trans_lt hβ⟩)]
  exact hCA N ζ hre him

/-- Optimal truncation for `s ≤ 0`: then `⌊|x|^(−1/s)⌋` is bounded on a proper subsector, and so
is the remainder. -/
private theorem IsGevreyAsymp.optimal_truncation_of_nonpos {s α β ρ : ℝ} (hs : s ≤ 0)
    {a : ℕ → E} {f : ℂ → E} (h : IsGevreyAsymp s a f α β ρ) (α' β' ρ' : ℝ) (hα : α < α')
    (hβ : β' < β) (hρ' : 0 < ρ') (hρ : ρ' < ρ) :
    ∃ C : ℝ, ∀ ζ : ℂ, ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
      ‖f ζ - ∑ n ∈ Finset.range ⌊(1 * Real.exp ζ.re) ^ (-1 / s)⌋₊, cexp (n * ζ) • a n‖ ≤
        C * Real.exp (-(1 * Real.exp ζ.re) ^ (-1 / s)) := by
  obtain ⟨C, A, hC, hA, hCA⟩ := h.exists_bound_nonneg hα hβ hρ' hρ
  have he : 0 ≤ -1 / s := div_nonneg_of_nonpos (by norm_num) hs
  set M := ⌊ρ' ^ (-1 / s)⌋₊
  set D := A * max ρ' 1
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hA (le_max_right _ _)
  have hCD : 0 ≤ C * D ^ M := mul_nonneg hC (pow_nonneg (zero_le_one.trans hD) M)
  refine ⟨C * D ^ M * Real.exp (ρ' ^ (-1 / s)), fun ζ hre him ↦ ?_⟩
  rw [one_mul]
  set r := Real.exp ζ.re
  have hr : r ≤ ρ' := (Real.exp_le_exp.2 hre).trans_eq (Real.exp_log hρ')
  set N := ⌊r ^ (-1 / s)⌋₊
  have hNM : N ≤ M := Nat.floor_le_floor (Real.rpow_le_rpow (Real.exp_pos _).le hr he)
  have h1 : (N ! : ℝ) ^ s ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 N.factorial_pos) hs
  have h2 : r ^ N ≤ max ρ' 1 ^ N :=
    pow_le_pow_left₀ (Real.exp_pos _).le (hr.trans (le_max_left _ _)) N
  calc _ ≤ C * A ^ N * (N ! : ℝ) ^ s * r ^ N := hCA N ζ hre him
    _ ≤ C * A ^ N * 1 * max ρ' 1 ^ N := by gcongr
    _ = C * D ^ N := by rw [mul_one, mul_assoc, ← mul_pow]
    _ ≤ C * D ^ M := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hNM) hC
    _ ≤ C * D ^ M * Real.exp (ρ' ^ (-1 / s) - r ^ (-1 / s)) := by
        refine le_mul_of_one_le_right hCD (Real.one_le_exp (sub_nonneg.2 ?_))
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
  obtain ⟨C, A₀, hC, hA₀1, hCA⟩ := h.exists_bound_nonneg hα hβ hρ' hρ
  have hA₀ : 0 < A₀ := zero_lt_one.trans_le hA₀1
  refine ⟨C * Real.exp 1, Real.exp 1 * A₀, mul_pos (Real.exp_pos 1) hA₀, fun ζ hre him ↦ ?_⟩
  set B := Real.exp 1 * A₀ * Real.exp ζ.re
  have hB : 0 < B := mul_pos (mul_pos (Real.exp_pos 1) hA₀) (Real.exp_pos _)
  set t := B ^ (-1 / s)
  set N := ⌊t⌋₊
  -- `N^s B ≤ t^s B = 1`
  have hN : (N : ℝ) ^ s * B ≤ 1 := by
    have hts : t ^ s = B⁻¹ := by
      rw [← Real.rpow_mul hB.le, div_mul_cancel₀ _ hs.ne', Real.rpow_neg_one]
    calc (N : ℝ) ^ s * B ≤ t ^ s * B := by
          gcongr; exact Nat.floor_le (Real.rpow_nonneg hB.le _)
      _ = 1 := by rw [hts, inv_mul_cancel₀ hB.ne']
  calc _ ≤ C * A₀ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N := hCA N ζ hre him
    _ = C * (A₀ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N) := by ring
    _ ≤ C * Real.exp (1 - t) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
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
  · refine fun h ↦ ⟨h.differentiableOn, fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
    obtain ⟨C, B, hB, hCB⟩ := h.optimal_truncation α' β' ρ' hα hβ hρ' hρ
    refine ⟨C, B ^ (-1 / s), Real.rpow_pos_of_pos hB _, fun ζ hre him ↦ ?_⟩
    -- `(B |x|)^(−1/s) = B^(−1/s) exp(−Re ζ / s)`
    have hrw : (B * Real.exp ζ.re) ^ (-1 / s) = B ^ (-1 / s) * Real.exp (-(1 / s) * ζ.re) := by
      rw [Real.mul_rpow hB.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    have hC := hCB ζ hre him
    simp only [smul_zero, Finset.sum_const_zero, sub_zero] at hC
    rwa [hrw, ← neg_mul] at hC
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

open Filter
open scoped Real Topology

variable {s α β ρ : ℝ} {a : ℕ → E} {f : ℂ → E}

/-- **Rotation of the sector.** If `f` is Gevrey asymptotic to `∑ aₙ xⁿ`, `x = exp ζ`, then
`f(e^{ic} x)` is Gevrey asymptotic of the same order to `∑ e^{inc} aₙ xⁿ` on the rotated sector. -/
theorem IsGevreyAsymp.comp_add_ofReal_mul_I (h : IsGevreyAsymp s a f α β ρ) (c : ℝ) :
    IsGevreyAsymp s (fun n ↦ cexp (n * (c * I)) • a n) (fun ζ ↦ f (ζ + c * I)) (α - c) (β - c)
      ρ := by
  have him (ζ : ℂ) : (ζ + c * I).im = ζ.im + c := by simp
  have hre (ζ : ℂ) : (ζ + c * I).re = ζ.re := by simp
  refine isGevreyAsymp_iff.2 ⟨h.differentiableOn.comp (by fun_prop) fun ζ hζ ↦ ?_,
    fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mem_logSector.1 hζ
    exact mem_logSector.2 ⟨by rwa [hre], by rw [him]; linarith, by rw [him]; linarith⟩
  · obtain ⟨C, A, hCA⟩ := h.exists_bound (α' := α' + c) (β' := β' + c) (by linarith)
      (by linarith) hρ' hρ
    refine ⟨C, A, fun N ζ h1 h2 ↦ ?_⟩
    have hb := hCA N (ζ + c * I) (by rwa [hre])
      ⟨by rw [him]; linarith [h2.1], by rw [him]; linarith [h2.2]⟩
    simpa only [mul_add, exp_add, mul_smul, hre] using hb

/-- A turn about `x = 0`, `x = exp ζ`, moves the sector of a Gevrey asymptotic function but does not
change the series. -/
theorem IsGevreyAsymp.comp_sub_two_pi_mul_I (h : IsGevreyAsymp s a f α β ρ) :
    IsGevreyAsymp s a (fun ζ ↦ f (ζ - 2 * π * I)) (α + 2 * π) (β + 2 * π) ρ := by
  have hexp (n : ℕ) : cexp (-(n * (2 * π * I))) = 1 := by
    rw [exp_neg, exp_nat_mul_two_pi_mul_I, inv_one]
  simpa [hexp, sub_eq_add_neg] using h.comp_add_ofReal_mul_I (-(2 * π))

/-- Gevrey asymptotics in the completion of the space of values. -/
theorem IsGevreyAsymp.toCompletion (h : IsGevreyAsymp s a f α β ρ) :
    IsGevreyAsymp s (fun n ↦ (a n : UniformSpace.Completion E))
      (fun ζ ↦ (f ζ : UniformSpace.Completion E)) α β ρ := by
  let J := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)
  refine isGevreyAsymp_iff.2
    ⟨J.toContinuousLinearMap.differentiable.comp_differentiableOn h.differentiableOn,
      fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  obtain ⟨C, A, hCA⟩ := h.exists_bound hα hβ hρ' hρ
  refine ⟨C, A, fun N ζ h1 h2 ↦ ?_⟩
  have hJ : J (f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n) =
      J (f ζ) - ∑ n ∈ Finset.range N, cexp (n * ζ) • J (a n) := by
    simp only [map_sub, map_sum, map_smul]
  exact (congrArg norm hJ).symm.trans_le ((J.norm_map _).trans_le (hCA N ζ h1 h2))

/-- A function on a sector containing `-π < arg x ≤ π` that is invariant under a turn about `x = 0`
is a holomorphic function of `x` on a punctured disc. -/
theorem _root_.DifferentiableOn.comp_log_of_logSector (hf : DifferentiableOn ℂ f (logSector α β ρ))
    (hα : α ≤ -π) (hβ : π < β) (hper : ∀ ζ ∈ logSector α β ρ,
      ζ + 2 * π * I ∈ logSector α β ρ → f (ζ + 2 * π * I) = f ζ) :
    DifferentiableOn ℂ (fun x ↦ f (log x)) (Metric.ball 0 ρ \ {0}) := by
  intro x ⟨hx, hx0⟩
  have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hre : Real.log ‖x‖ < Real.log ρ := Real.log_lt_log hx0' (mem_ball_zero_iff.1 hx)
  have hfd {ζ : ℂ} (hζ : ζ ∈ logSector α β ρ) : DifferentiableAt ℂ f ζ :=
    hf.differentiableAt (isOpen_logSector.mem_nhds hζ)
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hs : x ∈ slitPlane
  · refine (hfd (mem_logSector.2 ⟨by rwa [log_re], ?_, ?_⟩)).comp x (differentiableAt_id.clog hs)
    · rw [log_im]; linarith [neg_pi_lt_arg x]
    · rw [log_im]; linarith [arg_le_pi x]
  -- On the negative real axis use the branch of the logarithm that is continuous there.
  have hs' := (mem_slitPlane_or_neg_mem_slitPlane hx0).resolve_left hs
  have hxim := im_eq_zero_of_notMem_slitPlane hs
  have hxre : 0 ≤ (-x).re := neg_re x ▸ neg_nonneg.2 (not_lt.1 fun h ↦
    hs (mem_slitPlane_iff.2 (Or.inl h)))
  let L (y : ℂ) : ℂ := log (-y) + π * I
  have hLd : DifferentiableAt ℂ L x :=
    (differentiableAt_fun_id.fun_neg.clog hs').add_const _
  have hLim : (L x).im = π := by
    have : arg (-x) = 0 := arg_eq_zero_iff.2 ⟨hxre, by simp [hxim]⟩
    simp [L, log_im, this]
  have hLre (y : ℂ) : (L y).re = Real.log ‖y‖ := by simp [L, log_re]
  have hLmem : L x ∈ logSector α β ρ :=
    mem_logSector.2 ⟨by rwa [hLre], by rw [hLim]; linarith [Real.pi_pos], by rwa [hLim]⟩
  have heq : (fun y ↦ f (log y)) =ᶠ[𝓝 x] fun y ↦ f (L y) := by
    filter_upwards [hLd.continuousAt.eventually (isOpen_logSector.mem_nhds hLmem),
      isOpen_ne.mem_nhds hx0] with y hy hy0
    rcases le_or_gt (arg (-y)) 0 with h | h
    · have ha : arg (-y) + arg (-1) ∈ Ioc (-π) π := by
        rw [arg_neg_one]
        constructor <;> linarith [neg_pi_lt_arg (-y), Real.pi_pos]
      apply congrArg f
      simpa [log_neg_one, L] using log_mul (neg_ne_zero.2 hy0) (neg_ne_zero.2 one_ne_zero) ha
    · have ha : π < arg (-y) + arg (-1) := by simpa [arg_neg_one] using h
      have he : log y = L y - 2 * π * I := by
        simpa [log_neg_one, L] using log_mul_of_pi_lt ha
      have hy' : log y ∈ logSector α β ρ := by
        refine mem_logSector.2 ⟨?_, by rw [log_im]; exact hα.trans_lt (neg_pi_lt_arg y),
          by rw [log_im]; exact (arg_le_pi y).trans_lt hβ⟩
        rw [log_re, ← hLre]
        exact (mem_logSector.1 hy).1
      rw [← hper _ hy' (by rwa [he, sub_add_cancel]), he, sub_add_cancel]
  exact ((hfd hLmem).comp x hLd).congr_of_eventuallyEq heq

end TauCeti
