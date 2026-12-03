/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.LocalLogDeriv
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Dirichlet

/-!
# The logarithmic derivative in the classical zero-free region

Let `χ` be a Dirichlet character modulo `q ≥ 1`, primitive or not, and `E_χ`
(`DirichletCharacter.entireLFunction`) its L-function, with the pole of the principal character
removed. Write `ℒ(s) = log (q (|Im s| + 3))`. The classical zero-free region
(`TauCeti.LFunctions.dirichletLFunction_zeroFreeRegion`) gives a constant `c₀ > 0` such that
`E_χ` has at most one zero `β₁` in the region `Re s ≥ 1 - c₀ / ℒ(s)`: a real and simple zero of a
real nonprincipal character, the exceptional zero of `χ`. On the narrower region
`Re s ≥ 1 - c₁ / ℒ(s)`, `c₁ = c₀ / 3`, this file bounds the logarithmic derivative:

`‖E_χ′(s) / E_χ(s)‖ ≤ C₁ ℒ(s)² + 1 / ‖s - β₁‖`,

the last term only when `χ` has an exceptional zero, with absolute constants
(`TauCeti.LFunctions.exists_norm_logDeriv_entireLFunction_le`). On a box of size `e^l`, with
`q ≤ e^l`, this gives `E_χ(s) ≠ 0` and `‖E_χ′(s) / E_χ(s)‖ ≤ 2 l²⁵` on `Re s ≥ 1 - l⁻²⁵`,
`‖s‖ ≤ e^l`, for all large `l`, provided `L(·, χ)` has no zero in `[1 - 1 / l, 1)` when `χ` is
real, so that the exceptional zero, if any, satisfies `β₁ < 1 - 1 / l`
(`TauCeti.LFunctions.exists_entireLFunction_ne_zero_and_norm_logDeriv_le`). This is the
conclusion of `DirichletCharacter.entireLFunction_ne_zero_and_norm_logDeriv_le`, a region
of width `l⁻²⁵` where the classical region has width of order `1 / l`. A uniform lower bound
`(1 - β) log q' ≥ c₂` for the real zeros `β` of the real primitive characters of conductor `q'`,
the uniform exclusion of Landau–Siegel zeros, removes the hypothesis on real characters
(`TauCeti.LFunctions.exists_entireLFunction_ne_zero_and_norm_logDeriv_le_of_le_one_sub_mul_log`);
the classical zero-free region does not contain this bound.

## Implementation notes

The bound combines the level-uniform local expansion of `E_χ′ / E_χ` on discs centred on
`Re s = 2` (`TauCeti.entireLFunction_local_logDeriv`), the count `O(ℒ(s))` of the zeros in such a
disc (`DirichletCharacter.exists_sum_divisor_entireLFunction_le`) and the classical region, which
keeps every zero other than `β₁` at distance at least `c₁ / ℒ(s)` from `s`
(`TauCeti.norm_finsum_div_sub_sub_div_sub_le`).

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapters 14 and 16.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I* (2007), Theorem 11.3 and
  Lemma 6.3.
-/

public section

open Complex Metric DirichletCharacter

namespace TauCeti.LFunctions

/-- `ℒ = log (q (|t| + 3))` is at least `log 3`. -/
private lemma log_three_le_log_mul_abs_add_three {q : ℕ} [NeZero q] (t : ℝ) :
    Real.log 3 ≤ Real.log (q * (|t| + 3)) := by
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  exact Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])

/-- `ℒ = log (q (|t| + 3))` is at least `1`. -/
private lemma one_le_log_mul_abs_add_three {q : ℕ} [NeZero q] (t : ℝ) :
    1 ≤ Real.log (q * (|t| + 3)) :=
  ((Real.le_log_iff_exp_le (by norm_num)).2 (by linarith [Real.exp_one_lt_d9])).trans
    (log_three_le_log_mul_abs_add_three t)

/-- A point within `2` of the height `t` has `ℒ` at most `3 / 2` times that at `t`. -/
private lemma log_mul_abs_add_three_le {q : ℕ} [NeZero q] {t u : ℝ} (hu : |u| ≤ |t| + 2) :
    Real.log (q * (|u| + 3)) ≤ 3 / 2 * Real.log (q * (|t| + 3)) := by
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have hle : q * (|u| + 3) ≤ 5 / 3 * (q * (|t| + 3)) := by nlinarith [abs_nonneg t]
  have hlog₃ : 2 * Real.log (5 / 3) ≤ Real.log (q * (|t| + 3)) := by
    rw [← Real.log_rpow (by norm_num)]
    exact (Real.log_le_log (by norm_num) (by norm_num)).trans
      (log_three_le_log_mul_abs_add_three t)
  calc Real.log (q * (|u| + 3)) ≤ Real.log (5 / 3 * (q * (|t| + 3))) :=
        Real.log_le_log (by positivity) hle
    _ = Real.log (5 / 3) + Real.log (q * (|t| + 3)) :=
        Real.log_mul (by norm_num) (by positivity)
    _ ≤ 3 / 2 * Real.log (q * (|t| + 3)) := by linarith

/-- The region `Re s ≥ 1 - c / (3 ℒ(s))` lies in the region `Re s ≥ 1 - c / ℒ(s)`. -/
private lemma le_of_one_sub_div_three_le {q : ℕ} [NeZero q] {c : ℝ} (hc : 0 ≤ c) {s : ℂ}
    (hs : 1 - c / 3 / Real.log (q * (|s.im| + 3)) ≤ s.re) :
    1 - c / Real.log (q * (|s.im| + 3)) ≤ s.re := by
  have := one_le_log_mul_abs_add_three (q := q) s.im
  have : c / 3 / Real.log (q * (|s.im| + 3)) ≤ c / Real.log (q * (|s.im| + 3)) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith

/-- Near the line `Re s = 1`: if every zero of `E_χ` within `2` of the height of `s`, other than
`β`, lies at distance at least `δ` from `s`, then
`‖E_χ′(s) / E_χ(s)‖ ≤ (A + B / δ) ℒ(s) + m / ‖s - β‖`, with `m` the order of `E_χ` at `β`. -/
private theorem exists_norm_logDeriv_entireLFunction_le_of_le_norm_sub :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s β : ℂ}
      {δ : ℝ}, 1 / 2 ≤ s.re → s.re ≤ 2 → χ.entireLFunction s ≠ 0 → 0 < δ →
      (∀ ρ : ℂ, χ.entireLFunction ρ = 0 → |ρ.im| ≤ |s.im| + 2 → ρ ≠ β → δ ≤ ‖s - ρ‖) →
      ‖logDeriv χ.entireLFunction s‖ ≤ (A + B / δ) * Real.log (q * (|s.im| + 3)) +
        analyticOrderNatAt χ.entireLFunction β / ‖s - β‖ := by
  obtain ⟨A, hA⟩ := entireLFunction_local_logDeriv (σ₀ := 2) (r := 3 / 2) (r' := 2)
    one_lt_two (by norm_num)
  obtain ⟨B, hB⟩ := exists_sum_divisor_entireLFunction_le 2 2
  refine ⟨|A|, |B|, abs_nonneg A, abs_nonneg B, fun {q} _ χ {s β δ} hs₁ hs₂ hE hδ hsep ↦ ?_⟩
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  -- The disc of radius `3 / 2` about `s₀ = 2 + i Im s` contains `s`.
  let s₀ : ℂ := 2 + s.im * I
  obtain ⟨hs₀, hs₀im⟩ : s₀.re = 2 ∧ s₀.im = s.im := by simp [s₀]
  have hss₀ : ‖s - s₀‖ ≤ 3 / 2 := by
    rw [← dist_eq_norm, Complex.dist_of_im_eq hs₀im.symm, hs₀, Real.dist_eq,
      abs_of_nonpos (by linarith)]
    linarith
  have hlog : Real.log (q * (|s₀.im| + 2)) ≤ Real.log (q * (|s.im| + 3)) := by
    rw [hs₀im]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlog' : 0 ≤ Real.log (q * (|s₀.im| + 2)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg s₀.im])
  set D := MeromorphicOn.divisor χ.entireLFunction (closedBall s₀ 2) with hD_def
  have hDan : AnalyticOnNhd ℂ χ.entireLFunction (closedBall s₀ 2) :=
    fun w _ ↦ χ.analyticAt_entireLFunction w
  have hD0 : ∀ ρ, 0 ≤ D ρ := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hDan
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hsplit := norm_finsum_div_sub_sub_div_sub_le hD0 hfin hδ fun ρ hρ hρβ ↦ by
    refine hsep ρ ((χ.analyticAt_entireLFunction ρ).apply_eq_zero_of_divisor_ne_zero hρ) ?_ hρβ
    have h := (abs_im_le_norm (ρ - s₀)).trans
      (mem_closedBall_iff_norm.mp (D.supportWithinDomain hρ))
    rw [sub_im, hs₀im] at h
    linarith [abs_sub_abs_le_abs_sub ρ.im s.im]
  have hcount : (∑ᶠ ρ, (D ρ : ℝ)) ≤ |B| * Real.log (q * (|s.im| + 3)) := by
    have hcast := map_finsum (Int.castRingHom ℝ) hfin
    simp only [eq_intCast] at hcast
    rw [← hcast]
    exact (hB χ hs₀).trans (mul_le_mul (le_abs_self B) hlog hlog' (abs_nonneg B))
  have hβ : (D β : ℝ) ≤ analyticOrderNatAt χ.entireLFunction β := by
    classical
    rw [hD_def, hDan.divisor_closedBall_apply β]
    split_ifs <;> simp
  calc ‖logDeriv χ.entireLFunction s‖
      ≤ ‖logDeriv χ.entireLFunction s - ∑ᶠ ρ, (D ρ : ℂ) / (s - ρ)‖ +
          ‖∑ᶠ ρ, (D ρ : ℂ) / (s - ρ) - (D β : ℂ) / (s - β)‖ + ‖(D β : ℂ) / (s - β)‖ := by
        refine le_of_eq_of_le ?_ norm_add₃_le
        congr 1
        ring
    _ ≤ |A| * Real.log (q * (|s.im| + 3)) + |B| * Real.log (q * (|s.im| + 3)) / δ +
          analyticOrderNatAt χ.entireLFunction β / ‖s - β‖ := by
        gcongr
        · exact (hA χ hs₀ hss₀ hE).trans (mul_le_mul (le_abs_self A) hlog hlog' (abs_nonneg A))
        · exact hsplit.trans (div_le_div_of_nonneg_right hcount hδ.le)
        · rw [norm_div, Complex.norm_intCast, abs_of_nonneg (Int.cast_nonneg (hD0 β))]
          exact div_le_div_of_nonneg_right hβ (norm_nonneg _)
    _ = _ := by ring

/-- If every zero of `E_χ` in the region `Re ρ ≥ 1 - c₀ / ℒ(ρ)` is `β`, then every other zero `ρ`
within `2` of the height of a point `s` of the region `Re s ≥ 1 - c₀ / (3 ℒ(s))` lies at distance
at least `c₀ / (3 ℒ(s))` from `s`. -/
private lemma div_le_norm_sub_of_forall_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {s β ρ : ℂ} (hs : 1 - c₀ / 3 / Real.log (q * (|s.im| + 3)) ≤ s.re)
    (hzero : ∀ ρ : ℂ, 1 - c₀ / Real.log (q * (|ρ.im| + 3)) ≤ ρ.re → χ.entireLFunction ρ = 0 →
      ρ = β)
    (hEρ : χ.entireLFunction ρ = 0) (him : |ρ.im| ≤ |s.im| + 2) (hρβ : ρ ≠ β) :
    c₀ / 3 / Real.log (q * (|s.im| + 3)) ≤ ‖s - ρ‖ := by
  have hout : ρ.re < 1 - c₀ / Real.log (q * (|ρ.im| + 3)) :=
    lt_of_not_ge fun h ↦ hρβ (hzero ρ h hEρ)
  have hLρ := log_mul_abs_add_three_le (q := q) him
  have hLρpos : 0 < Real.log (q * (|ρ.im| + 3)) :=
    zero_lt_one.trans_le (one_le_log_mul_abs_add_three ρ.im)
  have hL := one_le_log_mul_abs_add_three (q := q) s.im
  have hgap : 2 * (c₀ / 3 / Real.log (q * (|s.im| + 3))) ≤
      c₀ / Real.log (q * (|ρ.im| + 3)) := by
    rw [div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hLρpos]
    nlinarith
  calc _ ≤ s.re - ρ.re := by linarith
    _ = (s - ρ).re := (sub_re s ρ).symm
    _ ≤ ‖s - ρ‖ := re_le_norm _

/-- The core estimate. If every zero of `E_χ` in the region `Re ρ ≥ 1 - c₀ / ℒ(ρ)` is `β`, then on
`Re s ≥ 1 - c₀ / (3 ℒ(s))`, away from the zeros, `‖E_χ′(s) / E_χ(s)‖ ≤ C ℒ(s)² + m / ‖s - β‖`,
with `m` the order of `E_χ` at `β`; the term vanishes when `β` is not a zero. -/
private theorem exists_norm_logDeriv_entireLFunction_le_of_forall_eq {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₀' : c₀ ≤ Real.log 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s β : ℂ},
      1 - c₀ / 3 / Real.log (q * (|s.im| + 3)) ≤ s.re → χ.entireLFunction s ≠ 0 →
      (∀ ρ : ℂ, 1 - c₀ / Real.log (q * (|ρ.im| + 3)) ≤ ρ.re → χ.entireLFunction ρ = 0 →
        ρ = β) →
      ‖logDeriv χ.entireLFunction s‖ ≤
        C * Real.log (q * (|s.im| + 3)) ^ 2 +
          analyticOrderNatAt χ.entireLFunction β / ‖s - β‖ := by
  obtain ⟨A, B, hA, hB, hloc⟩ := exists_norm_logDeriv_entireLFunction_le_of_le_norm_sub
  let K := |1 - (logDeriv riemannZeta 2).re|
  refine ⟨A + 3 * B / c₀ + K, by positivity, fun {q} _ χ {s β} hs hE hzero ↦ ?_⟩
  set L := Real.log (q * (|s.im| + 3))
  have hL : 1 ≤ L := one_le_log_mul_abs_add_three s.im
  have hT : 0 ≤ (analyticOrderNatAt χ.entireLFunction β : ℝ) / ‖s - β‖ := by positivity
  have hAB : 0 ≤ (A + 3 * B / c₀) * L ^ 2 := by positivity
  have hKL : K ≤ K * L ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
  rcases le_or_gt 2 s.re with hs₂ | hs₂
  · have h := (χ.norm_logDeriv_entireLFunction_le_of_two_le_re hs₂).trans (le_abs_self _)
    nlinarith
  -- Here `Re s ≥ 5 / 6`, and the zeros other than `β` are at distance `c₀ / (3 L)` from `s`.
  have hcL : c₀ / 3 / L ≤ 1 / 6 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [log_three_le_log_mul_abs_add_three (q := q) s.im]
  have h := hloc χ (by linarith) hs₂.le hE (by positivity : 0 < c₀ / 3 / L)
    fun ρ hEρ him hρβ ↦ div_le_norm_sub_of_forall_eq χ hc₀ hs hzero hEρ him hρβ
  have hdiv : (A + B / (c₀ / 3 / L)) * L = A * L + 3 * B / c₀ * L ^ 2 := by
    field_simp
  have hAL : A * L ≤ A * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hA
  have hexp : (A + 3 * B / c₀ + K) * L ^ 2 = A * L ^ 2 + 3 * B / c₀ * L ^ 2 + K * L ^ 2 := by
    ring
  rw [hdiv] at h
  linarith [(by positivity : 0 ≤ K * L ^ 2)]

/-- The zeros of `E_χ` in the classical region of
`TauCeti.LFunctions.dirichletLFunction_zeroFreeRegion` are real and simple, occur only for real
nonprincipal characters, and there is at most one. -/
private theorem exists_entireLFunction_zero_im_eq_zero_and_unique :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ Real.log 3 / 2 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
        1 - c₀ / Real.log (q * (|ρ.im| + 3)) ≤ ρ.re → χ.entireLFunction ρ = 0 →
          ρ.im = 0 ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧ analyticOrderNatAt χ.entireLFunction ρ = 1 ∧
            ∀ ρ' : ℂ, 1 - c₀ / Real.log (q * (|ρ'.im| + 3)) ≤ ρ'.re →
              χ.entireLFunction ρ' = 0 → ρ' = ρ := by
  obtain ⟨c₀, hc₀, hc₀', hreg⟩ := dirichletLFunction_zeroFreeRegion
  refine ⟨c₀, hc₀, hc₀', fun q _ χ ρ hρ hEρ ↦ ?_⟩
  -- A zero of `E_χ` is a zero of positive order of `L(·, χ)`.
  have hpos {z : ℂ} (hz : χ.entireLFunction z = 0) : 0 < meromorphicOrderAt χ.LFunction z := by
    rcases eq_or_ne χ 1 with rfl | hχ
    · rw [entireLFunction_one] at hz
      have hz1 : z ≠ 1 := fun h ↦ LFunctionTrivChar₁_apply_one_ne_zero q (h ▸ hz)
      rw [LFunctionTrivChar₁_apply_of_ne_one q hz1] at hz
      exact (1 : DirichletCharacter ℂ q).meromorphicOrderAt_LFunction_pos_iff.2
        ⟨(mul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 hz1), .inl hz1⟩
    · rw [entireLFunction_of_ne_one hχ] at hz
      exact χ.meromorphicOrderAt_LFunction_pos_iff.2 ⟨hz, .inr hχ⟩
  obtain ⟨him, hsq, hχ, hord⟩ := (hreg q χ).1 ρ hρ (hpos hEρ)
  refine ⟨him, hsq, hχ, ?_, fun ρ' hρ' hEρ' ↦ (hreg q χ).2 ρ' ρ hρ' hρ (hpos hEρ') (hpos hEρ)⟩
  rw [entireLFunction_of_ne_one hχ]
  rw [(χ.analyticAt_LFunction (.inr hχ)).meromorphicOrderAt_eq] at hord
  cases h : analyticOrderAt χ.LFunction ρ with
  | top => simp [h] at hord
  | coe n =>
    simp only [h, ENat.map_natCast] at hord
    simp [analyticOrderNatAt, h, (by exact_mod_cast hord : n = 1)]

/-- **The logarithmic derivative in the classical zero-free region.** There are constants `c₀`,
`c₁` and `C₁`, with `0 < c₁ ≤ c₀ / 3`, with the following properties, for every Dirichlet
character `χ` modulo `q ≥ 1`, primitive or not, writing `ℒ(s) = log (q (|Im s| + 3))`.

* In the region `Re β ≥ 1 - c₀ / ℒ(β)` the function `E_χ` has at most one zero `β₁`, which is
  real and simple, and only for a real nonprincipal `χ`: the exceptional zero of `χ`.
* On the region `Re s ≥ 1 - c₁ / ℒ(s)`, away from `β₁`, `E_χ(s) ≠ 0` and
  `‖E_χ′(s) / E_χ(s)‖ ≤ C₁ ℒ(s)² + 1 / ‖s - β₁‖`, where the last term is present only when `χ`
  has an exceptional zero. -/
theorem exists_norm_logDeriv_entireLFunction_le :
    ∃ c₀ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ c₀ / 3 ∧ c₀ ≤ Real.log 3 / 2 ∧ 0 ≤ C₁ ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℂ),
        1 - c₀ / Real.log (q * (|β.im| + 3)) ≤ β.re → χ.entireLFunction β = 0 →
          β.im = 0 ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧ analyticOrderNatAt χ.entireLFunction β = 1 ∧
            ∀ ρ : ℂ, 1 - c₀ / Real.log (q * (|ρ.im| + 3)) ≤ ρ.re →
              χ.entireLFunction ρ = 0 → ρ = β) ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        1 - c₁ / Real.log (q * (|s.im| + 3)) ≤ s.re →
          ((∀ β : ℂ, 1 - c₀ / Real.log (q * (|β.im| + 3)) ≤ β.re → χ.entireLFunction β ≠ 0) →
            χ.entireLFunction s ≠ 0 ∧
              ‖logDeriv χ.entireLFunction s‖ ≤ C₁ * Real.log (q * (|s.im| + 3)) ^ 2) ∧
          ∀ β : ℂ, 1 - c₀ / Real.log (q * (|β.im| + 3)) ≤ β.re → χ.entireLFunction β = 0 →
            s ≠ β → χ.entireLFunction s ≠ 0 ∧
              ‖logDeriv χ.entireLFunction s‖ ≤
                C₁ * Real.log (q * (|s.im| + 3)) ^ 2 + 1 / ‖s - β‖ := by
  obtain ⟨c₀, hc₀, hc₀', hzero⟩ := exists_entireLFunction_zero_im_eq_zero_and_unique
  obtain ⟨C, hC, hbound⟩ := exists_norm_logDeriv_entireLFunction_le_of_forall_eq hc₀ hc₀'
  refine ⟨c₀, c₀ / 3, C, by positivity, le_rfl, hc₀', hC, hzero,
    fun q _ χ s hs ↦ ⟨fun hnone ↦ ?_, fun β hβ hEβ hsβ ↦ ?_⟩⟩
  · -- `s` lies in the wider region, where `E_χ` has no zero.
    have hEs := hnone s (le_of_one_sub_div_three_le hc₀.le hs)
    refine ⟨hEs, ?_⟩
    have h := hbound χ hs hEs (β := s) fun ρ hρ hEρ ↦ absurd hEρ (hnone ρ hρ)
    rwa [sub_self, norm_zero, div_zero, add_zero] at h
  · have hEs : χ.entireLFunction s ≠ 0 := by
      intro hEs
      exact hsβ ((hzero q χ β hβ hEβ).2.2.2.2 s (le_of_one_sub_div_three_le hc₀.le hs) hEs)
    refine ⟨hEs, ?_⟩
    have h := hbound χ hs hEs fun ρ hρ hEρ ↦ (hzero q χ β hβ hEβ).2.2.2.2 ρ hρ hEρ
    rwa [(hzero q χ β hβ hEβ).2.2.2.1, Nat.cast_one] at h

/-- On the box `‖s‖ ≤ e^l` with `q ≤ e^l` the scale `ℒ(s)` is at most `2 l + 2`. -/
private lemma log_mul_abs_add_three_le_two_mul_add_two {q : ℕ} {l : ℝ} (hl : 0 ≤ l)
    (hq : (q : ℝ) ≤ Real.exp l) (hq₀ : 0 < q) {s : ℂ} (hs : ‖s‖ ≤ Real.exp l) :
    Real.log (q * (|s.im| + 3)) ≤ 2 * l + 2 := by
  have he : (1 : ℝ) ≤ Real.exp l := Real.one_le_exp hl
  have he2 : 4 ≤ Real.exp 2 := by
    have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_one_gt_two]
  have hexp : Real.exp (2 * l + 2) = Real.exp l * (Real.exp l * Real.exp 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [Real.log_le_iff_le_exp (by positivity), hexp]
  refine mul_le_mul hq ?_ (by positivity) (Real.exp_pos l).le
  nlinarith [(abs_im_le_norm s).trans hs]

/-- The numerical inequalities behind the region of width `l⁻²⁵`: once `l` is at least `1`,
`4 / c₁` and `16 C₁ + 2 / κ`, the width `l⁻²⁵` is at most `c₁ / (2 l + 2)` and `κ / (2 l)`, and
`C₁ (2 l + 2)² + (2 / κ) l² ≤ 2 l²⁵`. -/
private lemma one_le_and_one_div_pow_le {c₁ κ C₁ l : ℝ} (hc₁ : 0 < c₁) (hκ : 0 < κ)
    (hC₁ : 0 ≤ C₁) (hl : max 1 (max (4 / c₁) (16 * C₁ + 2 / κ)) ≤ l) :
    1 ≤ l ∧ 1 / l ^ 25 ≤ c₁ / (2 * l + 2) ∧ 1 / l ^ 25 ≤ κ / (2 * l) ∧
      C₁ * (2 * l + 2) ^ 2 + 2 / κ * l ^ 2 ≤ 2 * l ^ 25 := by
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hl
  have hl4 : 4 ≤ c₁ * l := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
    rwa [div_le_iff₀ hc₁, mul_comm] at this
  have hlC : 16 * C₁ + 2 / κ ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
  have hl2κ : 2 ≤ κ * l := by
    have : 2 / κ ≤ l := by linarith [div_pos two_pos hκ]
    rwa [div_le_iff₀ hκ, mul_comm] at this
  have hp : l ^ 2 ≤ l ^ 25 := pow_le_pow_right₀ hl1 (by norm_num)
  have hp3 : l ^ 3 ≤ l ^ 25 := pow_le_pow_right₀ hl1 (by norm_num)
  refine ⟨hl1, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hp hc₁.le]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hp hκ.le]
  · have hl3 : (16 * C₁ + 2 / κ) * l ^ 2 ≤ l ^ 3 := by
      rw [pow_succ' l 2]
      exact mul_le_mul_of_nonneg_right hlC (by positivity)
    have : (2 * l + 2) ^ 2 ≤ 16 * l ^ 2 := by nlinarith
    nlinarith

/-- The common step of the two forms of the region of width `l⁻²⁵`: if the real zeros `β` in
`(0, 1)` of every real nonprincipal character modulo `q ≤ e^l` satisfy `κ / l ≤ 1 - β`, then for
all large `l`, depending on `κ` only, `E_χ` has no zero and `‖E_χ′ / E_χ‖ ≤ 2 l²⁵` on the region
`Re s ≥ 1 - l⁻²⁵`, `‖s‖ ≤ e^l`. -/
private theorem exists_entireLFunction_ne_zero_and_norm_logDeriv_le_of_div_le_one_sub {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ l₀ : ℝ, 1 ≤ l₀ ∧ ∀ l ≥ l₀, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (q : ℝ) ≤ Real.exp l →
      (χ ^ 2 = 1 → χ ≠ 1 → ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction β = 0 → κ / l ≤ 1 - β) →
      ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
        χ.entireLFunction s ≠ 0 ∧ ‖logDeriv χ.entireLFunction s‖ ≤ 2 * l ^ 25 := by
  obtain ⟨c₀, c₁, C₁, hc₁, -, hc₀', hC₁, hzero, hbound⟩ := exists_norm_logDeriv_entireLFunction_le
  refine ⟨max 1 (max (4 / c₁) (16 * C₁ + 2 / κ)), le_max_left _ _,
    fun l hl q _ χ hq hreal s hs hsn ↦ ?_⟩
  obtain ⟨hl1, hw₁, hw₂, hnum⟩ := one_le_and_one_div_pow_le hc₁ hκ hC₁ hl
  set L := Real.log (q * (|s.im| + 3))
  have hLl : L ≤ 2 * l + 2 :=
    log_mul_abs_add_three_le_two_mul_add_two (by linarith) hq (NeZero.pos q) hsn
  have hL1 : 1 ≤ L := one_le_log_mul_abs_add_three s.im
  have hreg : 1 - c₁ / L ≤ s.re := by
    have : c₁ / (2 * l + 2) ≤ c₁ / L := div_le_div_of_nonneg_left hc₁.le (by linarith) hLl
    linarith
  have hCL : C₁ * L ^ 2 ≤ C₁ * (2 * l + 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLl 2) hC₁
  have hl2 : 0 ≤ 2 / κ * l ^ 2 := by positivity
  by_cases hex : ∃ β : ℂ, 1 - c₀ / Real.log (q * (|β.im| + 3)) ≤ β.re ∧ χ.entireLFunction β = 0
  · obtain ⟨β, hβ, hEβ⟩ := hex
    obtain ⟨him, hsq, hχ, -, -⟩ := hzero q χ β hβ hEβ
    -- The exceptional zero is a real zero `β` in `(0, 1)` of `L(·, χ)`.
    have hβre : (β.re : ℂ) = β := Complex.ext (by simp) (by simp [him])
    have hβ1 : β.re < 1 := lt_of_not_ge fun h ↦ χ.entireLFunction_ne_zero_of_one_le_re h hEβ
    have hβ0 : 0 < β.re := by
      have h3 := log_three_le_log_mul_abs_add_three (q := q) β.im
      have : c₀ / Real.log (q * (|β.im| + 3)) ≤ 1 / 2 := by
        rw [div_le_iff₀ ((Real.log_pos (by norm_num : (1 : ℝ) < 3)).trans_le h3)]
        linarith
      linarith
    have hLβ : χ.LFunction β.re = 0 := by rwa [hβre, ← entireLFunction_of_ne_one hχ]
    have hgap := hreal hsq hχ β.re hβ0 hβ1 hLβ
    have hsep : κ / (2 * l) ≤ ‖s - β‖ := by
      have hhalf : κ / l = 2 * (κ / (2 * l)) := by field_simp
      calc κ / (2 * l) ≤ s.re - β.re := by linarith
        _ = (s - β).re := (sub_re s β).symm
        _ ≤ ‖s - β‖ := re_le_norm _
    have hsβ : s ≠ β := fun h ↦ by
      rw [h, sub_self, norm_zero] at hsep
      exact (not_le.2 (by positivity : 0 < κ / (2 * l))) hsep
    obtain ⟨hEs, hb⟩ := (hbound q χ s hreg).2 β hβ hEβ hsβ
    have hinv : 1 / ‖s - β‖ ≤ 2 / κ * l ^ 2 :=
      calc 1 / ‖s - β‖ ≤ 1 / (κ / (2 * l)) := one_div_le_one_div_of_le (by positivity) hsep
        _ = 2 / κ * l := by field_simp
        _ ≤ 2 / κ * l ^ 2 := by gcongr; nlinarith
    exact ⟨hEs, by linarith⟩
  · obtain ⟨hEs, hb⟩ := (hbound q χ s hreg).1 fun β hβ hEβ ↦ hex ⟨β, hβ, hEβ⟩
    exact ⟨hEs, by linarith⟩

/-- **The region of width `l⁻²⁵` from the classical region.** There is `l₁` such that for every
`l ≥ l₁`, every Dirichlet character `χ` modulo `q ≤ e^l`, primitive or not, such that `L(·, χ)`
has no zero in `[1 - 1 / l, 1)` when `χ` is real, and every `s` with `Re s ≥ 1 - l⁻²⁵` and
`‖s‖ ≤ e^l`: `E_χ(s) ≠ 0` and `‖E_χ′(s) / E_χ(s)‖ ≤ 2 l²⁵`. -/
theorem exists_entireLFunction_ne_zero_and_norm_logDeriv_le :
    ∃ l₁ : ℝ, ∀ l ≥ l₁, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (q : ℝ) ≤ Real.exp l →
      (χ ^ 2 = 1 → ∀ x : ℝ, 1 - 1 / l ≤ x → x < 1 → χ.LFunction x ≠ 0) →
      ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
        χ.entireLFunction s ≠ 0 ∧ ‖logDeriv χ.entireLFunction s‖ ≤ 2 * l ^ 25 := by
  obtain ⟨l₀, -, h⟩ := exists_entireLFunction_ne_zero_and_norm_logDeriv_le_of_div_le_one_sub
    one_pos
  refine ⟨l₀, fun l hl q _ χ hq hreal ↦ h l hl q χ hq fun hsq _ β _ hβ1 hLβ ↦ ?_⟩
  by_contra! hlt
  exact hreal hsq β (by linarith) hβ1 hLβ

/-- **The region of width `l⁻²⁵` under a uniform exclusion of Landau–Siegel zeros.** Let `c₂ > 0`
and suppose that every real zero `β ∈ (0, 1)` of `L(·, ψ)`, for every real primitive nonprincipal
Dirichlet character `ψ` of conductor `q' ≥ 3`, satisfies `(1 - β) log q' ≥ c₂`. Then there is
`l₂`, depending only on `c₂`, such that for every `l ≥ l₂`, every Dirichlet character `χ` modulo
`q ≤ e^l` and every `s` with `Re s ≥ 1 - l⁻²⁵` and `‖s‖ ≤ e^l`: `E_χ(s) ≠ 0` and
`‖E_χ′(s) / E_χ(s)‖ ≤ 2 l²⁵`. -/
theorem exists_entireLFunction_ne_zero_and_norm_logDeriv_le_of_le_one_sub_mul_log {c₂ : ℝ}
    (hc₂ : 0 < c₂)
    (hsiegel : ∀ (q' : ℕ) [NeZero q'] (ψ : DirichletCharacter ℂ q'), 3 ≤ q' → ψ.IsPrimitive →
      ψ ^ 2 = 1 → ψ ≠ 1 → ∀ β : ℝ, 0 < β → β < 1 → ψ.LFunction β = 0 →
        c₂ ≤ (1 - β) * Real.log q') :
    ∃ l₂ : ℝ, ∀ l ≥ l₂, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (q : ℝ) ≤ Real.exp l →
      ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
        χ.entireLFunction s ≠ 0 ∧ ‖logDeriv χ.entireLFunction s‖ ≤ 2 * l ^ 25 := by
  obtain ⟨l₀, hl₀, h⟩ := exists_entireLFunction_ne_zero_and_norm_logDeriv_le_of_div_le_one_sub hc₂
  refine ⟨l₀, fun l hl q _ χ hq ↦ h l hl q χ hq fun hsq hχ β hβ0 hβ1 hLβ ↦ ?_⟩
  -- The real zero `β` of `L(·, χ)` is a zero of the primitive character `ψ` inducing `χ`.
  have hψ : χ.primitiveCharacter ≠ 1 := (primitiveCharacter_eq_one_iff χ).not.2 hχ
  have hLψ : χ.primitiveCharacter.LFunction β = 0 :=
    (χ.LFunction_primitiveCharacter_eq_zero_iff (by simpa using hβ0) (.inl hψ)).2 hLβ
  have hkey := hsiegel χ.conductor χ.primitiveCharacter (three_le_level_of_ne_one hψ)
    χ.primitiveCharacter_isPrimitive (primitiveCharacter_pow_eq_one hsq) hψ β hβ0 hβ1 hLψ
  have hlog : Real.log χ.conductor ≤ l := by
    have hle : (χ.conductor : ℝ) ≤ q :=
      Nat.cast_le.2 (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
    have hpos : (0 : ℝ) < χ.conductor := Nat.cast_pos.2 (NeZero.pos _)
    exact (Real.log_le_log hpos hle).trans
      ((Real.log_le_iff_le_exp (hpos.trans_le hle)).2 hq)
  have hl : 0 < l := zero_lt_one.trans_le (hl₀.trans hl)
  rw [div_le_iff₀ hl]
  exact hkey.trans (mul_le_mul_of_nonneg_left hlog (by linarith))

end TauCeti.LFunctions
