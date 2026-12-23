/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NonlinearEquations.Secant
public import TauCeti.Analysis.Calculus.Newton
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.Deriv.Slope

/-!
# Examples for the Dennis–Moré condition

A sequence `x_{k+1} = x_k - B_k⁻¹ f (x_k)` converging to `x⋆` satisfies the *Dennis–Moré
condition* when `‖(B_k - f' x⋆) s_k‖ / ‖s_k‖ → 0` for the steps `s_k = x_{k+1} - x_k`. By the
characterization of Dennis and Moré, for invertible `f' x⋆` and `x_k ≠ x⋆` this condition holds
exactly when `f x⋆ = 0` and the convergence is superlinear. The examples here test both sides of
that equivalence on concrete sequences.

* **Newton's sequence.** With `B_k = f' (x_k)` the quotient is at most `‖f' (x_k) - f' x⋆‖`, so
  the condition holds as soon as `f'` is continuous at `x⋆`; near a point with invertible
  derivative the Newton iterates are eventually a sequence of this form with invertible `B_k`
  (`TauCeti.Examples.DennisMore.newtonSeq_dennisMore`).
* **A fixed matrix that is not the derivative.** For `f x = x + x²` on `ℝ` with `x⋆ = 0` and the
  constant `B_k = 2 = 2 f' (0)`, the iterates from `1 / 2` are
  `x_{k+1} = x_k (1 - x_k) / 2`: `1 / 2, 1 / 8, 7 / 128, 847 / 32768, …`. They converge to `0`,
  but the ratio of successive errors tends to `1 / 2`, so the convergence is only linear, and the
  Dennis–Moré quotient is `|2 - 1| = 1` for every `k`: neither side holds.
* **The secant method.** On `ℝ`, the secant method is the quasi-Newton method whose `B_k` is the
  slope of `f` between the last two iterates (`TauCeti.secantSeq_add_two_eq_sub_div_slope`). When
  the iterates are distinct and converge to a point where `f` is strictly differentiable (for
  instance where `f'` is continuous), these slopes converge to `f' x⋆`
  (`HasStrictDerivAt.tendsto_slope`), so the condition holds.
* **The condition does not force `B_k → f' x⋆`.** It constrains `B_k` only along the steps. On
  `ℝ × ℝ` let `f (x₁, x₂) = (x₁ + x₁², 2 x₂)`, so that `f' (0)` is `diag (1, 2)`, and take
  `B_k = 1` for every `k`. From `(1 / 2, 0)` the steps stay on the first axis, where `1` agrees
  with `f' (0)`: the iterates are `(-(1 / 2) ^ 2 ^ k, 0)` for `k ≥ 1`, they converge to `0`
  superlinearly, and the Dennis–Moré quotient is `0` for every `k`, although `B_k = 1 ≠ f' (0)`.

All declarations are in the namespace `TauCeti.Examples.DennisMore`.

## References

* J. E. Dennis, Jr., J. J. Moré, *A characterization of superlinear convergence and its
  application to quasi-Newton methods*, Math. Comp. 28 (1974), 549–560, Theorem 2.2.
* J. E. Dennis, Jr., J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Rev. 19
  (1977), 46–89, Theorem 3.1.
-/

public section

open Filter
open scoped Topology

namespace TauCeti.Examples.DennisMore

/-! ### Newton's sequence -/

section Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Newton's sequence satisfies the Dennis–Moré condition.** Let `E` be complete, let `f` have
derivative `f' x` at every `x` near `x⋆`, with `f'` continuous at `x⋆` and `f' x⋆` invertible, and
let the Newton iterates from `x₀` converge to `x⋆`. Then they are eventually of the form
`x_{k+1} = x_k - B_k⁻¹ f (x_k)` with `B_k = f' (x_k)` invertible, and they satisfy
`‖(B_k - f' x⋆) s_k‖ / ‖s_k‖ → 0`: this quotient is at most `‖f' (x_k) - f' x⋆‖`, which tends to
`0` by continuity of `f'`. When `f x⋆ = 0`, `TauCeti.newtonSeq_superlinear` gives a ball of
starting points from which the Newton iterates converge to `x⋆`, superlinearly. -/
theorem newtonSeq_dennisMore [CompleteSpace E] {f : E → F} {f' : E → E →L[ℝ] F} {xStar x₀ : E}
    (hf : ∀ᶠ x in 𝓝 xStar, HasFDerivAt f (f' x) x) (hf' : ContinuousAt f' xStar)
    (hinv : (f' xStar).IsInvertible) (hx : Tendsto (newtonSeq f x₀) atTop (𝓝 xStar)) :
    (∀ᶠ k in atTop, (f' (newtonSeq f x₀ k)).IsInvertible ∧
      newtonSeq f x₀ (k + 1) =
        newtonSeq f x₀ k - (f' (newtonSeq f x₀ k)).inverse (f (newtonSeq f x₀ k))) ∧
    Tendsto (fun k ↦ ‖(f' (newtonSeq f x₀ k) - f' xStar)
        (newtonSeq f x₀ (k + 1) - newtonSeq f x₀ k)‖ /
      ‖newtonSeq f x₀ (k + 1) - newtonSeq f x₀ k‖) atTop (𝓝 0) := by
  have hB : Tendsto (fun k ↦ ‖f' (newtonSeq f x₀ k) - f' xStar‖) atTop (𝓝 0) := by
    simpa using ((hf'.tendsto.comp hx).sub_const (f' xStar)).norm
  refine ⟨?_, squeeze_zero (fun _ ↦ by positivity)
    (fun _ ↦ ContinuousLinearMap.ratio_le_opNorm _ _) hB⟩
  filter_upwards [hx.eventually (hf.and (hf'.eventually hinv.eventually_nhds))] with k ⟨hd, hk⟩
  exact ⟨hk, by rw [newtonSeq_succ, newtonMap_def, hd.fderiv]⟩

end Newton

/-! ### A fixed matrix that is not the derivative -/

section Chord

/-- The scalar map `x ↦ x + x²`, with the zero `0` and `f' (0) = 1`. -/
def addSq (x : ℝ) : ℝ := x + x ^ 2

/-- The formula for `addSq`. -/
@[simp]
theorem addSq_apply (x : ℝ) : addSq x = x + x ^ 2 := by
  simp [addSq]

/-- The derivative of `x ↦ x + x²` is `1 + 2 x`. -/
theorem hasDerivAt_addSq (x : ℝ) : HasDerivAt addSq (1 + 2 * x) x := by
  rw [show addSq = fun x ↦ x + x ^ 2 from funext addSq_apply]
  exact ((hasDerivAt_id' x).add (hasDerivAt_pow 2 x)).congr_deriv (by ring)

/-- The derivative of `x ↦ x + x²` at its zero `0` is `1`. -/
theorem deriv_addSq_zero : deriv addSq 0 = 1 := by
  simpa using (hasDerivAt_addSq 0).deriv

/-- The iterates `x_{k+1} = x_k - 2⁻¹ f (x_k)` of `f = addSq` from `1 / 2`, with the constant
matrix `B_k = 2`, twice the derivative `f' (0) = 1` at the zero. -/
noncomputable def chordSeq : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => chordSeq k - 2⁻¹ * addSq (chordSeq k)

/-- `chordSeq` starts at `1 / 2`. -/
@[simp]
theorem chordSeq_zero : chordSeq 0 = 1 / 2 := by
  simp [chordSeq]

/-- The recursion of `chordSeq`: `x_{k+1} = x_k - 2⁻¹ addSq (x_k)`. -/
theorem chordSeq_succ (k : ℕ) : chordSeq (k + 1) = chordSeq k - 2⁻¹ * addSq (chordSeq k) := by
  rw [chordSeq]

/-- The recursion of `chordSeq` in factored form: `x_{k+1} = x_k (1 - x_k) / 2`. -/
theorem chordSeq_succ_eq_mul (k : ℕ) : chordSeq (k + 1) = chordSeq k * (1 - chordSeq k) / 2 := by
  rw [chordSeq_succ, addSq_apply]
  ring

/-- The first iterates of `chordSeq` are `1 / 8`, `7 / 128` and `847 / 32768`. -/
theorem chordSeq_one_two_three :
    chordSeq 1 = 1 / 8 ∧ chordSeq 2 = 7 / 128 ∧ chordSeq 3 = 847 / 32768 := by
  have h1 : chordSeq 1 = 1 / 8 := by rw [chordSeq_succ_eq_mul, chordSeq_zero]; norm_num
  have h2 : chordSeq 2 = 7 / 128 := by rw [chordSeq_succ_eq_mul, h1]; norm_num
  exact ⟨h1, h2, by rw [chordSeq_succ_eq_mul, h2]; norm_num⟩

/-- The iterates of `chordSeq` are positive and at most `(1 / 2) ^ (k + 1)`. -/
theorem chordSeq_pos_and_le (k : ℕ) : 0 < chordSeq k ∧ chordSeq k ≤ (1 / 2) ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨hpos, hle⟩ := ih
    have hhalf : chordSeq k ≤ 1 / 2 := hle.trans (pow_le_of_le_one (by norm_num) (by norm_num)
      (Nat.succ_ne_zero k))
    rw [chordSeq_succ_eq_mul, pow_succ]
    constructor
    · have : 0 < 1 - chordSeq k := by linarith
      positivity
    · nlinarith

/-- The iterates of `chordSeq` converge to the zero `0` of `addSq`. -/
theorem tendsto_chordSeq : Tendsto chordSeq atTop (𝓝 0) :=
  squeeze_zero (fun k ↦ (chordSeq_pos_and_le k).1.le) (fun k ↦ (chordSeq_pos_and_le k).2)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1))

/-- The ratio of successive errors of `chordSeq` is `(1 - x_k) / 2`. -/
theorem chordSeq_succ_div (k : ℕ) : chordSeq (k + 1) / chordSeq k = (1 - chordSeq k) / 2 := by
  rw [chordSeq_succ_eq_mul, div_eq_iff (chordSeq_pos_and_le k).1.ne']
  ring

/-- The ratio of successive errors of `chordSeq` tends to `1 / 2`: the convergence is linear. -/
theorem tendsto_chordSeq_succ_div :
    Tendsto (fun k ↦ chordSeq (k + 1) / chordSeq k) atTop (𝓝 (1 / 2)) := by
  simp_rw [chordSeq_succ_div]
  simpa using (tendsto_chordSeq.const_sub 1).div_const 2

/-- The convergence of `chordSeq` to `0` is not superlinear. -/
theorem not_tendsto_abs_chordSeq_succ_div_abs :
    ¬ Tendsto (fun k ↦ |chordSeq (k + 1)| / |chordSeq k|) atTop (𝓝 0) := by
  intro h
  have h' : Tendsto (fun k ↦ |chordSeq (k + 1)| / |chordSeq k|) atTop (𝓝 (1 / 2)) := by
    refine tendsto_chordSeq_succ_div.congr fun k ↦ ?_
    rw [abs_of_pos (chordSeq_pos_and_le _).1, abs_of_pos (chordSeq_pos_and_le _).1]
  norm_num at h'
  exact absurd (tendsto_nhds_unique h h') (by norm_num)

/-- The steps of `chordSeq` are nonzero: the iterates strictly decrease. -/
theorem chordSeq_succ_lt (k : ℕ) : chordSeq (k + 1) < chordSeq k := by
  rw [chordSeq_succ, addSq_apply]
  have := (chordSeq_pos_and_le k).1
  nlinarith

/-- The Dennis–Moré quotient of `chordSeq` is `|2 - f' (0)| = 1` at every step. -/
theorem dennisMore_quotient_chordSeq (k : ℕ) :
    |(2 - deriv addSq 0) * (chordSeq (k + 1) - chordSeq k)| / |chordSeq (k + 1) - chordSeq k| =
      1 := by
  have hs : chordSeq (k + 1) - chordSeq k ≠ 0 := sub_ne_zero.2 (chordSeq_succ_lt k).ne
  rw [deriv_addSq_zero]
  norm_num [abs_ne_zero.2 hs]

/-- The Dennis–Moré condition fails for `chordSeq`. -/
theorem not_tendsto_dennisMore_quotient_chordSeq :
    ¬ Tendsto (fun k ↦ |(2 - deriv addSq 0) * (chordSeq (k + 1) - chordSeq k)| /
      |chordSeq (k + 1) - chordSeq k|) atTop (𝓝 0) := by
  simp_rw [dennisMore_quotient_chordSeq]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end Chord

/-! ### The secant method -/

/-- **The secant method satisfies the Dennis–Moré condition.** Let `f` have strict derivative
`f'` at `x⋆` (for instance, a derivative near `x⋆` that is continuous at `x⋆`), and let the
secant iterates `x_k` converge to `x⋆` with `x_k ≠ x_{k+1}` for all large `k`. The secant method
is the quasi-Newton method `x_{k+2} = x_{k+1} - B_k⁻¹ f (x_{k+1})` whose `B_k` is the slope of `f`
between `x_k` and `x_{k+1}`; these slopes converge to `f'`, and hence the Dennis–Moré quotient
`|(B_k - f') s_{k+1}| / |s_{k+1}|` tends to `0`. -/
theorem secantSeq_dennisMore {f : ℝ → ℝ} {f' xStar x₀ x₁ : ℝ} (hf : HasStrictDerivAt f f' xStar)
    (hx : Tendsto (secantSeq f x₀ x₁) atTop (𝓝 xStar))
    (hne : ∀ᶠ k in atTop, secantSeq f x₀ x₁ k ≠ secantSeq f x₀ x₁ (k + 1)) :
    (∀ k, secantSeq f x₀ x₁ (k + 2) = secantSeq f x₀ x₁ (k + 1) -
      (slope f (secantSeq f x₀ x₁ k) (secantSeq f x₀ x₁ (k + 1)))⁻¹ *
        f (secantSeq f x₀ x₁ (k + 1))) ∧
    Tendsto (fun k ↦ slope f (secantSeq f x₀ x₁ k) (secantSeq f x₀ x₁ (k + 1))) atTop (𝓝 f') ∧
    Tendsto (fun k ↦ |(slope f (secantSeq f x₀ x₁ k) (secantSeq f x₀ x₁ (k + 1)) - f') *
        (secantSeq f x₀ x₁ (k + 2) - secantSeq f x₀ x₁ (k + 1))| /
      |secantSeq f x₀ x₁ (k + 2) - secantSeq f x₀ x₁ (k + 1)|) atTop (𝓝 0) := by
  set x := secantSeq f x₀ x₁
  have hslope : Tendsto (fun k ↦ slope f (x k) (x (k + 1))) atTop (𝓝 f') :=
    hf.tendsto_slope.comp <| tendsto_inf.2
      ⟨hx.prodMk_nhds (hx.comp (tendsto_add_atTop_nat 1)), tendsto_principal.2 hne⟩
  refine ⟨fun k ↦ (secantSeq_add_two_eq_sub_div_slope f x₀ x₁ k).trans (by rw [inv_mul_eq_div]),
    hslope, ?_⟩
  have hB : Tendsto (fun k ↦ |slope f (x k) (x (k + 1)) - f'|) atTop (𝓝 0) := by
    simpa using (hslope.sub_const f').abs
  refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hB
  rw [abs_mul, mul_div_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) (div_self_le_one _)

/-! ### The condition does not force `B_k → f' x⋆` -/

section Plane

/-- The map `(x₁, x₂) ↦ (x₁ + x₁², 2 x₂)` on `ℝ × ℝ`, with the zero `0`. -/
def planeMap (x : ℝ × ℝ) : ℝ × ℝ := (addSq x.1, 2 * x.2)

/-- The formula for `planeMap`. -/
@[simp]
theorem planeMap_apply (x : ℝ × ℝ) : planeMap x = (x.1 + x.1 ^ 2, 2 * x.2) := by
  simp [planeMap]

/-- The derivative `diag (1 + 2 x₁, 2)` of `planeMap` at `x`. -/
noncomputable def planeDeriv (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((1 + 2 * x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- `planeDeriv x` sends `v` to `((1 + 2 x₁) v₁, 2 v₂)`. -/
@[simp]
theorem planeDeriv_apply (x v : ℝ × ℝ) : planeDeriv x v = ((1 + 2 * x.1) * v.1, 2 * v.2) := by
  simp [planeDeriv]

/-- `planeDeriv x` is the derivative of `planeMap` at `x`. -/
theorem hasFDerivAt_planeMap (x : ℝ × ℝ) : HasFDerivAt planeMap (planeDeriv x) x := by
  have h1 :=
    HasDerivAt.comp_hasFDerivAt x (hasDerivAt_addSq x.1) (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_smul (2 : ℝ)
  convert h1.prodMk h2 using 1
  · funext y
    simp [planeMap, addSq]
  · rw [planeDeriv]

/-- The derivative of `planeMap` is continuous. -/
theorem continuous_planeDeriv : Continuous planeDeriv :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (by fun_prop :
    Continuous fun x : ℝ × ℝ ↦ ((1 + 2 * x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ,
      (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The derivative of `planeMap` at its zero is not the identity, since it doubles the second
coordinate. -/
theorem planeDeriv_zero_ne_id : planeDeriv 0 ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  intro h
  have := congrArg Prod.snd (DFunLike.congr_fun h (0, 1))
  norm_num at this

/-- The iterates `x_{k+1} = x_k - B_k⁻¹ planeMap (x_k)` from `(1 / 2, 0)` with `B_k = 1` for
every `k`. -/
noncomputable def planeSeq : ℕ → ℝ × ℝ
  | 0 => (1 / 2, 0)
  | k + 1 => planeSeq k - planeMap (planeSeq k)

/-- `planeSeq` starts at `(1 / 2, 0)`. -/
@[simp]
theorem planeSeq_zero : planeSeq 0 = (1 / 2, 0) := by
  simp [planeSeq]

/-- `planeSeq` is the quasi-Newton sequence with `B_k = 1`. -/
theorem planeSeq_succ (k : ℕ) :
    planeSeq (k + 1) =
      planeSeq k - (ContinuousLinearMap.id ℝ (ℝ × ℝ)).inverse (planeMap (planeSeq k)) := by
  rw [ContinuousLinearMap.inverse_id]
  rfl

/-- The iterates of `planeSeq` after the first are `(-(1 / 2) ^ 2 ^ k, 0)`. -/
theorem planeSeq_succ_eq (k : ℕ) : planeSeq (k + 1) = (-(1 / 2) ^ 2 ^ (k + 1), 0) := by
  induction k with
  | zero => ext <;> simp [planeSeq]
  | succ k ih =>
    rw [show planeSeq (k + 1 + 1) = planeSeq (k + 1) - planeMap (planeSeq (k + 1)) from rfl, ih]
    ext <;> simp [pow_succ _ (k + 1), pow_mul]

/-- The error of `planeSeq` at step `k` is `(1 / 2) ^ 2 ^ k`. -/
theorem norm_planeSeq (k : ℕ) : ‖planeSeq k‖ = (1 / 2) ^ 2 ^ k := by
  cases k with
  | zero => simp [Prod.norm_def]
  | succ k => simp [planeSeq_succ_eq, Prod.norm_def]

/-- The iterates of `planeSeq` never reach the zero `0` of `planeMap`. -/
theorem planeSeq_ne_zero (k : ℕ) : planeSeq k ≠ 0 := by
  rw [← norm_pos_iff, norm_planeSeq]
  positivity

/-- The iterates of `planeSeq` converge to `0`. -/
theorem tendsto_planeSeq : Tendsto planeSeq atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  simp_rw [norm_planeSeq]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- The convergence of `planeSeq` to `0` is superlinear: the ratio of successive errors is
`(1 / 2) ^ 2 ^ k`. -/
theorem tendsto_norm_planeSeq_succ_div_norm :
    Tendsto (fun k ↦ ‖planeSeq (k + 1)‖ / ‖planeSeq k‖) atTop (𝓝 0) := by
  have h (k : ℕ) : ‖planeSeq (k + 1)‖ / ‖planeSeq k‖ = ‖planeSeq k‖ := by
    rw [norm_planeSeq, norm_planeSeq, pow_succ, pow_mul, sq, mul_self_div_self]
  simp_rw [h]
  simpa using tendsto_planeSeq.norm

/-- Along the steps of `planeSeq`, `B_k = 1` agrees with `planeDeriv 0`, so the Dennis–Moré
quotient is `0` at every step, although `B_k ≠ planeDeriv 0`
(`TauCeti.Examples.DennisMore.planeDeriv_zero_ne_id`). -/
theorem dennisMore_quotient_planeSeq (k : ℕ) :
    ‖(ContinuousLinearMap.id ℝ (ℝ × ℝ) - planeDeriv 0) (planeSeq (k + 1) - planeSeq k)‖ /
      ‖planeSeq (k + 1) - planeSeq k‖ = 0 := by
  have h : (planeSeq (k + 1) - planeSeq k).2 = 0 := by
    cases k with
    | zero => simp [planeSeq_succ_eq]
    | succ k => simp [planeSeq_succ_eq]
  have h0 : (ContinuousLinearMap.id ℝ (ℝ × ℝ) - planeDeriv 0) (planeSeq (k + 1) - planeSeq k) =
      0 := by
    ext <;> simp [h]
  rw [h0, norm_zero, zero_div]

end Plane

end TauCeti.Examples.DennisMore
