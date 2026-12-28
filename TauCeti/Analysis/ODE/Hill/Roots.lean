/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import TauCeti.Analysis.ODE.Hill.Floquet
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.ODE.Hill.Band
import TauCeti.Analysis.ODE.Hill.Variation

/-!
# The roots of `Δ(λ) - t` for `-2 ≤ t ≤ 2`

Let `Q : ℝ → ℝ` be continuous and let `Δ(λ) = w_I(π, λ) + w_II′(π, λ)` be the discriminant of
Hill's equation `w′′ + (λ + Q(x)) w = 0` (`TauCeti.hillDiscriminant`), an entire function of
`λ`. The periodic and antiperiodic eigenvalues are the roots of `Δ - 2` and `Δ + 2`, and the band
functions are read off from the roots of `Δ - 2 cos πν`. This file proves that all these roots
are real and gives their multiplicities:

* for real `t` with `|t| ≤ 2`, every complex root of `Δ - t` is real; the reason is that a
  multiplier `ρ` of modulus one makes the boundary term in Green's identity vanish, so that
  `(λ - conj λ) ∫₀^π |w|² = 0` for the corresponding solution `w`;
* for `|t| < 2` the roots of `Δ - t` are simple;
* for `t = ±2` they are at most double, and a root is double iff the monodromy matrix is `±I`,
  that is, for `π`-periodic `Q`, iff all solutions are `π`-periodic (resp. `π`-antiperiodic).

The multiplicities are those of `analyticOrderAt`. They come from the monotonicity of `Δ` on the
real axis (`TauCeti.hillDiscriminant_band`) once the roots are known to be real.

## Main results

* `TauCeti.IsHillSolution.im_eq_zero_of_norm_eq_one`: if a nonzero solution has Cauchy data at
  `π` equal to `ρ` times those at `0`, with `‖ρ‖ = 1`, then `λ` is real.
* `TauCeti.im_eq_zero_of_hillDiscriminant_eq_ofReal`: if `Δ(λ) = t` with `t` real and
  `|t| ≤ 2`, then `λ` is real.
* `TauCeti.deriv_hillDiscriminant_eq_zero_iff`: at a root of `Δ² - 4`, `Δ′(λ) = 0` iff the
  monodromy matrix is `±I`.
* `TauCeti.analyticOrderAt_hillDiscriminant_sub_eq_one`: for `|t| < 2` the roots of `Δ - t` are
  simple.
* `TauCeti.analyticOrderAt_hillDiscriminant_sub_le_two`: for `|t| ≤ 2` the roots of `Δ - t`
  have order at most `2`.
* `TauCeti.analyticOrderAt_hillDiscriminant_sub_eq_two_iff`: for `c = ±2`, a root of `Δ - c` is
  double iff the monodromy matrix is `(c/2) I`;
  `TauCeti.analyticOrderAt_hillDiscriminant_sub_two_eq_two_iff` and
  `TauCeti.analyticOrderAt_hillDiscriminant_add_two_eq_two_iff`: for `π`-periodic `Q`, a root of
  `Δ - 2` (resp. `Δ + 2`) is double iff every solution is `π`-periodic (resp.
  `π`-antiperiodic).

## References

* B. M. Levitan, I. S. Sargsjan, *Sturm–Liouville and Dirac Operators*, Mathematics and its
  Applications (Soviet Series) 59, Kluwer, 1991, §1.4, Lemma 1.4.1 and the proof of
  Theorem 1.4.1, pp. 18–21.
* NIST Digital Library of Mathematical Functions, §28.29, <https://dlmf.nist.gov/28.29>.
-/

public section

open Complex Matrix
open scoped Real

namespace TauCeti

variable {Q : ℝ → ℝ} {lam : ℂ} {w : ℝ → ℂ}

/-! ### Reality of the roots -/

/-- **Unimodular multipliers force real `λ`.** For continuous `Q`, if a nonzero solution of
Hill's equation has `w(π) = ρ w(0)` and `w′(π) = ρ w′(0)` with `‖ρ‖ = 1`, then `λ` is real. No
periodicity of `Q` is needed. -/
theorem IsHillSolution.im_eq_zero_of_norm_eq_one (hQ : Continuous Q)
    (hw : IsHillSolution Q lam w) (hw0 : w ≠ 0) {ρ : ℂ} (hρ : ‖ρ‖ = 1)
    (h₀ : w π = ρ * w 0) (h₁ : deriv w π = ρ * deriv w 0) : lam.im = 0 := by
  -- Green's identity for `conj w` (a solution at `conj λ`) and `w`; the boundary term is
  -- `(|ρ|² - 1)` times the value at `0`, so it vanishes.
  have key := hw.star.wronskian_sub_wronskian_eq_integral hw 0 π
  have hd : deriv (fun x ↦ Star.star (w x)) = fun x ↦ Star.star (deriv w x) :=
    deriv.star' (f := w)
  have hρρ : Star.star ρ * ρ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hρ]
    simp
  have hint : (∫ x in (0 : ℝ)..π, Star.star (w x) * w x) =
      ((∫ x in (0 : ℝ)..π, ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [Complex.conj_mul']
  simp only [hd, h₀, h₁, star_mul, hint] at key
  have hzero : (Star.star lam - lam) * ((∫ x in (0 : ℝ)..π, ‖w x‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [← key]
    linear_combination (Star.star (w 0) * deriv w 0 - Star.star (deriv w 0) * w 0) * hρρ
  have hne : ((∫ x in (0 : ℝ)..π, ‖w x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (hw.integral_norm_sq_pos hQ hw0 Real.pi_pos).ne'
  have h := congrArg Complex.im ((mul_eq_zero.1 hzero).resolve_right hne)
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at h
  linarith

/-- **The roots of `Δ - t` are real for `|t| ≤ 2`** (Levitan–Sargsjan, Lemma 1.4.1). For
continuous `Q`, if `Δ(λ) = t` with `t` real and `|t| ≤ 2`, then `λ` is real. In particular the
roots of `Δ - 2` and `Δ + 2` (the periodic and antiperiodic eigenvalues) and those of
`Δ - 2 cos πν` for real `ν` are real. No periodicity of `Q` is needed. -/
theorem im_eq_zero_of_hillDiscriminant_eq_ofReal (hQ : Continuous Q) {t : ℝ} (ht : |t| ≤ 2)
    (h : hillDiscriminant Q lam = t) : lam.im = 0 := by
  -- `ρ = e^{iθ}` with `2 cos θ = t` is a multiplier of modulus one.
  set θ := Real.arccos (t / 2)
  have hcos : Real.cos θ = t / 2 :=
    Real.cos_arccos (by linarith [(abs_le.1 ht).1]) (by linarith [(abs_le.1 ht).2])
  have hρ : cexp (θ * I) ^ 2 - hillDiscriminant Q lam * cexp (θ * I) + 1 = 0 := by
    have h2 : hillDiscriminant Q lam = cexp (θ * I) + cexp (-θ * I) := by
      rw [h, ← Complex.two_cos, ← Complex.ofReal_cos, hcos]
      push_cast
      ring
    have hinv : cexp (-θ * I) * cexp (θ * I) = 1 := by
      rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    rw [h2]
    linear_combination (-1 : ℂ) * hinv
  obtain ⟨w, hw, hw0, h₀, h₁⟩ := (exists_hillSolution_pi_eq_mul_iff hQ lam _).2 hρ
  exact hw.im_eq_zero_of_norm_eq_one hQ hw0 (Complex.norm_exp_ofReal_mul_I θ) h₀ h₁

/-- A root of `Δ - t` with `t` real and `|t| ≤ 2` is a real number. -/
private theorem exists_ofReal_eq_of_hillDiscriminant_eq (hQ : Continuous Q) {t : ℝ}
    (ht : |t| ≤ 2) (h : hillDiscriminant Q lam = t) : ∃ r : ℝ, (r : ℂ) = lam :=
  ⟨lam.re, Complex.ext (by simp) (by simp [im_eq_zero_of_hillDiscriminant_eq_ofReal hQ ht h])⟩

/-- A root of `Δ² - 4` is a root of `Δ - t` for `t = 2` or `t = -2`. -/
private theorem exists_eq_ofReal_of_sq_eq_four {c : ℂ} (hc : c ^ 2 = 4) :
    ∃ t : ℝ, |t| = 2 ∧ c = t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hc.trans (by norm_num : (4 : ℂ) = 2 ^ 2)) with h | h
  · exact ⟨2, by norm_num, by simpa using h⟩
  · exact ⟨-2, by norm_num, by simpa using h⟩

/-! ### Multiplicities -/

/-- Where the monodromy matrix is scalar, `Δ′(λ) = 0`. Together with
`TauCeti.hillMonodromy_eq_smul_of_deriv_hillDiscriminant_eq_zero` this characterises the
critical points of `Δ` on the levels `Δ = ±2` (`TauCeti.deriv_hillDiscriminant_eq_zero_iff`). -/
theorem deriv_hillDiscriminant_eq_zero_of_hillMonodromy_eq_smul (hQ : Continuous Q) {s : ℂ}
    (hM : hillMonodromy Q lam = s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    deriv (hillDiscriminant Q) lam = 0 := by
  have hM' i j := congrFun (congrFun hM i) j
  simp only [hillMonodromy_def] at hM'
  have e00 : hillWI Q lam π = s := by simpa using hM' 0 0
  have e01 : hillWII Q lam π = 0 := by simpa using hM' 0 1
  have e10 : deriv (hillWI Q lam) π = 0 := by simpa using hM' 1 0
  have e11 : deriv (hillWII Q lam) π = s := by simpa using hM' 1 1
  rw [(hasDerivAt_hillDiscriminant hQ lam).deriv, e00, e01, e10, e11]
  ring

/-- **Critical points on `Δ = ±2`.** For continuous `Q` and a root `λ` of `Δ² - 4`,
`Δ′(λ) = 0` iff the monodromy matrix is `±I`, the sign being that of `Δ(λ)`. -/
theorem deriv_hillDiscriminant_eq_zero_iff (hQ : Continuous Q)
    (h : hillDiscriminant Q lam ^ 2 = 4) :
    deriv (hillDiscriminant Q) lam = 0 ↔
      hillMonodromy Q lam = (hillDiscriminant Q lam / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨fun hd ↦ ?_, deriv_hillDiscriminant_eq_zero_of_hillMonodromy_eq_smul hQ⟩
  obtain ⟨t, ht, hct⟩ := exists_eq_ofReal_of_sq_eq_four h
  obtain ⟨r, rfl⟩ := exists_ofReal_eq_of_hillDiscriminant_eq hQ ht.le hct
  exact hillMonodromy_eq_smul_of_deriv_hillDiscriminant_eq_zero hQ h hd

/-- The derivatives of `μ ↦ Δ(μ) - c` of positive order are those of `Δ`. -/
private theorem iteratedDeriv_succ_hillDiscriminant_sub (c : ℂ) (n : ℕ) :
    iteratedDeriv (n + 1) (fun μ ↦ hillDiscriminant Q μ - c) =
      iteratedDeriv (n + 1) (hillDiscriminant Q) := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  congr 1
  exact funext fun μ ↦ deriv_sub_const c

/-- **Simple roots inside the bands.** For continuous `Q` and real `t` with `|t| < 2`, every root
of `Δ - t` is simple. -/
theorem analyticOrderAt_hillDiscriminant_sub_eq_one (hQ : Continuous Q) {t : ℝ} (ht : |t| < 2)
    (h : hillDiscriminant Q lam = t) :
    analyticOrderAt (fun μ ↦ hillDiscriminant Q μ - t) lam = 1 := by
  obtain ⟨r, rfl⟩ := exists_ofReal_eq_of_hillDiscriminant_eq hQ ht.le h
  have han : AnalyticAt ℂ (hillDiscriminant Q) (r : ℂ) :=
    (differentiable_hillDiscriminant hQ).analyticAt _
  rw [← h]
  refine han.analyticOrderAt_sub_eq_one_of_deriv_ne_zero
    (deriv_hillDiscriminant_ne_zero_of_norm_lt_two hQ ?_)
  rwa [h, Complex.norm_real, Real.norm_eq_abs]

/-- **Roots of order at most two.** For continuous `Q` and real `t` with `|t| ≤ 2`, every root
of `Δ - t` has order at most `2`. -/
theorem analyticOrderAt_hillDiscriminant_sub_le_two (hQ : Continuous Q) {t : ℝ} (ht : |t| ≤ 2) :
    analyticOrderAt (fun μ ↦ hillDiscriminant Q μ - t) lam ≤ 2 := by
  by_cases h : hillDiscriminant Q lam = t
  swap
  · rw [(analyticOrderAt_eq_zero (f := fun μ ↦ hillDiscriminant Q μ - t)).2
      (Or.inr (sub_ne_zero.2 h))]
    exact zero_le
  obtain ⟨r, rfl⟩ := exists_ofReal_eq_of_hillDiscriminant_eq hQ ht h
  have han : AnalyticAt ℂ (fun μ ↦ hillDiscriminant Q μ - t) (r : ℂ) :=
    ((differentiable_hillDiscriminant hQ).sub_const _).analyticAt _
  by_contra h3
  have h3 : ((3 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun μ ↦ hillDiscriminant Q μ - t) (r : ℂ) := by
    exact_mod_cast Order.add_one_le_of_lt (not_le.1 h3)
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han] at h3
  have hd : deriv (hillDiscriminant Q) r = 0 := by
    simpa [iteratedDeriv_succ_hillDiscriminant_sub] using h3 1 (by norm_num)
  have hd2 : iteratedDeriv 2 (hillDiscriminant Q) r = 0 := by
    simpa [iteratedDeriv_succ_hillDiscriminant_sub] using h3 2 (by norm_num)
  -- `Δ′(r) = 0` puts `r` on the level `Δ = ±2`, where `Δ′′(r) ≠ 0`.
  rcases lt_or_eq_of_le ht with ht | ht
  · exact deriv_hillDiscriminant_ne_zero_of_norm_lt_two hQ
      (by rwa [h, Complex.norm_real, Real.norm_eq_abs]) hd
  · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 ht with rfl | rfl
    · simpa [hd2] using iteratedDeriv_two_hillDiscriminant_re_neg hQ (by simpa using h) hd
    · simpa [hd2] using iteratedDeriv_two_hillDiscriminant_re_pos hQ (by simpa using h) hd

/-- **Double roots on `Δ = ±2`.** For continuous `Q` and `c = ±2`, `λ` is a double root of
`Δ - c` iff the monodromy matrix is `(c/2) I`. Since no root has order above `2`
(`TauCeti.analyticOrderAt_hillDiscriminant_sub_le_two`), every other root of `Δ - c` is
simple. -/
theorem analyticOrderAt_hillDiscriminant_sub_eq_two_iff (hQ : Continuous Q) {c : ℂ}
    (hc : c ^ 2 = 4) :
    analyticOrderAt (fun μ ↦ hillDiscriminant Q μ - c) lam = 2 ↔
      hillMonodromy Q lam = (c / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  by_cases h : hillDiscriminant Q lam = c
  swap
  · -- Off the level set both sides fail: the trace of `(c/2) I` is `c`.
    rw [(analyticOrderAt_eq_zero (f := fun μ ↦ hillDiscriminant Q μ - c)).2
      (Or.inr (sub_ne_zero.2 h))]
    refine ⟨fun h' ↦ absurd h' (by norm_num), fun hM ↦ (h ?_).elim⟩
    rw [← trace_hillMonodromy, hM, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  have han : AnalyticAt ℂ (fun μ ↦ hillDiscriminant Q μ - c) lam :=
    ((differentiable_hillDiscriminant hQ).sub_const _).analyticAt _
  have h2 : (2 : ℕ∞) ≤ analyticOrderAt (fun μ ↦ hillDiscriminant Q μ - c) lam ↔
      deriv (hillDiscriminant Q) lam = 0 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by norm_cast,
      natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han]
    constructor
    · intro hk
      simpa [iteratedDeriv_succ_hillDiscriminant_sub] using hk 1 (by norm_num)
    · intro hd k hk
      interval_cases k
      · simp [h]
      · simpa [iteratedDeriv_succ_hillDiscriminant_sub] using hd
  rw [← h, ← deriv_hillDiscriminant_eq_zero_iff hQ (h ▸ hc), ← h2, h]
  obtain ⟨t, ht, rfl⟩ := exists_eq_ofReal_of_sq_eq_four hc
  exact ⟨fun h' ↦ h'.ge, fun h' ↦
    le_antisymm (analyticOrderAt_hillDiscriminant_sub_le_two hQ ht.le) h'⟩

/-- **Double periodic eigenvalues** (Levitan–Sargsjan, Theorem 1.4.1). For a continuous
`π`-periodic potential, `λ` is a double root of `Δ - 2` iff every solution of Hill's equation is
`π`-periodic. Every other root of `Δ - 2` is simple. -/
theorem analyticOrderAt_hillDiscriminant_sub_two_eq_two_iff (hQ : Continuous Q)
    (hper : Function.Periodic Q π) :
    analyticOrderAt (fun μ ↦ hillDiscriminant Q μ - 2) lam = 2 ↔
      ∀ w, IsHillSolution Q lam w → Function.Periodic w π := by
  rw [analyticOrderAt_hillDiscriminant_sub_eq_two_iff hQ (by norm_num),
    ← forall_hillSolution_add_pi_eq_mul_iff hQ hper]
  norm_num [Function.Periodic]

/-- **Double antiperiodic eigenvalues** (Levitan–Sargsjan, Theorem 1.4.1). For a continuous
`π`-periodic potential, `λ` is a double root of `Δ + 2` iff every solution of Hill's equation is
`π`-antiperiodic. Every other root of `Δ + 2` is simple. -/
theorem analyticOrderAt_hillDiscriminant_add_two_eq_two_iff (hQ : Continuous Q)
    (hper : Function.Periodic Q π) :
    analyticOrderAt (fun μ ↦ hillDiscriminant Q μ + 2) lam = 2 ↔
      ∀ w, IsHillSolution Q lam w → Function.Antiperiodic w π := by
  simp_rw [← sub_neg_eq_add]
  rw [analyticOrderAt_hillDiscriminant_sub_eq_two_iff hQ (by norm_num),
    ← forall_hillSolution_add_pi_eq_mul_iff hQ hper]
  norm_num [Function.Antiperiodic]

end TauCeti
