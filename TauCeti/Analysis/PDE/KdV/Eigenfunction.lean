/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.KdV.LaxPair
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.IntegralEqImproper.InnerDeriv

/-!
# The KdV commutator on Schrödinger eigenfunctions

The multiplication coefficient of `[B_u, L_u]` in `laxB_laxL_sub_laxL_laxB` integrates to
zero against the square of a real square-integrable eigenfunction of `L_u`. Along a KdV
solution this kills the first variation of the Rayleigh quotient on that eigenfunction,
a step toward isospectrality (P. D. Lax, *Integrals of nonlinear equations of evolution
and solitary waves*, 1968, Theorem 1.1).

We use the eigenfunction equation to reduce the Wronskian of `ψ` and `B_u ψ` to an
integrable expression involving only first derivatives of `ψ`. This avoids differentiating
the eigenfunction five times or imposing separate boundary conditions at infinity.
-/

public section

open MeasureTheory Filter

namespace TauCeti.KdV

variable {u ψ : ℝ → ℝ} {E : ℝ}

private theorem hasDerivAt_eigenfunctionFlux (hu : ContDiff ℝ 3 u)
    (x : ℝ) (hd : DifferentiableAt ℝ ψ x) (hdd : DifferentiableAt ℝ (deriv ψ) x)
    (hψ : deriv (deriv ψ) x = (u x - E) * ψ x) :
    HasDerivAt (fun y ↦
      (2 * u y + 4 * E) * ((u y - E) * ψ y ^ 2 - deriv ψ y ^ 2) +
        2 * deriv u y * (ψ y * deriv ψ y) - iteratedDeriv 2 u y * ψ y ^ 2)
      ((6 * u x * deriv u x - iteratedDeriv 3 u x) * ψ x ^ 2) x := by
  have du := ((hu.differentiable (by decide)) x).hasDerivAt
  have du' := ((hu.differentiable_iteratedDeriv 1 (by decide)) x).hasDerivAt
  rw [iteratedDeriv_one] at du'
  have du'' := ((hu.differentiable_iteratedDeriv 2 (by decide)) x).hasDerivAt
  have dp := hd.hasDerivAt
  have dp' := hdd.hasDerivAt
  rw [hψ] at dp'
  have energy := ((du.sub_const E).mul (dp.pow 2)).sub (dp'.pow 2)
  have flux := ((((du.const_mul 2).add_const (4 * E)).mul energy).add
    ((du'.const_mul 2).mul (dp.mul dp'))).sub (du''.mul (dp.pow 2))
  refine flux.congr_deriv ?_
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  ring

/-- For a bounded `C³` potential with bounded derivatives through order three, the KdV
velocity paired with the square of any real `L²` eigenfunction is integrable and has
integral zero. The eigenvalue need not be assumed negative. -/
theorem integrable_and_integral_eq_zero_of_laxL_eq_mul (hu : ContDiff ℝ 3 u)
    (hb : ∀ n : ℕ, n ≤ 3 → ∃ C, ∀ x, ‖iteratedDeriv n u x‖ ≤ C)
    (hp : ContDiff ℝ 2 ψ) (hi : MemLp ψ 2) (he : ∀ x, laxL u ψ x = E * ψ x) :
    Integrable (fun x ↦ (6 * u x * deriv u x - iteratedDeriv 3 u x) * ψ x ^ 2) ∧
      ∫ x, (6 * u x * deriv u x - iteratedDeriv 3 u x) * ψ x ^ 2 = 0 := by
  have mulD (n : ℕ) (hn : n ≤ 3) {g : ℝ → ℝ} (hg : Integrable g) :
      Integrable (fun x ↦ iteratedDeriv n u x * g x) := by
    obtain ⟨C, hC⟩ := hb n hn
    exact hg.bdd_mul (hu.continuous_iteratedDeriv n (by exact_mod_cast hn)).aestronglyMeasurable
      (Eventually.of_forall hC)
  have mulU := @mulD 0 (by decide)
  have mulU' := @mulD 1 (by decide)
  rw [iteratedDeriv_zero] at mulU
  rw [iteratedDeriv_one] at mulU'
  have hd := hp.differentiable (by decide)
  have hdd := hp.differentiable_iteratedDeriv 1 (by decide)
  rw [iteratedDeriv_one] at hdd
  have hpot : Integrable (fun x ↦ (u x - E) * ψ x ^ 2) := by
    simp_rw [sub_mul]
    exact (mulU hi.integrable_sq).sub (hi.integrable_sq.const_mul E)
  have hψ (x : ℝ) : deriv (deriv ψ) x = (u x - E) * ψ x := by
    have h := he x
    rw [laxL_eq_deriv] at h
    linarith
  have hd₂ := hi.deriv_of_integrable_inner_deriv_deriv hd hdd (by
    refine hpot.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.inner_apply, hψ]
    ring)
  have henergy := hpot.sub hd₂.integrable_sq
  have hvel : Integrable (fun x ↦ (6 * u x * deriv u x - iteratedDeriv 3 u x) * ψ x ^ 2) := by
    simp_rw [sub_mul, mul_assoc]
    exact ((mulU (mulU' hi.integrable_sq)).const_mul 6).sub (mulD 3 le_rfl hi.integrable_sq)
  refine ⟨hvel, integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x ↦ hasDerivAt_eigenfunctionFlux hu x (hd x) (hdd x) (hψ x)) hvel ?_⟩
  simp_rw [add_mul, mul_assoc]
  exact ((((mulU henergy).const_mul 2).add (henergy.const_mul E |>.const_mul 4)).add
    ((mulU' (hi.integrable_mul hd₂)).const_mul 2)).sub (mulD 2 (by decide) hi.integrable_sq)

open SchwartzMap
open scoped Topology

/-- Along a Schwartz solution of KdV near `t`, the potential perturbation tested against
a fixed real eigenfunction at `t` has derivative zero there. This is the diagonal term in
the trial-space estimate for a min–max value. -/
theorem hasDerivAt_integral_sub_mul_sq_of_laxL_eq_mul {v : ℝ → 𝓢(ℝ, ℝ)} {t : ℝ}
    (hv : ContinuousAt v t)
    (hKdV : ∀ᶠ s in 𝓝 t, ∀ x, HasDerivAt (fun r ↦ v r x)
      (6 * v s x * deriv (v s) x - iteratedDeriv 3 (v s) x) s)
    (hp : ContDiff ℝ 2 ψ) (hi : MemLp ψ 2) (he : ∀ x, laxL (v t) ψ x = E * ψ x) :
    HasDerivAt (fun s ↦ ∫ x, (v s x - v t x) * ψ x ^ 2) 0 t := by
  have hb (n : ℕ) (_ : n ≤ 3) : ∃ C, ∀ x, ‖iteratedDeriv n (v t) x‖ ≤ C :=
    ⟨SchwartzMap.seminorm ℝ 0 n (v t), fun x ↦ by simpa using (v t).le_seminorm' ℝ 0 n x⟩
  obtain ⟨hint, hzero⟩ := integrable_and_integral_eq_zero_of_laxL_eq_mul
    ((v t).smooth 3) hb hp hi he
  let N (n : ℕ) (s : ℝ) := SchwartzMap.seminorm ℝ 0 n (v s)
  let M (s : ℝ) := 6 * N 0 s * N 1 s + N 3 s
  have hc (n : ℕ) : ContinuousAt (fun s ↦ SchwartzMap.seminorm ℝ 0 n (v s)) t :=
    (continuous_seminorm 0 n).continuousAt.comp hv
  have hM : ContinuousAt M t :=
    ((continuousAt_const.mul (hc 0)).mul (hc 1)).add (hc 3)
  have hloc := hM.eventually_lt continuousAt_const (lt_add_one (M t))
  let F (s x : ℝ) := (v s x - v t x) * ψ x ^ 2
  let G (s x : ℝ) := (6 * v s x * deriv (v s) x - iteratedDeriv 3 (v s) x) * ψ x ^ 2
  have hbound (s x : ℝ) (hs : M s < M t + 1) : ‖G s x‖ ≤ (M t + 1) * ψ x ^ 2 := by
    have h₁ : ‖deriv (v s) x‖ ≤ SchwartzMap.seminorm ℝ 0 1 (v s) := by
      simpa using (v s).le_seminorm' ℝ 0 1 x
    have h₃ : ‖iteratedDeriv 3 (v s) x‖ ≤ SchwartzMap.seminorm ℝ 0 3 (v s) := by
      simpa using (v s).le_seminorm' ℝ 0 3 x
    unfold G
    rw [norm_mul, norm_pow, Real.norm_eq_abs (ψ x), sq_abs]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (le_trans ?_ hs.le)) (sq_nonneg _)
    rw [norm_mul, norm_mul]
    norm_num [M, N]
    gcongr
    · exact (v s).norm_le_seminorm ℝ x
    · exact h₁
    · exact h₃
  have hmeas (s : ℝ) : Continuous (F s) :=
    ((v s).continuous.sub (v t).continuous).mul (hp.continuous.pow 2)
  have hFt : Integrable (F t) := by simp [F]
  rw [← hzero]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (hKdV.and hloc) (Eventually.of_forall fun s ↦ (hmeas s).aestronglyMeasurable)
    hFt hint.aestronglyMeasurable (Eventually.of_forall fun x s hs ↦ hbound s x hs.2)
    (hi.integrable_sq.const_mul (M t + 1)) (Eventually.of_forall fun x s hs ↦
      ((hs.1 x).sub_const (v t x)).mul_const (ψ x ^ 2))).2

end TauCeti.KdV
