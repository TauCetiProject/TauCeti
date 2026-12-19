/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Polynomial variations of exponential lines

The derivative of the exponential, translated back to the identity on the right,
has polynomial coordinates along a line if conjugation does. A projection of
this variation that stays bounded at arbitrarily large times vanishes identically.
-/

public section

open Filter NormedSpace Polynomial

namespace TauCeti

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- The right translate to the identity of the derivative of `exp`. -/
@[expose] noncomputable def expDiff (x y : R) : R := fderiv ℝ exp x y * exp (-x)

theorem continuous_expDiff : Continuous (fun p : R × R ↦ expDiff p.1 p.2) := by
  have hf : Continuous (fderiv ℝ (exp : R → R)) := continuous_iff_continuousAt.mpr
    fun x ↦ (exp_analytic x).fderiv.continuousAt
  exact ((hf.comp continuous_fst).clm_apply continuous_snd).mul
    (exp_continuous.comp continuous_fst.neg)

omit [CompleteSpace R] in
@[simp] theorem expDiff_zero (x : R) : expDiff x 0 = 0 := by simp [expDiff]

@[simp] theorem expDiff_zero_left (v : R) : expDiff 0 v = v := by
  have he : HasFDerivAt exp (ContinuousLinearMap.id ℝ R) 0 :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := R)).hasFDerivAt
  simp [expDiff, he.fderiv]

/-- At time zero the derivative is the perturbation itself. -/
theorem hasDerivAt_expDiff_zero (x y : R) :
    HasDerivAt (fun t : ℝ ↦ expDiff (t • x) (t • y)) y 0 := by
  simpa [expDiff] using hasDerivAt_fderiv_exp_smul_mul_exp_neg (𝕂 := ℝ) x y 0

/-- A polynomial derivative gives a polynomial function. -/
theorem exists_polynomial_of_hasDerivAt {p : ℝ[X]} {f : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (p.eval t) t) : ∃ q : ℝ[X], ∀ t, q.eval t = f t := by
  obtain ⟨q, hq⟩ := Polynomial.derivative_surjective p
  have h (t : ℝ) : HasDerivAt (fun u ↦ f u - q.eval u) 0 t := by
    have h := (hd t).sub (q.hasDerivAt t)
    rw [hq, sub_self] at h
    exact h
  refine ⟨q + C (f 0 - q.eval 0), fun t ↦ ?_⟩
  have he := is_const_of_deriv_eq_zero (fun u ↦ (h u).differentiableAt)
    (fun u ↦ (h u).deriv) t 0
  rw [eval_add, eval_C, ← he]
  exact add_sub_cancel ..

/-- If a projected variation of an exponential line has polynomial velocity in each
scalar coordinate and stays bounded at arbitrarily late times, it vanishes. -/
theorem expDiff_eq_zero_of_frequently_bounded {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : R) (J : R →L[ℝ] V)
    (hp : ∀ L : V →L[ℝ] ℝ, ∃ p : ℝ[X],
      ∀ t, p.eval t = L (J (exp (t • x) * y * exp (-(t • x)))))
    {r : ℝ} (hb : ∃ᶠ t : ℝ in atTop, ‖J (expDiff (t • x) (t • y))‖ ≤ r) (t : ℝ) :
    J (expDiff (t • x) (t • y)) = 0 := by
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro L
  obtain ⟨p, hp⟩ := hp L
  have hd (s : ℝ) : HasDerivAt (fun u ↦ L (J (expDiff (u • x) (u • y)))) (p.eval s) s := by
    rw [hp]
    exact (L.comp J).hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_fderiv_exp_smul_mul_exp_neg (𝕂 := ℝ) x y s)
  obtain ⟨q, hq⟩ := exists_polynomial_of_hasDerivAt hd
  have hn : q.degree ≤ 0 := by
    by_contra! h
    have hq' := q.tendsto_norm_atTop h (z := id) tendsto_norm_atTop_atTop
    obtain ⟨u, hu, hu'⟩ := (hb.and_eventually (hq'.eventually_gt_atTop (‖L‖ * r))).exists
    rw [id_eq, hq] at hu'
    exact hu'.not_ge ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
  have hc : q.eval t = q.eval 0 := by rw [eq_C_of_degree_le_zero hn, eval_C, eval_C]
  rw [← hq, hc, hq, zero_smul, zero_smul, expDiff_zero, map_zero, map_zero]

end TauCeti
