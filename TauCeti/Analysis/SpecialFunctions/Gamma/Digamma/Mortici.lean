/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Polygamma

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Topology.Order.OrderClosed

/-!
# Mortici's estimate for the digamma function plus a logarithm

For every real x > 0, this file proves strict lower and upper bounds for
ψ(x + 1) + log (exp (1 / (x + 1)) - 1). At positive integers these bounds apply to
harmonic numbers minus the Euler–Mascheroni constant.

## Main results

* TauCeti.mortici_digamma_log_estimate: Mortici's estimate for the real digamma function.
* TauCeti.mortici_harmonic_log_estimate: its specialization to harmonic numbers.

## References

* C. Mortici, On a sum of the psi function with a logarithm, Hacettepe Journal of Mathematics
  and Statistics 40 (6) (2011), 775–780, Theorem 1.1.
* H. Alzer, On some inequalities for the gamma and psi functions (1997), Theorem 8.
-/

public section

open Filter Topology

namespace TauCeti

private theorem pos_of_hasDerivAt_pos {f f' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (hp : ∀ t, 0 < t → 0 < f' t) {t : ℝ} (ht : 0 < t) : 0 < f t := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hm : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn
    intro s hs
    rw [interior_Ici] at hs
    rw [(hd s).deriv]
    exact hp s hs
  have h := hm (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 ht.le) ht
  rwa [h0] at h

private theorem neg_of_hasDerivAt_neg {f f' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (hp : ∀ t, 0 < t → f' t < 0) {t : ℝ} (ht : 0 < t) : f t < 0 := by
  have h := pos_of_hasDerivAt_pos (f := fun s => -f s) (f' := fun s => -f' s)
    (fun s => (hd s).fun_neg) (by simp [h0]) (fun s hs => neg_pos.2 (hp s hs)) ht
  exact neg_pos.1 h

private theorem hasDerivAt_exp_mul_sub {V R : ℝ → ℝ} {v r t : ℝ}
    (hV : HasDerivAt V v t) (hR : HasDerivAt R r t) :
    HasDerivAt (fun s => Real.exp s * V s - R s)
      (Real.exp t * (v + V t) - r) t :=
  (((Real.hasDerivAt_exp t).fun_mul hV).fun_sub hR).congr_deriv (by ring)

private noncomputable def auxExp2_0 (z : ℝ) : ℝ :=
  Real.exp z * (1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720) - (1 + z / 2 + z ^ 2 / 12 - z ^ 4 / 720)

private noncomputable def auxExp2_1 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 2 - z / 3 + z ^ 2 / 12 - z ^ 3 / 180 - z ^ 4 / 720) - (1 / 2 + z / 6
      - z ^ 3 / 180)

private noncomputable def auxExp2_2 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 6 - z / 6 + z ^ 2 / 15 - z ^ 3 / 90 - z ^ 4 / 720) - (1 / 6 - z ^ 2 / 60)

private noncomputable def auxExp2_3 (z : ℝ) : ℝ :=
  Real.exp z * (-z / 30 + z ^ 2 / 30 - z ^ 3 / 60 - z ^ 4 / 720) - (-z / 30)

private noncomputable def auxExp2_4 (z : ℝ) : ℝ :=
  Real.exp z * (-1 / 30 + z / 30 - z ^ 2 / 60 - z ^ 3 / 45 - z ^ 4 / 720) - (-1 / 30)

private noncomputable def auxExp2_5 (z : ℝ) : ℝ :=
  Real.exp z * (-z ^ 2 / 12 - z ^ 3 / 36 - z ^ 4 / 720) - (0)

private theorem hasDerivAt_auxExp2_0 (z : ℝ) :
    HasDerivAt (auxExp2_0) (auxExp2_1 z) z := by
  exact (hasDerivAt_exp_mul_sub ((((hasDerivAt_const z (1 : ℝ)).fun_sub ((hasDerivAt_id'
      z).div_const (2 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 2).div_const (12 : ℝ))).fun_sub
      (((hasDerivAt_id' z).fun_pow 4).div_const (720 : ℝ))) ((((hasDerivAt_const z (1 : ℝ)).fun_add
      ((hasDerivAt_id' z).div_const (2 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 2).div_const
      (12 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow 4).div_const (720 : ℝ)))).congr_deriv
    (by simp only [auxExp2_1]; ring)

private theorem hasDerivAt_auxExp2_1 (z : ℝ) :
    HasDerivAt (auxExp2_1) (auxExp2_2 z) z := by
  exact (hasDerivAt_exp_mul_sub (((((hasDerivAt_const z ((1 / 2) : ℝ)).fun_sub ((hasDerivAt_id'
      z).div_const (3 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 2).div_const (12 : ℝ))).fun_sub
      (((hasDerivAt_id' z).fun_pow 3).div_const (180 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow
      4).div_const (720 : ℝ))) (((hasDerivAt_const z ((1 / 2) : ℝ)).fun_add ((hasDerivAt_id'
      z).div_const (6 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow 3).div_const (180 :
      ℝ)))).congr_deriv
    (by simp only [auxExp2_2]; ring)

private theorem hasDerivAt_auxExp2_2 (z : ℝ) :
    HasDerivAt (auxExp2_2) (auxExp2_3 z) z := by
  exact (hasDerivAt_exp_mul_sub (((((hasDerivAt_const z ((1 / 6) : ℝ)).fun_sub ((hasDerivAt_id'
      z).div_const (6 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 2).div_const (15 : ℝ))).fun_sub
      (((hasDerivAt_id' z).fun_pow 3).div_const (90 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow
      4).div_const (720 : ℝ))) ((hasDerivAt_const z ((1 / 6) : ℝ)).fun_sub (((hasDerivAt_id'
      z).fun_pow 2).div_const (60 : ℝ)))).congr_deriv
    (by simp only [auxExp2_3]; ring)

private theorem hasDerivAt_auxExp2_3 (z : ℝ) :
    HasDerivAt (auxExp2_3) (auxExp2_4 z) z := by
  exact (hasDerivAt_exp_mul_sub ((((((hasDerivAt_id' z).fun_neg).div_const (30 : ℝ)).fun_add
      (((hasDerivAt_id' z).fun_pow 2).div_const (30 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow
      3).div_const (60 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow 4).div_const (720 : ℝ)))
      (((hasDerivAt_id' z).fun_neg).div_const (30 : ℝ))).congr_deriv
    (by simp only [auxExp2_4]; ring)

private theorem hasDerivAt_auxExp2_4 (z : ℝ) :
    HasDerivAt (auxExp2_4) (auxExp2_5 z) z := by
  exact (hasDerivAt_exp_mul_sub (((((hasDerivAt_const z (((-1) / 30) : ℝ)).fun_add ((hasDerivAt_id'
      z).div_const (30 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow 2).div_const (60 : ℝ))).fun_sub
      (((hasDerivAt_id' z).fun_pow 3).div_const (45 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow
      4).div_const (720 : ℝ))) (hasDerivAt_const z (((-1) / 30) : ℝ))).congr_deriv
    (by simp only [auxExp2_5]; ring)

private noncomputable def auxExp3_0 (z : ℝ) : ℝ :=
  Real.exp z * (1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720 + z ^ 6 / 30240) - (1 + z / 2 + z ^ 2 / 12
      - z ^ 4 / 720 + z ^ 6 / 30240)

private noncomputable def auxExp3_1 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 2 - z / 3 + z ^ 2 / 12 - z ^ 3 / 180 - z ^ 4 / 720 + z ^ 5 / 5040
      + z ^ 6 / 30240) - (1 / 2 + z / 6 - z ^ 3 / 180 + z ^ 5 / 5040)

private noncomputable def auxExp3_2 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 6 - z / 6 + z ^ 2 / 15 - z ^ 3 / 90 - z ^ 4 / 2520 + z ^ 5 / 2520
      + z ^ 6 / 30240) - (1 / 6 - z ^ 2 / 60 + z ^ 4 / 1008)

private noncomputable def auxExp3_3 (z : ℝ) : ℝ :=
  Real.exp z * (-z / 30 + z ^ 2 / 30 - (4 * z ^ 3) / 315 + z ^ 4 / 630 + z ^ 5 / 1680
      + z ^ 6 / 30240) - (-z / 30 + z ^ 3 / 252)

private noncomputable def auxExp3_4 (z : ℝ) : ℝ :=
  Real.exp z * (-1 / 30 + z / 30 - z ^ 2 / 210 - (2 * z ^ 3) / 315 + (23 * z ^ 4) / 5040
      + z ^ 5 / 1260 + z ^ 6 / 30240) - (-1 / 30 + z ^ 2 / 84)

private noncomputable def auxExp3_5 (z : ℝ) : ℝ :=
  Real.exp z * (z / 42 - z ^ 2 / 42 + z ^ 3 / 84 + (43 * z ^ 4) / 5040 + z ^ 5 / 1008
      + z ^ 6 / 30240) - (z / 42)

private noncomputable def auxExp3_6 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 42 - z / 42 + z ^ 2 / 84 + (29 * z ^ 3) / 630 + (17 * z ^ 4) / 1260
      + z ^ 5 / 840 + z ^ 6 / 30240) - (1 / 42)

private noncomputable def auxExp3_7 (z : ℝ) : ℝ :=
  Real.exp z * ((3 * z ^ 2) / 20 + z ^ 3 / 10 + (7 * z ^ 4) / 360 + z ^ 5 / 720 + z ^ 6 / 30240)
      - (0)

private theorem hasDerivAt_auxExp3_0 (z : ℝ) :
    HasDerivAt (auxExp3_0) (auxExp3_1 z) z := by
  exact (hasDerivAt_exp_mul_sub (((((hasDerivAt_const z (1 : ℝ)).fun_sub ((hasDerivAt_id'
      z).div_const (2 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 2).div_const (12 : ℝ))).fun_sub
      (((hasDerivAt_id' z).fun_pow 4).div_const (720 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow
      6).div_const (30240 : ℝ))) (((((hasDerivAt_const z (1 : ℝ)).fun_add ((hasDerivAt_id'
      z).div_const (2 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 2).div_const (12 : ℝ))).fun_sub
      (((hasDerivAt_id' z).fun_pow 4).div_const (720 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow
      6).div_const (30240 : ℝ)))).congr_deriv
    (by simp only [auxExp3_1]; ring)

private theorem hasDerivAt_auxExp3_1 (z : ℝ) :
    HasDerivAt (auxExp3_1) (auxExp3_2 z) z := by
  exact (hasDerivAt_exp_mul_sub (((((((hasDerivAt_const z ((1 / 2) : ℝ)).fun_sub ((hasDerivAt_id'
      z).div_const (3 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 2).div_const (12 : ℝ))).fun_sub
      (((hasDerivAt_id' z).fun_pow 3).div_const (180 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow
      4).div_const (720 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 5).div_const (5040 :
      ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 6).div_const (30240 : ℝ))) ((((hasDerivAt_const z
      ((1 / 2) : ℝ)).fun_add ((hasDerivAt_id' z).div_const (6 : ℝ))).fun_sub (((hasDerivAt_id'
      z).fun_pow 3).div_const (180 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 5).div_const (5040 :
      ℝ)))).congr_deriv
    (by simp only [auxExp3_2]; ring)

private theorem hasDerivAt_auxExp3_2 (z : ℝ) :
    HasDerivAt (auxExp3_2) (auxExp3_3 z) z := by
  exact (hasDerivAt_exp_mul_sub (((((((hasDerivAt_const z ((1 / 6) : ℝ)).fun_sub ((hasDerivAt_id'
      z).div_const (6 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 2).div_const (15 : ℝ))).fun_sub
      (((hasDerivAt_id' z).fun_pow 3).div_const (90 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow
      4).div_const (2520 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 5).div_const (2520 :
      ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 6).div_const (30240 : ℝ))) (((hasDerivAt_const z ((1
      / 6) : ℝ)).fun_sub (((hasDerivAt_id' z).fun_pow 2).div_const (60 : ℝ))).fun_add
      (((hasDerivAt_id' z).fun_pow 4).div_const (1008 : ℝ)))).congr_deriv
    (by simp only [auxExp3_3]; ring)

private theorem hasDerivAt_auxExp3_3 (z : ℝ) :
    HasDerivAt (auxExp3_3) (auxExp3_4 z) z := by
  exact (hasDerivAt_exp_mul_sub ((((((((hasDerivAt_id' z).fun_neg).div_const (30 : ℝ)).fun_add
      (((hasDerivAt_id' z).fun_pow 2).div_const (30 : ℝ))).fun_sub (((hasDerivAt_const z (4 :
      ℝ)).fun_mul ((hasDerivAt_id' z).fun_pow 3)).div_const (315 : ℝ))).fun_add (((hasDerivAt_id'
      z).fun_pow 4).div_const (630 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 5).div_const (1680 :
      ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 6).div_const (30240 : ℝ))) ((((hasDerivAt_id'
      z).fun_neg).div_const (30 : ℝ)).fun_add (((hasDerivAt_id' z).fun_pow 3).div_const (252 :
      ℝ)))).congr_deriv
    (by simp only [auxExp3_4]; ring)

private theorem hasDerivAt_auxExp3_4 (z : ℝ) :
    HasDerivAt (auxExp3_4) (auxExp3_5 z) z := by
  exact (hasDerivAt_exp_mul_sub (((((((hasDerivAt_const z (((-1) / 30) : ℝ)).fun_add
      ((hasDerivAt_id' z).div_const (30 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow 2).div_const
      (210 : ℝ))).fun_sub (((hasDerivAt_const z (2 : ℝ)).fun_mul ((hasDerivAt_id' z).fun_pow
      3)).div_const (315 : ℝ))).fun_add (((hasDerivAt_const z (23 : ℝ)).fun_mul ((hasDerivAt_id'
      z).fun_pow 4)).div_const (5040 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 5).div_const
      (1260 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 6).div_const (30240 : ℝ)))
      ((hasDerivAt_const z (((-1) / 30) : ℝ)).fun_add (((hasDerivAt_id' z).fun_pow 2).div_const
      (84 : ℝ)))).congr_deriv
    (by simp only [auxExp3_5]; ring)

private theorem hasDerivAt_auxExp3_5 (z : ℝ) :
    HasDerivAt (auxExp3_5) (auxExp3_6 z) z := by
  exact (hasDerivAt_exp_mul_sub (((((((hasDerivAt_id' z).div_const (42 : ℝ)).fun_sub
      (((hasDerivAt_id' z).fun_pow 2).div_const (42 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow
      3).div_const (84 : ℝ))).fun_add (((hasDerivAt_const z (43 : ℝ)).fun_mul ((hasDerivAt_id'
      z).fun_pow 4)).div_const (5040 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 5).div_const
      (1008 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 6).div_const (30240 : ℝ))) ((hasDerivAt_id'
      z).div_const (42 : ℝ))).congr_deriv
    (by simp only [auxExp3_6]; ring)

private theorem hasDerivAt_auxExp3_6 (z : ℝ) :
    HasDerivAt (auxExp3_6) (auxExp3_7 z) z := by
  exact (hasDerivAt_exp_mul_sub (((((((hasDerivAt_const z ((1 / 42) : ℝ)).fun_sub ((hasDerivAt_id'
      z).div_const (42 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 2).div_const (84 : ℝ))).fun_add
      (((hasDerivAt_const z (29 : ℝ)).fun_mul ((hasDerivAt_id' z).fun_pow 3)).div_const (630 :
      ℝ))).fun_add (((hasDerivAt_const z (17 : ℝ)).fun_mul ((hasDerivAt_id' z).fun_pow 4)).div_const
      (1260 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 5).div_const (840 : ℝ))).fun_add
      (((hasDerivAt_id' z).fun_pow 6).div_const (30240 : ℝ))) (hasDerivAt_const z ((1 / 42) :
      ℝ))).congr_deriv
    (by simp only [auxExp3_7]; ring)

private theorem exp_mul_polynomial_bounds {z : ℝ} (hz : 0 < z) :
    (Real.exp z - 1) * (1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720) < z ∧
      z < (Real.exp z - 1) * (1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720 + z ^ 6 / 30240) := by
  have h5 : ∀ t : ℝ, 0 < t → auxExp2_5 t < 0 := by
    intro t ht
    have hp : 0 < Real.exp t * (t ^ 4 / 720 + t ^ 3 / 36 + t ^ 2 / 12) := by positivity
    unfold auxExp2_5
    nlinarith
  have h4 : ∀ t : ℝ, 0 < t → auxExp2_4 t < 0 := fun t ht =>
    neg_of_hasDerivAt_neg hasDerivAt_auxExp2_4 (by norm_num [auxExp2_4]) h5 ht
  have h3 : ∀ t : ℝ, 0 < t → auxExp2_3 t < 0 := fun t ht =>
    neg_of_hasDerivAt_neg hasDerivAt_auxExp2_3 (by norm_num [auxExp2_3]) h4 ht
  have h2 : ∀ t : ℝ, 0 < t → auxExp2_2 t < 0 := fun t ht =>
    neg_of_hasDerivAt_neg hasDerivAt_auxExp2_2 (by norm_num [auxExp2_2]) h3 ht
  have h1 : ∀ t : ℝ, 0 < t → auxExp2_1 t < 0 := fun t ht =>
    neg_of_hasDerivAt_neg hasDerivAt_auxExp2_1 (by norm_num [auxExp2_1]) h2 ht
  have h0 : ∀ t : ℝ, 0 < t → auxExp2_0 t < 0 := fun t ht =>
    neg_of_hasDerivAt_neg hasDerivAt_auxExp2_0 (by norm_num [auxExp2_0]) h1 ht
  have k7 : ∀ t : ℝ, 0 < t → 0 < auxExp3_7 t := by
    intro t ht
    unfold auxExp3_7
    rw [sub_zero]
    positivity
  have k6 : ∀ t : ℝ, 0 < t → 0 < auxExp3_6 t := fun t ht =>
    pos_of_hasDerivAt_pos hasDerivAt_auxExp3_6 (by norm_num [auxExp3_6]) k7 ht
  have k5 : ∀ t : ℝ, 0 < t → 0 < auxExp3_5 t := fun t ht =>
    pos_of_hasDerivAt_pos hasDerivAt_auxExp3_5 (by norm_num [auxExp3_5]) k6 ht
  have k4 : ∀ t : ℝ, 0 < t → 0 < auxExp3_4 t := fun t ht =>
    pos_of_hasDerivAt_pos hasDerivAt_auxExp3_4 (by norm_num [auxExp3_4]) k5 ht
  have k3 : ∀ t : ℝ, 0 < t → 0 < auxExp3_3 t := fun t ht =>
    pos_of_hasDerivAt_pos hasDerivAt_auxExp3_3 (by norm_num [auxExp3_3]) k4 ht
  have k2 : ∀ t : ℝ, 0 < t → 0 < auxExp3_2 t := fun t ht =>
    pos_of_hasDerivAt_pos hasDerivAt_auxExp3_2 (by norm_num [auxExp3_2]) k3 ht
  have k1 : ∀ t : ℝ, 0 < t → 0 < auxExp3_1 t := fun t ht =>
    pos_of_hasDerivAt_pos hasDerivAt_auxExp3_1 (by norm_num [auxExp3_1]) k2 ht
  have k0 : ∀ t : ℝ, 0 < t → 0 < auxExp3_0 t := fun t ht =>
    pos_of_hasDerivAt_pos hasDerivAt_auxExp3_0 (by norm_num [auxExp3_0]) k1 ht
  have h := h0 z hz
  have k := k0 z hz
  unfold auxExp2_0 at h
  unfold auxExp3_0 at k
  constructor <;> nlinarith

private noncomputable def w2 (z : ℝ) : ℝ := 1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720

private noncomputable def w3 (z : ℝ) : ℝ := w2 z + z ^ 6 / 30240

private noncomputable def p2 (x : ℝ) : ℝ :=
  720 * x ^ 4 + 2520 * x ^ 3 + 3300 * x ^ 2 + 1920 * x + 419

private noncomputable def p3 (x : ℝ) : ℝ :=
  30240 * x ^ 6 + 166320 * x ^ 5 + 380520 * x ^ 4 + 463680 * x ^ 3 +
    317478 * x ^ 2 + 115836 * x + 17599

private theorem w2_eq {x : ℝ} (hx : x ≠ -1) :
    w2 (1 / (x + 1)) = p2 x / (720 * (x + 1) ^ 4) := by
  have h : x + 1 ≠ 0 := fun h => hx (by linarith)
  unfold w2 p2
  field_simp [h]
  ring

private theorem w3_eq {x : ℝ} (hx : x ≠ -1) :
    w3 (1 / (x + 1)) = p3 x / (30240 * (x + 1) ^ 6) := by
  have h : x + 1 ≠ 0 := fun h => hx (by linarith)
  unfold w3 w2 p3
  field_simp [h]
  ring

private theorem w2_pos {x : ℝ} (hx : 0 < x) : 0 < w2 (1 / (x + 1)) := by
  rw [w2_eq (by linarith : x ≠ -1)]
  unfold p2
  positivity

private theorem w3_pos (z : ℝ) : 0 < w3 z := by
  have h1 : 0 ≤ (2079 / 30240 : ℝ) * (z - 30240 / (4 * 2079)) ^ 2 := by positivity
  have h2 : 0 ≤ z ^ 2 * (z ^ 2 - 21) ^ 2 / 30240 := by positivity
  have h : w3 z = (2079 / 30240 : ℝ) * (z - 30240 / (4 * 2079)) ^ 2 +
      (1 - 30240 / (16 * 2079)) + z ^ 2 * (z ^ 2 - 21) ^ 2 / 30240 := by
    unfold w3 w2
    ring
  rw [h]
  linarith

private theorem digamma_brackets {y : ℝ} (hy : 0 < y) :
    -1 / (2 * y) - 1 / (12 * y ^ 2) + 1 / (120 * y ^ 4) - 1 / (252 * y ^ 6) <
        Real.digamma y - Real.log y ∧
      Real.digamma y - Real.log y <
        -1 / (2 * y) - 1 / (12 * y ^ 2) + 1 / (120 * y ^ 4) := by
  have hu := digamma_lt_log_sub_inv_two_mul_sub_sum 1 hy
  have hl := log_sub_inv_two_mul_sub_sum_lt_digamma 1 hy
  have h2 : Finset.Icc 1 (2 * 1) = {1, 2} := by decide
  have h3 : Finset.Icc 1 (2 * 1 + 1) = {1, 2, 3} := by decide
  rw [h2] at hu
  rw [h3] at hl
  norm_num [bernoulli_two, bernoulli_four, bernoulli_six] at hu hl
  have e0 : y⁻¹ * (1 / 2) = 1 / (2 * y) := by ring
  have e1 : (1 / 6 : ℝ) / (2 * y ^ 2) = 1 / (12 * y ^ 2) := by ring
  have e2 : (-(1 / 30) : ℝ) / (4 * y ^ 4) = -(1 / (120 * y ^ 4)) := by ring
  have e3 : (1 / 42 : ℝ) / (6 * y ^ 6) = 1 / (252 * y ^ 6) := by ring
  have e4 : (-1 : ℝ) / (2 * y) = -(1 / (2 * y)) := by ring
  rw [e0, e1, e2] at hu
  rw [e0, e1, e2, e3] at hl
  rw [e4]
  constructor <;> linarith

private noncomputable def bracketLower (x : ℝ) : ℝ :=
  -1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2) + 1 / (120 * (x + 1) ^ 4) -
    1 / (252 * (x + 1) ^ 6) - Real.log (w3 (1 / (x + 1)))

private noncomputable def bracketUpper (x : ℝ) : ℝ :=
  -1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2) + 1 / (120 * (x + 1) ^ 4) -
    Real.log (w2 (1 / (x + 1)))

private noncomputable def lowerBound (x : ℝ) : ℝ :=
  -1 / (24 * x ^ 2) + 1 / (12 * x ^ 3) - 337 / (2880 * x ^ 4)

private noncomputable def upperBound (x : ℝ) : ℝ :=
  lowerBound x + 97 / (720 * x ^ 5)

private theorem logarithmic_bracket {x : ℝ} (hx : 0 < x) :
    bracketLower x < Real.digamma (x + 1) + Real.log (Real.exp (1 / (x + 1)) - 1) ∧
      Real.digamma (x + 1) + Real.log (Real.exp (1 / (x + 1)) - 1) < bracketUpper x := by
  set zz : ℝ := 1 / (x + 1) with hzdef
  have hx1 : 0 < x + 1 := by positivity
  have hz : 0 < zz := by positivity
  have he : 0 < Real.exp zz - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hz)
  obtain ⟨hlo, hhi⟩ := exp_mul_polynomial_bounds hz
  have h2 : w2 zz < zz / (Real.exp zz - 1) := (lt_div_iff₀ he).2 (by
    unfold w2
    linarith)
  have h3 : zz / (Real.exp zz - 1) < w3 zz := (div_lt_iff₀ he).2 (by
    unfold w3 w2
    linarith)
  have hq : 0 < zz / (Real.exp zz - 1) := div_pos hz he
  have l2 := Real.log_lt_log (w2_pos hx) h2
  have l3 := Real.log_lt_log hq h3
  have hmid : Real.log (zz / (Real.exp zz - 1)) =
      -Real.log (x + 1) - Real.log (Real.exp zz - 1) := by
    rw [Real.log_div hz.ne' he.ne', hzdef, one_div, Real.log_inv]
  obtain ⟨hd1, hd2⟩ := digamma_brackets hx1
  unfold bracketLower bracketUpper
  rw [← hzdef]
  constructor <;> linarith

private theorem hasDerivAt_const_div_mul_pow (c d : ℝ) (n : ℕ)
    {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x) (hne : d * u x ^ n ≠ 0) :
    HasDerivAt (fun t => c / (d * u t ^ n))
      (-(c * n * u') / (d * u x ^ (n + 1))) x := by
  refine ((hasDerivAt_const x c).fun_div ((hu.fun_pow n).const_mul d) hne).congr_deriv ?_
  by_cases hn : n = 0
  · subst hn
    simp
  · obtain ⟨hd, hux⟩ := mul_ne_zero_iff.mp hne
    have hx : u x ≠ 0 := fun h => hux (by simp [h, hn])
    have hpow : u x ^ n = u x ^ (n - 1) * u x := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    field_simp
    rw [pow_succ, hpow]
    ring

private theorem hasDerivAt_rational_combination (e q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun t =>
        ((-1) / (2 * (t + 1)) + (-1) / (12 * (t + 1) ^ 2) + 1 / (120 * (t + 1) ^ 4) +
          e / (252 * (t + 1) ^ 6)) -
        ((-1) / (24 * t ^ 2) + 1 / (12 * t ^ 3) + (-337) / (2880 * t ^ 4) +
          q / (720 * t ^ 5)))
      ((1 / (2 * (x + 1) ^ 2) + 1 / (6 * (x + 1) ^ 3) - 1 / (30 * (x + 1) ^ 5) -
          e / (42 * (x + 1) ^ 7)) -
        (1 / (12 * x ^ 3) - 1 / (4 * x ^ 4) + 337 / (720 * x ^ 5) -
          5 * q / (720 * x ^ 6))) x := by
  have hy : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id' x).add_const 1
  have u0 := hasDerivAt_const_div_mul_pow (-1) 2 1 hy (by positivity)
  have u1 := hasDerivAt_const_div_mul_pow (-1) 12 2 hy (by positivity)
  have u2 := hasDerivAt_const_div_mul_pow 1 120 4 hy (by positivity)
  have u3 := hasDerivAt_const_div_mul_pow e 252 6 hy (by positivity)
  have a0 := hasDerivAt_const_div_mul_pow (-1) 24 2 (hasDerivAt_id' x) (by positivity)
  have a1 := hasDerivAt_const_div_mul_pow 1 12 3 (hasDerivAt_id' x) (by positivity)
  have a2 := hasDerivAt_const_div_mul_pow (-337) 2880 4 (hasDerivAt_id' x) (by positivity)
  have a3 := hasDerivAt_const_div_mul_pow q 720 5 (hasDerivAt_id' x) (by positivity)
  have h := ((((u0.fun_add u1).fun_add u2).fun_add u3).fun_sub
    (((a0.fun_add a1).fun_add a2).fun_add a3))
  have heq :
      (fun t : ℝ =>
        ((-1) / (2 * (t + 1) ^ 1) + (-1) / (12 * (t + 1) ^ 2) +
          1 / (120 * (t + 1) ^ 4) + e / (252 * (t + 1) ^ 6)) -
        ((-1) / (24 * t ^ 2) + 1 / (12 * t ^ 3) + (-337) / (2880 * t ^ 4) +
          q / (720 * t ^ 5))) =
      (fun t : ℝ =>
        ((-1) / (2 * (t + 1)) + (-1) / (12 * (t + 1) ^ 2) +
          1 / (120 * (t + 1) ^ 4) + e / (252 * (t + 1) ^ 6)) -
        ((-1) / (24 * t ^ 2) + 1 / (12 * t ^ 3) + (-337) / (2880 * t ^ 4) +
          q / (720 * t ^ 5))) := by
    simp only [pow_one]
  rw [← heq]
  refine h.congr_deriv ?_
  field_simp
  ring

private theorem bracketUpper_derivative_identity {x : ℝ} (hx : 0 < x) :
    (1 / (2 * (x + 1) ^ 2) + 1 / (6 * (x + 1) ^ 3) - 1 / (30 * (x + 1) ^ 5)) -
      (((-1 / 2 + (1 / (x + 1)) / 6 - (1 / (x + 1)) ^ 3 / 180) * (-1 / (x + 1) ^ 2)) / w2 (1 / (x +
          1))) -
      (1 / (12 * x ^ 3) - 1 / (4 * x ^ 4) + 337 / (720 * x ^ 5) - 97 / (144 * x ^ 6)) =
    (203215 + 1806072 * x + 7011015 * x ^ 2 + 15507080 * x ^ 3 + 21336405 * x ^ 4 +
    18654360 * x ^ 5 + 10086181 * x ^ 6 + 3068760 * x ^ 7 + 399480 * x ^ 8) /
      (720 * x ^ 6 * (x + 1) ^ 5 * p2 x) := by
  rw [w2_eq (by linarith : x ≠ -1)]
  unfold p2
  field_simp
  ring

private theorem hasDerivAt_w2 (z : ℝ) : HasDerivAt w2 (-1 / 2 + z / 6 - z ^ 3 / 180) z := by
  exact (((((hasDerivAt_const z (1 : ℝ)).fun_sub ((hasDerivAt_id' z).div_const (2 : ℝ))).fun_add
      (((hasDerivAt_id' z).fun_pow 2).div_const (12 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow
      4).div_const (720 : ℝ)))).congr_deriv (by norm_num; ring)

private theorem hasDerivAt_bracketUpper {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => bracketUpper t - upperBound t)
      ((203215 + 1806072 * x + 7011015 * x ^ 2 + 15507080 * x ^ 3 + 21336405 * x ^ 4 +
    18654360 * x ^ 5 + 10086181 * x ^ 6 + 3068760 * x ^ 7 + 399480 * x ^ 8) /
      (720 * x ^ 6 * (x + 1) ^ 5 * p2 x)) x := by
  have hz : HasDerivAt (fun t : ℝ => 1 / (t + 1)) (-1 / (x + 1) ^ 2) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_id' x).add_const (1 : ℝ))
      (by positivity)).congr_deriv (by ring)
  have hc : HasDerivAt (fun t => w2 (1 / (t + 1)))
      ((-1 / 2 + (1 / (x + 1)) / 6 - (1 / (x + 1)) ^ 3 / 180) * (-1 / (x + 1) ^ 2)) x :=
    HasDerivAt.comp (h₂ := w2) x (hasDerivAt_w2 (1 / (x + 1))) hz
  have h := (hasDerivAt_rational_combination 0 97 hx).fun_sub (hc.log (w2_pos hx).ne')
  have heq : (fun t => bracketUpper t - upperBound t) =
      (fun t =>
        (((-1) / (2 * (t + 1)) + (-1) / (12 * (t + 1) ^ 2) +
          1 / (120 * (t + 1) ^ 4) + 0 / (252 * (t + 1) ^ 6)) -
        ((-1) / (24 * t ^ 2) + 1 / (12 * t ^ 3) + (-337) / (2880 * t ^ 4) +
          97 / (720 * t ^ 5))) - Real.log (w2 (1 / (t + 1)))) := by
    funext t
    unfold bracketUpper upperBound lowerBound
    ring
  rw [heq]
  refine h.congr_deriv ?_
  rw [← bracketUpper_derivative_identity hx]
  ring

private theorem bracketLower_derivative_identity {x : ℝ} (hx : 0 < x) :
    (1 / (2 * (x + 1) ^ 2) + 1 / (6 * (x + 1) ^ 3) - 1 / (30 * (x + 1) ^ 5) + 1 / (42 * (x + 1) ^
        7)) -
      (((-1 / 2 + (1 / (x + 1)) / 6 - (1 / (x + 1)) ^ 3 / 180 + (1 / (x + 1)) ^ 5 / 5040) * (-1 / (x
          + 1) ^ 2)) / w3 (1 / (x + 1))) -
      (1 / (12 * x ^ 3) - 1 / (4 * x ^ 4) + 337 / (720 * x ^ 5)) =
    (-(41516041 + 541694671 * x + 3239782371 * x ^ 2 + 11740823213 * x ^ 3 +
    28702590497 * x ^ 4 + 49842303783 * x ^ 5 + 63001042993 * x ^ 6 +
    58363076023 * x ^ 7 + 39297523314 * x ^ 8 + 18743293086 * x ^ 9 +
    6008274720 * x ^ 10 + 1162203840 * x ^ 11 + 102664800 * x ^ 12)) /
      (5040 * x ^ 5 * (x + 1) ^ 7 * p3 x) := by
  rw [w3_eq (by linarith : x ≠ -1)]
  unfold p3
  field_simp
  ring

private theorem hasDerivAt_w3 (z : ℝ) : HasDerivAt w3 (-1 / 2 + z / 6 - z ^ 3 / 180
    + z ^ 5 / 5040) z := by
  exact ((((((hasDerivAt_const z (1 : ℝ)).fun_sub ((hasDerivAt_id' z).div_const (2 : ℝ))).fun_add
      (((hasDerivAt_id' z).fun_pow 2).div_const (12 : ℝ))).fun_sub (((hasDerivAt_id' z).fun_pow
      4).div_const (720 : ℝ))).fun_add (((hasDerivAt_id' z).fun_pow 6).div_const (30240 :
      ℝ)))).congr_deriv (by norm_num; ring)

private theorem hasDerivAt_bracketLower {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => bracketLower t - lowerBound t)
      ((-(41516041 + 541694671 * x + 3239782371 * x ^ 2 + 11740823213 * x ^ 3 +
    28702590497 * x ^ 4 + 49842303783 * x ^ 5 + 63001042993 * x ^ 6 +
    58363076023 * x ^ 7 + 39297523314 * x ^ 8 + 18743293086 * x ^ 9 +
    6008274720 * x ^ 10 + 1162203840 * x ^ 11 + 102664800 * x ^ 12)) /
      (5040 * x ^ 5 * (x + 1) ^ 7 * p3 x)) x := by
  have hz : HasDerivAt (fun t : ℝ => 1 / (t + 1)) (-1 / (x + 1) ^ 2) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_id' x).add_const (1 : ℝ))
      (by positivity)).congr_deriv (by ring)
  have hc : HasDerivAt (fun t => w3 (1 / (t + 1)))
      ((-1 / 2 + (1 / (x + 1)) / 6 - (1 / (x + 1)) ^ 3 / 180 +
        (1 / (x + 1)) ^ 5 / 5040) * (-1 / (x + 1) ^ 2)) x :=
    HasDerivAt.comp (h₂ := w3) x (hasDerivAt_w3 (1 / (x + 1))) hz
  have h := (hasDerivAt_rational_combination (-1) 0 hx).fun_sub (hc.log (w3_pos (1 / (x + 1))).ne')
  have heq : (fun t => bracketLower t - lowerBound t) =
      (fun t =>
        (((-1) / (2 * (t + 1)) + (-1) / (12 * (t + 1) ^ 2) +
          1 / (120 * (t + 1) ^ 4) + (-1) / (252 * (t + 1) ^ 6)) -
        ((-1) / (24 * t ^ 2) + 1 / (12 * t ^ 3) + (-337) / (2880 * t ^ 4) +
          0 / (720 * t ^ 5))) - Real.log (w3 (1 / (t + 1)))) := by
    funext t
    unfold bracketLower lowerBound
    ring
  rw [heq]
  refine h.congr_deriv ?_
  rw [← bracketLower_derivative_identity hx]
  ring

private theorem tendsto_term (c d : ℝ) (n : ℕ) (hn : n ≠ 0)
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun x => c / (d * u x ^ n)) atTop (𝓝 0) := by
  have hi : Tendsto (fun x => (u x)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hu
  have h := (hi.pow n).const_mul (c / d)
  have heq : (fun x => c / (d * u x ^ n)) = fun x => c / d * (u x)⁻¹ ^ n := by
    funext x
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  rw [heq]
  simpa [hn] using h

private theorem tendsto_brackets :
    Tendsto (fun x => bracketUpper x - upperBound x) atTop (𝓝 0) ∧
      Tendsto (fun x => bracketLower x - lowerBound x) atTop (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  have hy : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_mono (fun x : ℝ => le_add_of_nonneg_right zero_le_one) hx
  have hz : Tendsto (fun x : ℝ => 1 / (x + 1)) atTop (𝓝 0) := by
    simpa using tendsto_term 1 1 1 (by decide) hy
  have hw2 : Tendsto (fun x : ℝ => w2 (1 / (x + 1))) atTop (𝓝 1) := by
    have hc : Continuous w2 := by unfold w2; fun_prop
    simpa [w2, Function.comp_def] using hc.continuousAt.tendsto.comp hz
  have hw3 : Tendsto (fun x : ℝ => w3 (1 / (x + 1))) atTop (𝓝 1) := by
    have hc : Continuous w3 := by unfold w3 w2; fun_prop
    simpa [w3, w2, Function.comp_def] using hc.continuousAt.tendsto.comp hz
  have hl2 : Tendsto (fun x : ℝ => Real.log (w2 (1 / (x + 1)))) atTop (𝓝 0) := by
    simpa using hw2.log (by norm_num)
  have hl3 : Tendsto (fun x : ℝ => Real.log (w3 (1 / (x + 1)))) atTop (𝓝 0) := by
    simpa using hw3.log (by norm_num)
  have u0 : Tendsto (fun x : ℝ => (-1) / (2 * (x + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_term (-1) (2) 1 (by decide) hy)
  have u1 : Tendsto (fun x : ℝ => (-1) / (12 * (x + 1) ^ 2)) atTop (𝓝 0) := (tendsto_term (-1) (12)
      2 (by decide) hy)
  have u2 : Tendsto (fun x : ℝ => 1 / (120 * (x + 1) ^ 4)) atTop (𝓝 0) := (tendsto_term (1) (120) 4
      (by decide) hy)
  have u3 : Tendsto (fun x : ℝ => (-1) / (252 * (x + 1) ^ 6)) atTop (𝓝 0) := (tendsto_term (-1)
      (252) 6 (by decide) hy)
  have a0 : Tendsto (fun x : ℝ => (-1) / (24 * x ^ 2)) atTop (𝓝 0) := (tendsto_term (-1) (24) 2 (by
      decide) hx)
  have a1 : Tendsto (fun x : ℝ => 1 / (12 * x ^ 3)) atTop (𝓝 0) := (tendsto_term (1) (12) 3 (by
      decide) hx)
  have a2 : Tendsto (fun x : ℝ => (-337) / (2880 * x ^ 4)) atTop (𝓝 0) := (tendsto_term (-337)
      (2880) 4 (by decide) hx)
  have a3 : Tendsto (fun x : ℝ => 97 / (720 * x ^ 5)) atTop (𝓝 0) := (tendsto_term (97) (720) 5 (by
      decide) hx)
  constructor
  · have hU := (((u0.add u1).add u2).sub hl2).sub (((a0.add a1).add a2).add a3)
    have hc : (0 : ℝ) = 0 + 0 + 0 - 0 - (0 + 0 + 0 + 0) := by ring
    rw [hc]
    refine hU.congr' (Eventually.of_forall fun t => ?_)
    unfold bracketUpper upperBound lowerBound
    ring
  · have hL := ((((u0.add u1).add u2).add u3).sub hl3).sub ((a0.add a1).add a2)
    have hc : (0 : ℝ) = 0 + 0 + 0 + 0 - 0 - (0 + 0 + 0) := by ring
    rw [hc]
    refine hL.congr' (Eventually.of_forall fun t => ?_)
    unfold bracketLower lowerBound
    ring

private theorem bounds_comparison {x : ℝ} (hx : 0 < x) :
    bracketUpper x < upperBound x ∧ lowerBound x < bracketLower x := by
  have hU : ∀ t, 0 < t → 0 < deriv (fun s => bracketUpper s - upperBound s) t := by
    intro t ht
    rw [(hasDerivAt_bracketUpper ht).deriv]
    unfold p2
    positivity
  have hL : ∀ t, 0 < t → deriv (fun s => bracketLower s - lowerBound s) t < 0 := by
    intro t ht
    rw [(hasDerivAt_bracketLower ht).deriv]
    apply div_neg_of_neg_of_pos
    · apply neg_neg_of_pos
      positivity
    · unfold p3
      positivity
  have cU : ContinuousOn (fun s => bracketUpper s - upperBound s) (Set.Ioi 0) :=
    fun t ht => (hasDerivAt_bracketUpper ht).continuousAt.continuousWithinAt
  have cL : ContinuousOn (fun s => bracketLower s - lowerBound s) (Set.Ioi 0) :=
    fun t ht => (hasDerivAt_bracketLower ht).continuousAt.continuousWithinAt
  have mU := strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) cU
    (fun t ht => hU t (by simpa using ht))
  have mL := strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) cL
    (fun t ht => hL t (by simpa using ht))
  have hx1 : 0 < x + 1 := by positivity
  have u1 := mU hx hx1 (show x < x + 1 by linarith)
  have l1 := mL hx hx1 (show x < x + 1 by linarith)
  have u2 : bracketUpper (x + 1) - upperBound (x + 1) ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_brackets.1
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact mU.monotoneOn hx1 (show 0 < y from lt_of_lt_of_le hx1 hy) hy
  have l2 : 0 ≤ bracketLower (x + 1) - lowerBound (x + 1) := by
    apply le_of_tendsto_of_tendsto tendsto_brackets.2
      (tendsto_const_nhds (x := bracketLower (x + 1) - lowerBound (x + 1)))
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact mL.antitoneOn hx1 (show 0 < y from lt_of_lt_of_le hx1 hy) hy
  constructor <;> linarith

/-- Mortici's strict estimate for the real digamma function plus a logarithm. -/
theorem mortici_digamma_log_estimate {x : ℝ} (hx : 0 < x) :
    -1 / (24 * x ^ 2) + 1 / (12 * x ^ 3) - 337 / (2880 * x ^ 4) <
        Real.digamma (x + 1) + Real.log (Real.exp (1 / (x + 1)) - 1) ∧
      Real.digamma (x + 1) + Real.log (Real.exp (1 / (x + 1)) - 1) <
        -1 / (24 * x ^ 2) + 1 / (12 * x ^ 3) - 337 / (2880 * x ^ 4) +
          97 / (720 * x ^ 5) := by
  obtain ⟨h1, h2⟩ := logarithmic_bracket hx
  obtain ⟨h3, h4⟩ := bounds_comparison hx
  exact ⟨lt_trans h4 h1, lt_trans h2 h3⟩

/-- Mortici's strict estimate for harmonic numbers at positive integers. -/
theorem mortici_harmonic_log_estimate {n : ℕ} (hn : 1 ≤ n) :
    let x : ℝ := n;
    -1 / (24 * x ^ 2) + 1 / (12 * x ^ 3) - 337 / (2880 * x ^ 4) <
        (harmonic n : ℝ) - Real.eulerMascheroniConstant +
          Real.log (Real.exp (1 / (x + 1)) - 1) ∧
      (harmonic n : ℝ) - Real.eulerMascheroniConstant +
          Real.log (Real.exp (1 / (x + 1)) - 1) <
        -1 / (24 * x ^ 2) + 1 / (12 * x ^ 3) - 337 / (2880 * x ^ 4) +
          97 / (720 * x ^ 5) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : Real.digamma ((n : ℝ) + 1) =
      (harmonic n : ℝ) - Real.eulerMascheroniConstant := by
    apply Complex.ofReal_injective
    rw [← Complex.digamma_ofReal]
    push_cast
    exact Complex.digamma_nat_add_one n
  simpa only [hd] using mortici_digamma_log_estimate hx

end TauCeti

