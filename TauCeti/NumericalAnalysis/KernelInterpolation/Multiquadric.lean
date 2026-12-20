/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.KernelInterpolation.ConditionallyPositiveDefinite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.NumericalAnalysis.KernelInterpolation.Micchelli

/-!
# Multiquadrics, powers and thin-plate splines are conditionally positive definite

On every `ℝᵈ`, the following kernels are conditionally positive definite
(`TauCeti.IsCondPosDef`) of the stated order.

* The **multiquadrics** `(-1) ^ ⌈β⌉ (c² + ‖x - y‖²) ^ β`, for real `β > 0` that is not an integer,
  of order `⌈β⌉`. The constant `c` may be `0`.
* The **powers** `(-1) ^ ⌈β / 2⌉ ‖x - y‖ ^ β`, for real `β > 0` that is not an even integer, of
  order `⌈β / 2⌉`. These are the multiquadrics with `c = 0` and exponent `β / 2`.
* The **thin-plate splines** `(-1) ^ (k + 1) ‖x - y‖ ^ (2k) log ‖x - y‖`, for `k ≥ 1`, of order
  `k + 1`. On the diagonal `Real.log 0 = 0` gives the value `0`, the limit as `y → x`.

They follow from Micchelli's theorem `TauCeti.isCondPosDef_of_completelyMonotone`, applied to the
functions `φ` with `φ (‖x - y‖²)` the kernel: `(-1) ^ m` times the `m`-th derivative of `φ`, where
`m` is the order, is a positive multiple of `(c² + t) ^ (β - m)` or of `1 / t`, which is completely
monotone because the exponent is negative, and not constant, so that `φ` is not a polynomial of
degree at most `m`.

## Main results

* `TauCeti.isCondPosDef_multiquadric`, `TauCeti.isCondPosDef_power`,
  `TauCeti.isCondPosDef_thinPlate`.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and Computational
  Mathematics 17, Cambridge University Press, 2004, Corollary 8.18, p. 113, and the examples after
  Corollary 8.20, pp. 115–116.
* C. A. Micchelli, *Interpolation of scattered data: distance matrices and conditionally positive
  definite functions*, Constructive Approximation 2 (1986), 11–22.
-/

public section

open Set
open scoped Polynomial Topology

namespace TauCeti

variable {d : ℕ}

/-- Micchelli's theorem for a function whose `m`-th derivative is known on `(0, ∞)`: it suffices
that `(-1) ^ m` times it is completely monotone and takes different values at `1` and `2`. -/
private theorem isCondPosDef_of_iteratedDeriv_eq {φ ψ : ℝ → ℝ} {m : ℕ}
    (hφ : ContinuousOn φ (Ici 0)) (hs : ContDiffOn ℝ m φ (Ioi 0))
    (hψ : IsCompletelyMonotoneOnIoi ψ)
    (h : ∀ t, 0 < t → (-1) ^ m * iteratedDeriv m φ t = ψ t) (h12 : ψ 1 ≠ ψ 2) :
    IsCondPosDef m fun x y : EuclideanSpace ℝ (Fin d) ↦ φ (‖x - y‖ ^ 2) := by
  refine isCondPosDef_of_completelyMonotone φ m hφ hs (hψ.congr fun t ht ↦ h t ht) ?_ d
  rintro ⟨p, hp, hφp⟩
  -- The `m`-th derivative of a polynomial of degree at most `m` is constant.
  have hconst (t : ℝ) (ht : 0 < t) : ψ t = (-1) ^ m * (Polynomial.derivative^[m] p).coeff 0 := by
    have hev : φ =ᶠ[𝓝 t] p.eval :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hφp (Ioi_subset_Ici_self hs)
    have hdeg : (Polynomial.derivative^[m] p).natDegree ≤ 0 :=
      (p.natDegree_iterate_derivative m).trans (by omega)
    rw [← h t ht, hev.iteratedDeriv_eq m, p.iteratedDeriv,
      Polynomial.eq_C_of_natDegree_le_zero hdeg]
    simp
  exact h12 ((hconst 1 one_pos).trans (hconst 2 two_pos).symm)

/-- **Multiquadrics.** For real `β > 0` that is not an integer, and any `c`, the kernel
`(-1) ^ ⌈β⌉ (c² + ‖x - y‖²) ^ β` is conditionally positive definite of order `⌈β⌉` on every `ℝᵈ`. -/
theorem isCondPosDef_multiquadric (c : ℝ) {β : ℝ} (hβ : 0 < β) (hβn : ∀ n : ℕ, β ≠ n) :
    IsCondPosDef ⌈β⌉₊ fun x y : EuclideanSpace ℝ (Fin d) ↦
      (-1) ^ ⌈β⌉₊ * (c ^ 2 + ‖x - y‖ ^ 2) ^ β := by
  set m := ⌈β⌉₊
  have hβm : β < m := lt_of_le_of_ne (Nat.le_ceil β) (hβn m)
  have hpos {t : ℝ} (ht : 0 < t) : 0 < c ^ 2 + t := by positivity
  -- `D = β (β - 1) ⋯ (β - m + 1)` is positive.
  have hD : 0 < (descPochhammer ℝ m).eval β :=
    descPochhammer_pos (by linarith [Nat.ceil_lt_add_one hβ.le])
  have hCM : IsCompletelyMonotoneOnIoi fun t : ℝ ↦ (c ^ 2 + t) ^ (-(m - β)) := by
    have hcm := isCompletelyMonotoneOnIoi_rpow_neg (sub_nonneg.2 hβm.le)
    obtain rfl | hc := eq_or_ne c 0
    · simpa using hcm
    · simpa [add_comm] using
        (hcm.isCompletelyMonotone_comp_add_const (sq_pos_of_ne_zero hc)).isCompletelyMonotoneOnIoi
  refine isCondPosDef_of_iteratedDeriv_eq (φ := fun t ↦ (-1) ^ m * (c ^ 2 + t) ^ β)
    (ψ := fun t ↦ (descPochhammer ℝ m).eval β * (c ^ 2 + t) ^ (-(m - β)))
    ?_ ?_ (hCM.smul hD.le) (fun t _ ↦ ?_) ?_
  · exact (Continuous.rpow_const (by fun_prop) fun _ ↦ .inr hβ.le).const_mul _ |>.continuousOn
  · exact fun t ht ↦ (contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne
      (hpos ht).ne')).contDiffWithinAt
  · have hder : iteratedDeriv m (fun t ↦ (c ^ 2 + t) ^ β) t =
        (descPochhammer ℝ m).eval β * (c ^ 2 + t) ^ (β - m) := by
      rw [← Real.iter_deriv_rpow_const, ← iteratedDeriv_eq_iterate]
      exact congrFun (iteratedDeriv_comp_const_add m (fun u : ℝ ↦ u ^ β) _) t
    rw [iteratedDeriv_const_mul_field, hder, ← mul_assoc, ← mul_pow, neg_mul_neg, neg_sub]
    simp
  · intro h
    have := (Real.rpow_left_inj (hpos one_pos).le (hpos two_pos).le (by linarith)).1
      (mul_left_cancel₀ hD.ne' h)
    linarith

/-- **Powers.** For real `β > 0` that is not an even integer, the kernel
`(-1) ^ ⌈β / 2⌉ ‖x - y‖ ^ β` is conditionally positive definite of order `⌈β / 2⌉` on every `ℝᵈ`. -/
theorem isCondPosDef_power {β : ℝ} (hβ : 0 < β) (hβn : ∀ n : ℕ, β ≠ 2 * n) :
    IsCondPosDef ⌈β / 2⌉₊ fun x y : EuclideanSpace ℝ (Fin d) ↦
      (-1) ^ ⌈β / 2⌉₊ * ‖x - y‖ ^ β := by
  convert isCondPosDef_multiquadric (d := d) 0 (half_pos hβ)
    (fun n hn ↦ hβn n (by linarith)) using 4 with x y
  rw [zero_pow two_ne_zero, zero_add, ← Real.rpow_natCast_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

/-- The derivative of order `k + 1` of `t ^ k log t` is `k! / t`, also at `t = 0`, where both sides
are `0` by convention. -/
private theorem iteratedDeriv_succ_pow_mul_log (k : ℕ) (t : ℝ) :
    iteratedDeriv (k + 1) (fun t ↦ t ^ k * Real.log t) t = k.factorial / t := by
  obtain rfl | ht := eq_or_ne t 0
  · -- At `0`, the derivative of odd order of an even function, or of even order of an odd one.
    have hneg : (fun t : ℝ ↦ (-t) ^ k * Real.log (-t)) =
        fun t ↦ (-1) ^ k * (t ^ k * Real.log t) := by
      ext t
      rw [neg_pow, Real.log_neg_eq_log, mul_assoc]
    have h := iteratedDeriv_comp_neg (k + 1) (fun t : ℝ ↦ t ^ k * Real.log t) 0
    rw [hneg, iteratedDeriv_const_mul_field, pow_succ, neg_zero, smul_eq_mul] at h
    obtain h1 | h1 := neg_one_pow_eq_or ℝ k <;> rw [h1] at h <;> rw [div_zero] <;> linarith
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hev : deriv (fun t ↦ t ^ (k + 1) * Real.log t) =ᶠ[𝓝 t]
        fun t ↦ (k + 1) * (t ^ k * Real.log t) + t ^ k := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      rw [((hasDerivAt_pow (k + 1) s).fun_mul (Real.hasDerivAt_log hs)).deriv]
      field_simp
      simp
      ring
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_fun_add,
      iteratedDeriv_const_mul_field, ih _ ht]
    · simp [iteratedDeriv_pow, Nat.descFactorial_succ, Nat.factorial_succ, mul_div_assoc]
    · exact contDiffAt_const.mul ((contDiffAt_id.pow k).mul (Real.contDiffAt_log.2 ht))
    · exact contDiffAt_id.pow k

/-- **Thin-plate splines.** For `k ≥ 1`, the kernel `(-1) ^ (k + 1) ‖x - y‖ ^ (2k) log ‖x - y‖` is
conditionally positive definite of order `k + 1` on every `ℝᵈ`. The diagonal value is `0`, since
`Real.log 0 = 0`. -/
theorem isCondPosDef_thinPlate {k : ℕ} (hk : 1 ≤ k) :
    IsCondPosDef (k + 1) fun x y : EuclideanSpace ℝ (Fin d) ↦
      (-1) ^ (k + 1) * ‖x - y‖ ^ (2 * k) * Real.log ‖x - y‖ := by
  have key := isCondPosDef_of_iteratedDeriv_eq (d := d) (m := k + 1)
    (φ := fun t ↦ (-1) ^ (k + 1) / 2 * (t ^ k * Real.log t))
    (ψ := fun t ↦ k.factorial / 2 * t ^ (-(1 : ℝ)))
    ?_ ?_ ((isCompletelyMonotoneOnIoi_rpow_neg zero_le_one).smul (by positivity))
    (fun t _ ↦ ?_) ?_
  · convert key using 3 with x y
    rw [Real.log_pow, ← pow_mul]
    push_cast
    ring
  · refine ContinuousOn.mul continuousOn_const (Continuous.continuousOn ?_)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa only [pow_succ, mul_assoc] using (continuous_pow k).fun_mul Real.continuous_mul_log
  · exact fun t ht ↦ (contDiffAt_const.mul ((contDiffAt_id.pow k).mul
      (Real.contDiffAt_log.2 (mem_Ioi.1 ht).ne'))).contDiffWithinAt
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_succ_pow_mul_log, Real.rpow_neg_one]
    have : ((-1 : ℝ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; simp
    linear_combination (k.factorial / t / 2) * this
  · have := k.factorial_pos
    norm_num [Real.rpow_neg_one, this.ne']

end TauCeti
