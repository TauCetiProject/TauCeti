/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic
public import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Positive-time derivatives of multiplication semigroups

The real-time orbit of the multiplication semigroup on real ℓᵖ with a nonnegative multiplier
is differentiable to every order at positive times. Its `n`th derivative acts coordinatewise
by multiplication by `(-m)^n exp (-t m)` and has norm at most `n! t⁻ⁿ ‖x‖`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Section I.4.c, for multiplication semigroups.
* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.2, for the spectral heat smoothing estimate.
-/

public section

open Filter
open scoped NNReal ENNReal Topology

namespace TauCeti.Semigroups.ContractionSemigroup

variable {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- At nonnegative real times, the orbit of the ℓᵖ multiplication semigroup is the coordinatewise
exponential. -/
@[simp]
theorem ofLpMultiplication_realOperator_apply (hp : p ≠ ∞) (m : ι → ℝ≥0)
    {t : ℝ} (ht : 0 ≤ t) (x : lp (fun _ : ι ↦ ℝ) p) (i : ι) :
    (ofLpMultiplication hp m).toStronglyContinuousSemigroup.realOperator t x i =
      Real.exp (-(t * m i)) * x i := by
  simp only [toStronglyContinuousSemigroup_realOperator_apply,
    ofLpMultiplication_apply_apply_apply, Real.coe_toNNReal t ht]

/-- At positive time, every iterated derivative of a real ℓᵖ multiplication semigroup orbit
is differentiable. Its derivative acts by multiplication by `(-m)^(n+1) exp (-tm)`. -/
theorem exists_hasDerivAt_ofLpMultiplication_iteratedDeriv (hp : p ≠ ∞) (m : ι → ℝ≥0)
    (x : lp (fun _ : ι ↦ ℝ) p) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    let S := (ofLpMultiplication hp m).toStronglyContinuousSemigroup
    ∃ y, HasDerivAt (iteratedDeriv n (fun s ↦ S.realOperator s x)) y t ∧
      ∀ i, y i = (-(m i : ℝ)) ^ (n + 1) * Real.exp (-(t * m i)) * x i := by
  let S := (ofLpMultiplication hp m).toStronglyContinuousSemigroup
  suffices h : ∀ n, (∀ t > 0, ∀ i, iteratedDeriv n (fun s ↦ S.realOperator s x) t i =
      (-(m i : ℝ)) ^ n * Real.exp (-(t * m i)) * x i) →
      ∀ t > 0, ∃ y, HasDerivAt (iteratedDeriv n (fun s ↦ S.realOperator s x)) y t ∧
        ∀ i, y i = (-(m i : ℝ)) ^ (n + 1) * Real.exp (-(t * m i)) * x i by
    induction n generalizing t with
    | zero =>
      exact h 0 (fun r hr i ↦ by simpa only [iteratedDeriv_zero, pow_zero, one_mul] using
        ofLpMultiplication_realOperator_apply hp m hr.le x i) t ht
    | succ n ih =>
      refine h (n + 1) (fun r hr i ↦ ?_) t ht
      obtain ⟨y, hd, hy⟩ := ih hr
      rw [iteratedDeriv_succ, hd.deriv, hy]
  intro k hcoords t ht
  let a := t / 2
  let y := iteratedDeriv k (fun s ↦ S.realOperator s x) a
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have horbit (r : ℝ) (hr : a < r) (i : ι) :
      S.realOperator (r - a) y i = (-(m i : ℝ)) ^ k * Real.exp (-(r * m i)) * x i := by
    rw [ofLpMultiplication_realOperator_apply hp m (sub_nonneg.mpr hr.le)]
    simp only [y, hcoords a ha i]
    have hexp : Real.exp (-((r - a) * m i)) * Real.exp (-(a * m i)) =
        Real.exp (-(r * m i)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination ((-(m i : ℝ)) ^ k * x i) * hexp
  have heq : (fun r ↦ S.realOperator (r - a) y) =ᶠ[𝓝 t]
      iteratedDeriv k (fun s ↦ S.realOperator s x) := by
    filter_upwards [eventually_gt_nhds hat] with r hr
    ext i
    rw [horbit r hr i, hcoords r (ha.trans hr) i]
  have hmid : 0 < (t - a) / 2 := half_pos (sub_pos.mpr hat)
  have hdom : S.realOperator ((t - a) / 2) y ∈ S.domain := by
    rw [toStronglyContinuousSemigroup_realOperator_apply]
    exact ofLpMultiplication_apply_mem_domain hp m (Real.toNNReal_pos.mpr hmid) y
  have hd := S.hasDerivAt_realOperator_of_mem_domain hmid.le
    (half_lt_self (sub_pos.mpr hat)) hdom
  refine ⟨_, (hd.comp_sub_const t a).congr_of_eventuallyEq heq.symm, fun i ↦ ?_⟩
  dsimp only [S] at *
  rw [ofLpMultiplication_generator_apply_apply, horbit t hat i]
  ring

/-- The `n`th positive-time derivative of the ℓᵖ multiplication semigroup orbit multiplies
each coordinate by `(-m)^n exp (-tm)`, including the orbit itself for `n = 0`. -/
theorem ofLpMultiplication_iteratedDeriv_apply (hp : p ≠ ∞) (m : ι → ℝ≥0)
    (x : lp (fun _ : ι ↦ ℝ) p) (n : ℕ) {t : ℝ} (ht : 0 < t) (i : ι) :
    iteratedDeriv n (fun s ↦ (ofLpMultiplication hp m).toStronglyContinuousSemigroup.realOperator
      s x) t i = (-(m i : ℝ)) ^ n * Real.exp (-(t * m i)) * x i := by
  cases n with
  | zero => simpa only [iteratedDeriv_zero, pow_zero, one_mul] using
      ofLpMultiplication_realOperator_apply hp m ht.le x i
  | succ n =>
    obtain ⟨_, hd, h⟩ := exists_hasDerivAt_ofLpMultiplication_iteratedDeriv hp m x n ht
    rw [iteratedDeriv_succ, hd.deriv, h]

/-- For `1 ≤ p < ∞` and `t > 0`, the `n`th derivative of the multiplication semigroup
orbit on ℓᵖ is bounded by `n! / t^n` times the norm of the initial vector. -/
theorem norm_ofLpMultiplication_iteratedDeriv_le (hp : p ≠ ∞) (m : ι → ℝ≥0)
    (x : lp (fun _ : ι ↦ ℝ) p) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖iteratedDeriv n (fun s ↦ (ofLpMultiplication hp m).toStronglyContinuousSemigroup.realOperator
      s x) t‖ ≤ n.factorial / t ^ n * ‖x‖ := by
  let c : ℝ := n.factorial / t ^ n
  calc
    _ ≤ ‖c • x‖ := lp.norm_mono (by
      exact ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))) fun i ↦ by
        simp only [ofLpMultiplication_iteratedDeriv_apply hp m x n ht, norm_mul, norm_pow,
          norm_neg, Real.norm_eq_abs, abs_of_nonneg (m i).coe_nonneg,
          abs_of_nonneg (Real.exp_nonneg _)]
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (show 0 ≤ c from by dsimp [c]; positivity)]
        gcongr
        simpa only [c, neg_mul] using TauCeti.pow_mul_exp_neg_mul_le ht (m i).coe_nonneg n
    _ = _ := by rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c)]

end TauCeti.Semigroups.ContractionSemigroup
