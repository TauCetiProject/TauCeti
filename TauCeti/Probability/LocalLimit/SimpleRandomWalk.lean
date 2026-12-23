/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.RandomWalk.Simple
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.LocalLimit.DeMoivreLaplace
import TauCeti.Probability.RandomWalk.Endpoints

/-!
# The local limit theorem for the simple random walk

At time `m` the simple random walk `S` is at an integer of the parity of `m`. The integers of a
given parity have spacing `2`, so at the space scale `√N` and the time scale `N` the local
probabilities are compared with the Gaussian density after multiplication by `√N / 2`: if
`m / N → t > 0`, `j / √N → x` and `m + j` is even, then

`(√N / 2) · P(S m = j) → (2π t)^(-1/2) exp (-x² / 2t)`.

The time and the space are scaled by the same external parameter `N`, not by `m`. This is the form
used for the joint law of the positions at several times.

## Main results

* `IsSimpleRandomWalk.tendsto_sqrt_div_two_mul_measureReal_partialSum_eq`: the local limit
  theorem at the scale of the time `m` itself.
* `IsSimpleRandomWalk.tendsto_sqrt_div_two_mul_measureReal_partialSum_eq_of_tendsto_div`:
  the local limit theorem at the scale of an external parameter `N`.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), 155–211, arXiv:1101.4856v2, Lemma 2.11, p. 12.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace TauCeti.Probability.IsSimpleRandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

variable {ι : Type*} {l : Filter ι} {m : ι → ℕ} {j : ι → ℤ}

/-- **The local limit theorem for the simple random walk.** If `m → ∞`, `j / √m → x` and `m + j` is
even, then `(√m / 2) · P(S m = j)` tends to the standard Gaussian density at `x`. -/
theorem tendsto_sqrt_div_two_mul_measureReal_partialSum_eq (h : IsSimpleRandomWalk P ξ) {x : ℝ}
    (hm : Tendsto m l atTop) (hj : Tendsto (fun i ↦ (j i : ℝ) / √(m i)) l (𝓝 x))
    (hpar : ∀ᶠ i in l, Even ((m i : ℤ) + j i)) :
    Tendsto (fun i ↦ √(m i) / 2 * P.real {ω | partialSum ξ (m i) ω = j i}) l
      (𝓝 (gaussianPDFReal 0 1 x)) := by
  have hm' : Tendsto (fun i ↦ √(m i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  -- Eventually `|j| ≤ m`, since `|j| / √m` is bounded and `√m → ∞`.
  have hle : ∀ᶠ i in l, |j i| ≤ m i := by
    filter_upwards [hj.abs.eventually_lt_const (lt_add_one |x|),
      hm'.eventually_ge_atTop (|x| + 1), hm'.eventually_gt_atTop 0] with i h1 h2 h3
    rw [abs_div, abs_of_pos h3, div_lt_iff₀ h3] at h1
    have : |(j i : ℝ)| ≤ m i :=
      h1.le.trans ((mul_le_mul_of_nonneg_right h2 h3.le).trans_eq (Real.mul_self_sqrt (by simp)))
    exact_mod_cast this
  -- The binomial local limit theorem compares `√m P(S m = j)` with a Gaussian density at
  -- `j / (2 √m)`.
  have hdens (y : ℝ) : gaussianPDFReal 0 ((1 / 2 : ℝ) * (1 - 1 / 2)).toNNReal (1 / 2 * y) / 2 =
      gaussianPDFReal 0 1 y := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 * 1 by norm_num,
      gaussianPDFReal_zero_toNNReal_sq_mul_mul one_half_pos]
    simp
  have hclose : Tendsto (fun i ↦ √(m i) / 2 * P.real {ω | partialSum ξ (m i) ω = j i} -
      gaussianPDFReal 0 1 ((j i : ℝ) / √(m i))) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hbin := binomial_localLimit (p := unitInterval.half) (by norm_num) (by norm_num) ε hε
    filter_upwards [hm.eventually hbin, hle, hpar] with i hi hji hpi
    -- The walk is at `j` after `k = (m + j) / 2` up-steps.
    obtain ⟨k, hk⟩ : ∃ k : ℕ, j i = 2 * (k : ℤ) - m i := by
      refine ⟨(((m i : ℤ) + j i) / 2).toNat, ?_⟩
      have := abs_le.1 hji
      have := Int.even_iff.1 hpi
      omega
    have hkj : (j i : ℝ) = 2 * k - m i := by exact_mod_cast hk
    have hi := hi k
    rw [← h.measureReal_partialSum_eq_binomial, ← hk, unitInterval.coe_half,
      show ((k : ℝ) - m i * (1 / 2)) / √(m i) = 1 / 2 * (j i / √(m i)) by rw [hkj]; ring] at hi
    rw [Real.dist_eq, sub_zero, ← hdens, div_mul_eq_mul_div, ← sub_div, abs_div, abs_two]
    linarith
  have hcont : Continuous (gaussianPDFReal 0 1) :=
    (contDiff_gaussianPDFReal 0 1 (n := 0)).continuous
  simpa using hclose.add ((hcont.tendsto x).comp hj)

/-- **The local limit theorem for the simple random walk at an external scale.** If `N → ∞`,
`m / N → t > 0`, `j / √N → x` and `m + j` is even, then `(√N / 2) · P(S m = j)` tends to the density
at `x` of the centred Gaussian law of variance `t`. -/
theorem tendsto_sqrt_div_two_mul_measureReal_partialSum_eq_of_tendsto_div
    (h : IsSimpleRandomWalk P ξ) {N : ι → ℝ} {t x : ℝ} (ht : 0 < t) (hN : Tendsto N l atTop)
    (hm : Tendsto (fun i ↦ (m i : ℝ) / N i) l (𝓝 t))
    (hj : Tendsto (fun i ↦ (j i : ℝ) / √(N i)) l (𝓝 x))
    (hpar : ∀ᶠ i in l, Even ((m i : ℤ) + j i)) :
    Tendsto (fun i ↦ √(N i) / 2 * P.real {ω | partialSum ξ (m i) ω = j i}) l
      (𝓝 (gaussianPDFReal 0 t.toNNReal x)) := by
  have hst : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hratio : Tendsto (fun i ↦ √((m i : ℝ) / N i)) l (𝓝 √t) := hm.sqrt
  have hmtop : Tendsto m l atTop := by
    refine tendsto_natCast_atTop_iff (R := ℝ).1 ((hm.pos_mul_atTop ht hN).congr' ?_)
    filter_upwards [hN.eventually_gt_atTop 0] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have hj' : Tendsto (fun i ↦ (j i : ℝ) / √(m i)) l (𝓝 (x / √t)) := by
    refine (hj.div hratio hst).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with i hi
    rw [Pi.div_apply, Real.sqrt_div (Nat.cast_nonneg _),
      div_div_div_cancel_right₀ (Real.sqrt_pos.2 hi).ne']
  have hlim := (h.tendsto_sqrt_div_two_mul_measureReal_partialSum_eq hmtop hj' hpar).div hratio hst
  rw [gaussianPDFReal_eq_gaussianPDFReal_zero_one, sub_zero, Real.coe_toNNReal _ ht.le]
  refine hlim.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0, hmtop.eventually_gt_atTop 0] with i hi hmi
  have hmi' : √(m i : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hmi)).ne'
  rw [Pi.div_apply, Real.sqrt_div (Nat.cast_nonneg _)]
  field_simp

end TauCeti.Probability.IsSimpleRandomWalk
