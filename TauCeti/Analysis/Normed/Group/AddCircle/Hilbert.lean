/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# From the weighted cosecant form to the real-line Hilbert form

Contract a finite frequency set into a short arc of the unit circle. Its circular distances
then equal the scaled real-line distances, and the scaled cosecant kernel tends to the
reciprocal difference. A uniform bound for the weighted cosecant form thus gives the
weighted real-line bound with the same weights and the factor `π` in the constant.

This is the passage from (1.3) to (1.7) in H. L. Montgomery and R. C. Vaughan,
*Hilbert's inequality*, J. London Math. Soc. (2) 8 (1974), 73–82, §4.
-/

public section

open Filter
open scoped Real Topology

namespace TauCeti

/-- The scaled cosecant forms tend to the real-line Hilbert form as the scale tends to zero
from above. With division totalized at zero, no distinctness hypothesis is needed for this
limit: a repeated frequency gives zero in both forms. -/
theorem tendsto_pi_mul_sum_div_sin {ι : Type*} (s : Finset ι) (freq : ι → ℝ) (u : ι → ℂ) :
    Tendsto (fun t : ℝ ↦ (↑(π * t) : ℂ) *
      ∑ i ∈ s, ∑ j ∈ s, u i * star (u j) / (↑(Real.sin (π * (t * freq i - t * freq j))) : ℂ))
      (𝓝[>] 0) (𝓝 (∑ i ∈ s, ∑ j ∈ s, u i * star (u j) / (↑(freq i - freq j) : ℂ))) := by
  simp only [Finset.mul_sum]
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
  by_cases h : freq i = freq j
  · simp [h]
  let d := freq i - freq j
  have hd : d ≠ 0 := sub_ne_zero.mpr h
  have hcont : Continuous fun t : ℝ ↦
      (↑(d * Real.sinc (π * t * d)) : ℂ) := by fun_prop
  have hden : Tendsto (fun t : ℝ ↦ (↑(d * Real.sinc (π * t * d)) : ℂ))
      (𝓝[>] 0) (𝓝 (d : ℂ)) := by
    simpa using hcont.continuousWithinAt.tendsto (s := Set.Ioi 0) (x := 0)
  refine (tendsto_const_nhds.div hden (Complex.ofReal_ne_zero.mpr hd)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have he : π * (t * freq i - t * freq j) = π * t * d := by dsimp [d]; ring
  have ht' : π * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht.ne'
  rw [Pi.div_apply, he, Real.sinc_of_ne_zero (mul_ne_zero ht' hd)]
  have harg : d * (Real.sin (π * t * d) / (π * t * d)) = Real.sin (π * t * d) / (π * t) := by
    field_simp
  simp only [harg, Complex.ofReal_div, div_div_eq_mul_div, mul_div_assoc,
    mul_comm (u i * star (u j))]

/-- A bound with constant `C` for the cosecant form on frequency sets of diameter less than
`1 / 2` gives the real-line Hilbert inequality with constant `π * C`. The positive weights
need only be lower bounds on the distances from each frequency to the other ones, and the
same weights can be used after passage to the line. -/
theorem norm_sum_div_sub_le_of_cosecant {ι : Type*} (s : Finset ι) {C : ℝ} (u : ι → ℂ)
    (hc : ∀ (x δ : ι → ℝ), (∀ i ∈ s, ∀ j ∈ s, |x i - x j| < 1 / 2) →
      (∀ i ∈ s, 0 < δ i) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) →
      ‖∑ i ∈ s, ∑ j ∈ s, u i * star (u j) / (↑(Real.sin (π * (x i - x j))) : ℂ)‖ ≤
        C * ∑ i ∈ s, ‖u i‖ ^ 2 / δ i)
    {freq δ : ι → ℝ} (hδ : ∀ i ∈ s, 0 < δ i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ i ≤ |freq i - freq j|) :
    ‖∑ i ∈ s, ∑ j ∈ s, u i * star (u j) / (↑(freq i - freq j) : ℂ)‖ ≤
      (π * C) * ∑ i ∈ s, ‖u i‖ ^ 2 / δ i := by
  refine le_of_tendsto (tendsto_pi_mul_sum_div_sin s freq u).norm ?_
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ s, ∀ j ∈ s, |t * freq i - t * freq j| < 1 / 2 := by
    refine (s.eventually_all.mpr fun i _ ↦ s.eventually_all.mpr fun j _ ↦ ?_)
    have hcont : Continuous fun t : ℝ ↦ |t * freq i - t * freq j| := by fun_prop
    have ht : Tendsto (fun t : ℝ ↦ |t * freq i - t * freq j|) (𝓝[>] 0) (𝓝 0) := by
      simpa using hcont.continuousWithinAt.tendsto (s := Set.Ioi 0) (x := 0)
    exact ht.eventually_lt_const (by norm_num)
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
  have hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      t * δ i ≤ ‖((t * freq i - t * freq j : ℝ) : UnitAddCircle)‖ := by
    intro i hi j hj hij
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using (ht i hi j hj).le),
      ← mul_sub, abs_mul, abs_of_pos htpos]
    exact mul_le_mul_of_nonneg_left (hsep i hi j hj hij) htpos.le
  have hb := hc (fun i ↦ t * freq i) (fun i ↦ t * δ i) ht
    (fun i hi ↦ mul_pos htpos (hδ i hi)) hs
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos Real.pi_pos htpos)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  field_simp [htpos.ne', (hδ i hi).ne']

end TauCeti
