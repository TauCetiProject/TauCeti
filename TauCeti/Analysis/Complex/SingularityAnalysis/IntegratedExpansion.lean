/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SingularityAnalysis.Integration

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Integrability.Cpow
import TauCeti.Analysis.SpecialFunctions.Integrals.ComplexPower

/-!
# Termwise integration of singular expansions

Let `f` be holomorphic on a Δ-domain `Δ(φ, R)`, `0 ≤ φ`, with values in a complex Banach space, let
`∫₀ᶻ f = ∫₀¹ z f(t z) dt` be its integral along the segment `[0, z]`, and let `aᵢ ≠ -1` be finitely
many complex exponents. A singular expansion of `f` as `z → 1` in `Δ(φ, R)` can be integrated term
by term (Flajolet–Sedgewick, Theorem VI.9, (54) and (55)).

* If `A < -1` and `f(z) = ∑ᵢ (1 - z) ^ aᵢ cᵢ + O(|1 - z| ^ A)`, then
  `∫₀ᶻ f = -∑ᵢ (1 - z) ^ (aᵢ + 1) / (aᵢ + 1) cᵢ + O(|1 - z| ^ (A + 1))`. Constants and logarithms
  are absorbed by the remainder.
* If `-1 < A` and `f(z) = ∑ᵢ (1 - z) ^ aᵢ cᵢ + (1 - z)⁻¹ b + O(|1 - z| ^ A)`, then
  `∫₀ᶻ f = L₀ - ∑ᵢ (1 - z) ^ (aᵢ + 1) / (aᵢ + 1) cᵢ - log (1 - z) b + O(|1 - z| ^ (A + 1))`, with
  the integration constant
  `L₀ = ∑_{Re aᵢ ≤ -1} cᵢ / (aᵢ + 1) +
    ∫₀¹ (f(t) - ∑_{Re aᵢ ≤ -1} (1 - t) ^ aᵢ cᵢ - (1 - t)⁻¹ b) dt`,
  where the terms that are not integrable at `1` are subtracted before integrating. The term
  `(1 - z)⁻¹ b`, whose primitive is logarithmic, is excluded in Flajolet–Sedgewick; `b = 0` is their
  case.

The remainder is integrated in `TauCeti.Analysis.Complex.SingularityAnalysis.Integration`; the
corresponding termwise differentiation is
`TauCeti.iteratedDeriv_sub_sum_isBigO_of_sub_sum_isBigO`.

## Main results

* `TauCeti.integral_add_sum_isBigO_of_lt_neg_one`: the integrated expansion for `A < -1`.
* `TauCeti.intervalIntegrable_sub_sum_sub_inv`: for `-1 < A`, the integrand of `L₀` is integrable
  on `[0, 1]`.
* `TauCeti.integral_add_sum_add_log_sub_isBigO_of_neg_one_lt`: the integrated expansion with its
  constant `L₀` for `-1 < A`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.9, p. 420, proof pp. 421–422.
-/

public section

open Asymptotics Complex Filter Metric Set MeasureTheory
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} {s : Finset ι}
  {a : ι → ℂ} {c : ι → E} {b : E} {f : ℂ → E} {φ R A : ℝ}

/-- The singular terms are holomorphic on `Δ(φ, R)` for `0 ≤ φ`. -/
private theorem differentiableOn_sum_add_inv (hφ : 0 ≤ φ) (s : Finset ι) (a : ι → ℂ) (c : ι → E)
    (b : E) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑ i ∈ s, (1 - z) ^ a i • c i + (1 - z)⁻¹ • b)
      (deltaDomain φ R) := fun z hz ↦ by
  have hslit := one_sub_mem_slitPlane_of_mem_deltaDomain hφ hz
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - z) z := by fun_prop
  exact ((DifferentiableAt.fun_sum fun i _ ↦ (h1.cpow_const hslit).smul_const (c i)).add
    ((h1.inv (slitPlane_ne_zero hslit)).smul_const b)).differentiableWithinAt

/-- The integral of the singular terms along the segment from `0` to a point `z` of `Δ(φ, R)`. -/
private theorem integral_smul_sum_add_inv [CompleteSpace E] (hφ : 0 ≤ φ) (ha : ∀ i ∈ s, a i ≠ -1)
    {z : ℂ} (hz : z ∈ deltaDomain φ R) :
    ∫ t in (0 : ℝ)..1, z • (∑ i ∈ s, (1 - t * z) ^ a i • c i + (1 - t * z)⁻¹ • b) =
      ∑ i ∈ s, (a i + 1)⁻¹ • c i -
        (∑ i ∈ s, ((1 - z) ^ (a i + 1) / (a i + 1)) • c i + log (1 - z) • b) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 0 + t • z ∈ deltaDomain φ R := fun t ht ↦ by
    simpa using (starConvex_deltaDomain hφ).smul_mem hz ht.1 ht.2
  have hderiv : ∀ w ∈ deltaDomain φ R, HasDerivAt
      (fun w : ℂ ↦ -(∑ i ∈ s, ((1 - w) ^ (a i + 1) / (a i + 1)) • c i + log (1 - w) • b))
      (∑ i ∈ s, (1 - w) ^ a i • c i + (1 - w)⁻¹ • b) w := fun w hw ↦ by
    have hslit := one_sub_mem_slitPlane_of_mem_deltaDomain hφ hw
    have h1 := (hasDerivAt_id' w).const_sub 1
    refine ((HasDerivAt.fun_sum fun i _ ↦ (((h1.cpow_const (c := a i + 1) hslit).div_const
      (a i + 1)).smul_const (c i))).add ((h1.clog hslit).smul_const b)).neg.congr_deriv ?_
    rw [neg_add, ← Finset.sum_neg_distrib, ← neg_smul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : a i + 1 ≠ 0 := fun h ↦ ha i hi (eq_neg_of_add_eq_zero_left h)
      rw [← neg_smul, add_sub_cancel_right]
      congr 1
      field_simp
    · rw [neg_div, neg_neg, one_div]
  have h := intervalIntegral.integral_unitInterval_deriv_eq_sub (z₀ := 0) (z₁ := z)
    (f' := fun w : ℂ ↦ ∑ i ∈ s, (1 - w) ^ a i • c i + (1 - w)⁻¹ • b)
    ((differentiableOn_sum_add_inv hφ s a c b).continuousOn.comp (by fun_prop) hmem)
    fun t ht ↦ hderiv _ (hmem t ht)
  rw [intervalIntegral.integral_smul]
  simpa [real_smul, sub_eq_add_neg, add_comm] using h

/-- On `Δ(φ, R)` the integral of `f` along `[0, z]` is that of the remainder, plus the integrated
singular terms. -/
private theorem integral_smul_eq_add [CompleteSpace E] (hφ : 0 ≤ φ)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R)) (ha : ∀ i ∈ s, a i ≠ -1)
    {z : ℂ} (hz : z ∈ deltaDomain φ R) :
    (∫ t in (0 : ℝ)..1, z • f (t * z)) +
        (∑ i ∈ s, ((1 - z) ^ (a i + 1) / (a i + 1)) • c i + log (1 - z) • b) =
      (∫ t in (0 : ℝ)..1,
        z • (f (t * z) - (∑ i ∈ s, (1 - t * z) ^ a i • c i + (1 - t * z)⁻¹ • b))) +
        ∑ i ∈ s, (a i + 1)⁻¹ • c i := by
  have hmaps : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (uIcc 0 1) (deltaDomain φ R) := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    simpa using (starConvex_deltaDomain hφ).smul_mem hz ht.1 ht.2
  have hint {g : ℂ → E} (hg : DifferentiableOn ℂ g (deltaDomain φ R)) :
      IntervalIntegrable (fun t : ℝ ↦ z • g (t * z)) volume 0 1 :=
    ((hg.continuousOn.comp (by fun_prop) hmaps).const_smul z).intervalIntegrable
  simp only [smul_sub]
  rw [intervalIntegral.integral_sub (hint hf) (hint (differentiableOn_sum_add_inv hφ s a c b)),
    integral_smul_sum_add_inv hφ ha hz]
  abel

/-- **Integrated singular expansion, remainder larger than `|1 - z|⁻¹`** (Flajolet–Sedgewick,
Theorem VI.9, (54)). Let `0 ≤ φ`, let `f` be holomorphic on `Δ(φ, R)`, and suppose
`f(z) = ∑ᵢ (1 - z) ^ aᵢ cᵢ + O(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)`, with `A < -1`. Then the
integral `∫₀ᶻ f = ∫₀¹ z f(t z) dt` along the segment `[0, z]` satisfies
`∫₀ᶻ f = -∑ᵢ (1 - z) ^ (aᵢ + 1) / (aᵢ + 1) cᵢ + O(|1 - z| ^ (A + 1))`. A term with `aᵢ = -1`, whose
primitive is logarithmic, is of the order of the remainder; in this formula it is `0`, since
division by `0` gives `0`. -/
theorem integral_add_sum_isBigO_of_lt_neg_one [CompleteSpace E] (hφ : 0 ≤ φ)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R))
    (hO : (fun z : ℂ ↦ f z - ∑ i ∈ s, (1 - z) ^ a i • c i)
      =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) (hA : A < -1) :
    (fun z : ℂ ↦ (∫ t in (0 : ℝ)..1, z • f (t * z)) +
        ∑ i ∈ s, ((1 - z) ^ (a i + 1) / (a i + 1)) • c i)
      =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (A + 1) := by
  -- Near `1`, `|1 - z| ^ p` dominates `|1 - z| ^ q` for `p ≤ q`.
  have hpow {p q : ℝ} (hpq : p ≤ q) : (fun z : ℂ ↦ ‖1 - z‖ ^ q)
      =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ p := by
    refine IsBigO.of_bound' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) one_pos)]
      with z hz hzb
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzb
    have hz1 : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (mem_deltaDomain.1 hz).2.1.symm)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_ge hz1 hzb.le hpq
  -- The terms with exponent `-1` belong to the remainder.
  have hO' : (fun z : ℂ ↦ f z -
      (∑ i ∈ s with a i ≠ -1, (1 - z) ^ a i • c i + (1 - z)⁻¹ • (0 : E)))
      =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A := by
    have hinv : (fun z : ℂ ↦ (1 - z)⁻¹ • ∑ i ∈ s with ¬ a i ≠ -1, c i)
        =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A := by
      refine (IsBigO.of_bound ‖∑ i ∈ s with ¬ a i ≠ -1, c i‖ (.of_forall fun z ↦ ?_)).trans
        (hpow hA.le)
      rw [norm_smul, norm_inv, Real.rpow_neg_one, norm_inv, norm_norm, mul_comm]
    refine (hO.add hinv).congr_left fun z ↦ ?_
    have hres : ∑ i ∈ s with ¬ a i ≠ -1, (1 - z) ^ a i • c i =
        (1 - z)⁻¹ • ∑ i ∈ s with ¬ a i ≠ -1, c i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [not_ne_iff.1 (Finset.mem_filter.1 hi).2, cpow_neg_one]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ a i ≠ -1), hres, smul_zero]
    abel
  have hconst : (fun _ : ℂ ↦ ∑ i ∈ s with a i ≠ -1, (a i + 1)⁻¹ • c i)
      =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (A + 1) :=
    (isBigO_const_const _ one_ne_zero _).trans
      ((hpow (by linarith : A + 1 ≤ 0)).congr_left fun z ↦ Real.rpow_zero _)
  refine ((integral_isBigO_of_isBigO_of_lt_neg_one hφ
    (hf.sub (differentiableOn_sum_add_inv hφ _ a c 0)) hO' hA).add hconst).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with z hz
  refine (integral_smul_eq_add hφ hf (fun i hi ↦ (Finset.mem_filter.1 hi).2) hz).symm.trans ?_
  rw [smul_zero, add_zero]
  congr 1
  exact Finset.sum_filter_of_ne fun i _ hi h ↦ hi (by simp [h])

/-- The terms with `-1 < Re aᵢ` are integrable on `[0, 1]`. -/
private theorem intervalIntegrable_sum_filter (s : Finset ι) (a : ι → ℂ) (c : ι → E) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ s with ¬ (a i).re ≤ -1, (1 - (t : ℂ)) ^ a i • c i)
      volume 0 1 := by
  refine (IntervalIntegrable.sum _ fun i hi ↦ ?_).congr fun t _ ↦ Finset.sum_apply t _ _
  exact (intervalIntegrable_one_sub_ofReal_cpow (not_le.1 (Finset.mem_filter.1 hi).2)
    0).smul_continuousOn continuousOn_const

/-- The integral over `[0, 1]` of the terms with `-1 < Re aᵢ`. -/
private theorem integral_sum_filter [CompleteSpace E] (s : Finset ι) (a : ι → ℂ) (c : ι → E) :
    ∫ t in (0 : ℝ)..1, ∑ i ∈ s with ¬ (a i).re ≤ -1, (1 - (t : ℂ)) ^ a i • c i =
      ∑ i ∈ s with ¬ (a i).re ≤ -1, (a i + 1)⁻¹ • c i := by
  have hre {i : ι} (hi : i ∈ s.filter fun i ↦ ¬ (a i).re ≤ -1) : -1 < (a i).re :=
    not_le.1 (Finset.mem_filter.1 hi).2
  rw [intervalIntegral.integral_finsetSum fun i hi ↦
    (intervalIntegrable_one_sub_ofReal_cpow (hre hi) 0).smul_continuousOn continuousOn_const]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [intervalIntegral.integral_smul_const, integral_one_sub_ofReal_cpow (hre hi), ofReal_zero,
    sub_zero, one_cpow, one_div]

/-- Subtracting only the terms with `Re aᵢ ≤ -1` leaves the remainder plus the other terms. -/
private theorem sub_sum_filter_eq (x : E) (z : ℂ) :
    x - (∑ i ∈ s with (a i).re ≤ -1, (1 - z) ^ a i • c i + (1 - z)⁻¹ • b) =
      x - (∑ i ∈ s, (1 - z) ^ a i • c i + (1 - z)⁻¹ • b) +
        ∑ i ∈ s with ¬ (a i).re ≤ -1, (1 - z) ^ a i • c i := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ (a i).re ≤ -1)]
  abel

/-- **Integrability of the integrand of the integration constant.** Let `φ < π` and `1 ≤ R`,
let `f` be continuous on `Δ(φ, R)`, and suppose
`f(z) = ∑ᵢ (1 - z) ^ aᵢ cᵢ + (1 - z)⁻¹ b + O(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)`, with
`-1 < A`. Then `f(t) - ∑_{Re aᵢ ≤ -1} (1 - t) ^ aᵢ cᵢ - (1 - t)⁻¹ b` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_sub_sum_sub_inv (hφπ : φ < Real.pi) (hR : 1 ≤ R)
    (hf : ContinuousOn f (deltaDomain φ R))
    (hO : (fun z : ℂ ↦ f z - (∑ i ∈ s, (1 - z) ^ a i • c i + (1 - z)⁻¹ • b))
      =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) (hA : -1 < A) :
    IntervalIntegrable (fun t : ℝ ↦ f t -
      (∑ i ∈ s with (a i).re ≤ -1, (1 - (t : ℂ)) ^ a i • c i + (1 - (t : ℂ))⁻¹ • b))
      volume 0 1 := by
  -- For negative `φ`, pass to the smaller domain `Δ(0, R)`.
  have hsub := deltaDomain_subset_deltaDomain (le_max_left φ 0) (le_refl R)
  simp only [sub_sum_filter_eq]
  exact (intervalIntegrable_of_isBigO_deltaDomain (max_lt hφπ Real.pi_pos) hR
    ((hf.mono hsub).sub (differentiableOn_sum_add_inv (le_max_right φ 0) s a c b).continuousOn)
    (hO.mono (nhdsWithin_mono _ hsub)) hA).add
    (intervalIntegrable_sum_filter s a c)

/-- **Integrated singular expansion, remainder smaller than `|1 - z|⁻¹`** (Flajolet–Sedgewick,
Theorem VI.9, (55)). Let `0 ≤ φ`, let `f` be holomorphic on `Δ(φ, R)`, and suppose
`f(z) = ∑ᵢ (1 - z) ^ aᵢ cᵢ + (1 - z)⁻¹ b + O(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)`, with all
`aᵢ ≠ -1` and `-1 < A`. Then the integral `∫₀ᶻ f = ∫₀¹ z f(t z) dt` along the segment `[0, z]`
satisfies
`∫₀ᶻ f = L₀ - ∑ᵢ (1 - z) ^ (aᵢ + 1) / (aᵢ + 1) cᵢ - log (1 - z) b + O(|1 - z| ^ (A + 1))` with
`L₀ = ∑_{Re aᵢ ≤ -1} cᵢ / (aᵢ + 1) + ∫₀¹ (f(t) - ∑_{Re aᵢ ≤ -1} (1 - t) ^ aᵢ cᵢ - (1 - t)⁻¹ b) dt`.
The integrand of `L₀` is integrable when `φ < π` and `1 ≤ R`
(`TauCeti.intervalIntegrable_sub_sum_sub_inv`); otherwise `1` is not in the closure of `Δ(φ, R)` and
the statement holds vacuously. -/
theorem integral_add_sum_add_log_sub_isBigO_of_neg_one_lt [CompleteSpace E] (hφ : 0 ≤ φ)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R)) (ha : ∀ i ∈ s, a i ≠ -1)
    (hO : (fun z : ℂ ↦ f z - (∑ i ∈ s, (1 - z) ^ a i • c i + (1 - z)⁻¹ • b))
      =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) (hA : -1 < A) :
    (fun z : ℂ ↦ (∫ t in (0 : ℝ)..1, z • f (t * z)) +
        (∑ i ∈ s, ((1 - z) ^ (a i + 1) / (a i + 1)) • c i + log (1 - z) • b) -
        (∑ i ∈ s with (a i).re ≤ -1, (a i + 1)⁻¹ • c i + ∫ t in (0 : ℝ)..1, (f t -
          (∑ i ∈ s with (a i).re ≤ -1, (1 - (t : ℂ)) ^ a i • c i + (1 - (t : ℂ))⁻¹ • b))))
      =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (A + 1) := by
  rcases (𝓝[deltaDomain φ R] (1 : ℂ)).eq_or_neBot with hbot | hne
  · rw [hbot]
    exact .of_bound 0 eventually_bot
  -- Otherwise `1` lies in the closure of the domain, so that `φ < π` and `1 ≤ R`.
  have hcl := mem_closure_iff_nhdsWithin_neBot.2 hne
  have hφπ : φ < Real.pi := by
    by_contra! h
    simp [deltaDomain_eq_empty h] at hcl
  have hR : 1 ≤ R := by
    have hsub : deltaDomain φ R ⊆ closedBall (0 : ℂ) R := fun z hz ↦
      mem_closedBall_zero_iff.2 (mem_deltaDomain.1 hz).1.le
    simpa only [mem_closedBall_zero_iff, norm_one] using
      closure_minimal hsub isClosed_closedBall hcl
  have hrem := hf.sub (differentiableOn_sum_add_inv hφ s a c b)
  -- The constant is `∫₀¹` of the remainder plus the integrals `cᵢ / (aᵢ + 1)` of all terms.
  have hL : ∑ i ∈ s with (a i).re ≤ -1, (a i + 1)⁻¹ • c i + ∫ t in (0 : ℝ)..1, (f t -
        (∑ i ∈ s with (a i).re ≤ -1, (1 - (t : ℂ)) ^ a i • c i + (1 - (t : ℂ))⁻¹ • b)) =
      (∫ t in (0 : ℝ)..1, (f t - (∑ i ∈ s, (1 - (t : ℂ)) ^ a i • c i + (1 - (t : ℂ))⁻¹ • b))) +
        ∑ i ∈ s, (a i + 1)⁻¹ • c i := by
    simp only [sub_sum_filter_eq (s := s)]
    rw [intervalIntegral.integral_add
      (by simpa using intervalIntegrable_of_isBigO_deltaDomain hφπ hR hrem.continuousOn hO hA)
      (intervalIntegrable_sum_filter s a c), integral_sum_filter,
      ← Finset.sum_filter_add_sum_filter_not s (fun i ↦ (a i).re ≤ -1)
        (fun i ↦ (a i + 1)⁻¹ • c i)]
    abel
  refine (integral_sub_integral_isBigO_of_isBigO hφ hrem hO hA).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [integral_smul_eq_add hφ hf ha hz, hL]
  simp only [Pi.sub_apply]
  abel

end TauCeti
