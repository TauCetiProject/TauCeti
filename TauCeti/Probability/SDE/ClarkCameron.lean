/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.BrownianMotion.Vector.Basic
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.BrownianMotion.Basic
import TauCeti.Probability.BrownianMotion.Enlargement
import TauCeti.Probability.BrownianMotion.Integral.Ito.BrownianIntegrand
import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.Probability.Independence.Integration

/-!
# The Clark–Cameron example

Let `V` and `W` be independent pre-Brownian motions, and consider the system `dX¹ = dV`,
`dX² = X¹ dW` started at zero, so that `X²_t = ∫_(0, t] V dW`. Its exact simulation with step `h`
needs, on each step, the iterated integral of `dV` against `dW`. The schemes that use only the
increments of `V` and `W` replace it by `θ ΔV ΔW` for a constant `θ`, that is, they approximate `X²`
at time `N h` by

`∑ n < N, (V (n h) + θ (V ((n + 1) h) - V (n h))) (W ((n + 1) h) - W (n h))`.

The mean-square error of this approximation is exactly `N h² ((1 - θ)² + θ²) / 2`. It is
smallest for `θ = 1/2`, the Clark–Cameron scheme, where it equals `N h² / 4`. At a fixed time
`T = N h` the root-mean-square error is therefore `T^(1/2) h^(1/2) / 2` at best: the iterated
integral, equivalently the Lévy area, cannot be dropped without losing strong order one.

The proof computes the mean-square distance between the scheme and the left-point Riemann sums of
the Itô integral on a grid with step `h / M`, and lets `M` tend to infinity. For a fixed grid the
difference is a sum of increments of `W` with weights depending on the path of `V`. Only the laws
and the independence of the processes are used, not the continuity of their paths.

## Main results

* `TauCeti.Probability.integral_sq_itoIntegral_sub_sum_mul_sub_of_indepFun`: the mean-square error
  for every `θ`.
* `TauCeti.Probability.clarkCameron_meanSquareError`: the mean-square error `N h² / 4` of the
  Clark–Cameron scheme.

## References

* P. E. Kloeden, E. Platen, *Numerical Solution of Stochastic Differential Equations*, Springer,
  1992, Example 10.3.4, (3.17)–(3.18), pp. 349–350.
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- The Riemann sum of `x` over the `M * N` fine steps minus the sum over the `N` coarse steps with
weights `w`. -/
private theorem sum_sub_div_mul_sub {M : ℕ} (hM : 0 < M) (N : ℕ) (x w g : ℕ → ℝ) :
    ∑ i ∈ range (M * N), (x i - w (i / M)) * (g (i + 1) - g i) =
      ∑ i ∈ range (M * N), x i * (g (i + 1) - g i) -
        ∑ n ∈ range N, w n * (g (M * (n + 1)) - g (M * n)) := by
  simp_rw [sub_mul, sum_sub_distrib]
  congr 1
  rw [sum_range_mul_eq_sum_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have hdiv : ∀ k ∈ range M, w ((M * n + k) / M) * (g (M * n + k + 1) - g (M * n + k)) =
      w n * (g (M * n + (k + 1)) - g (M * n + k)) := fun k hk ↦ by
    rw [Nat.mul_add_div hM, Nat.div_eq_of_lt (mem_range.1 hk), add_zero, add_assoc]
  rw [sum_congr rfl hdiv, ← mul_sum, sum_range_sub fun k ↦ g (M * n + k), add_zero, mul_add_one]

private theorem sum_range_mul_mod_add (M N : ℕ) (a b : ℝ) :
    ∑ i ∈ range (M * N), (a * (i % M : ℕ) + b) = N * (a * (M * (M - 1) / 2) + M * b) := by
  rw [sum_range_mul_eq_sum_sum]
  have hmod : ∀ n ∈ range N, ∑ k ∈ range M, (a * ((M * n + k) % M : ℕ) + b) =
      a * (M * (M - 1) / 2) + M * b := fun n _ ↦ by
    rw [sum_congr rfl fun k hk ↦ by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hk)],
      sum_add_distrib, ← mul_sum, sum_range_natCast, sum_const, card_range, nsmul_eq_mul]
  rw [sum_congr rfl hmod, sum_const, card_range, nsmul_eq_mul]

private theorem natCast_mul_mul_div {M : ℕ} (hM : 0 < M) (n : ℕ) (h : ℝ≥0) :
    ((M * n : ℕ) : ℝ≥0) * (h / M) = n * h := by
  have hM' : (M : ℝ≥0) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast; field_simp

private theorem integral_sq_sub_sub_mul_sub {V : ℝ≥0 → Ω → ℝ} (hV : IsPreBrownianReal V P)
    {s u t : ℝ≥0} (hsu : s ≤ u) (hut : u ≤ t) (θ : ℝ) :
    ∫ ω, (V u ω - (V s ω + θ * (V t ω - V s ω))) ^ 2 ∂P =
      (1 - 2 * θ) * ((u : ℝ) - s) + θ ^ 2 * ((t : ℝ) - s) := by
  have hint (a b : ℝ≥0) := hV.integrable_pow_sub b a 2
  -- The mixed product of two increments is a combination of squares of increments.
  have hsq (ω : Ω) : (V u ω - (V s ω + θ * (V t ω - V s ω))) ^ 2 =
      (1 - θ) * (V u ω - V s ω) ^ 2 + (θ ^ 2 - θ) * (V t ω - V s ω) ^ 2 +
        θ * (V t ω - V u ω) ^ 2 := by ring
  simp_rw [hsq]
  have h₁ : Integrable
      (fun ω ↦ (1 - θ) * (V u ω - V s ω) ^ 2 + (θ ^ 2 - θ) * (V t ω - V s ω) ^ 2) P :=
    ((hint u s).const_mul _).add ((hint t s).const_mul _)
  rw [integral_add h₁ ((hint t u).const_mul _), integral_add ((hint u s).const_mul _)
    ((hint t s).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    hV.integral_sq_sub_of_le hsu, hV.integral_sq_sub_of_le hut,
    hV.integral_sq_sub_of_le (hsu.trans hut)]
  ring

/-- The weight on the `i`-th fine step, a combination of values of `V` in the surrounding coarse
step, has second moment linear in the position `i % M` of the fine step in the coarse one. -/
private theorem integral_sq_riemannWeight {V : ℝ≥0 → Ω → ℝ} (hV : IsPreBrownianReal V P)
    (h : ℝ≥0) {M : ℕ} (hM : 0 < M) (θ : ℝ) (i : ℕ) :
    ∫ ω, (V (i * (h / M)) ω - (V ((i / M : ℕ) * h) ω +
      θ * (V ((i / M + 1 : ℕ) * h) ω - V ((i / M : ℕ) * h) ω))) ^ 2 ∂P =
      (1 - 2 * θ) * (h / M) * (i % M : ℕ) + θ ^ 2 * h := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hi : (i : ℝ) = M * (i / M : ℕ) + (i % M : ℕ) := by
    exact_mod_cast (Nat.div_add_mod i M).symm
  have h₁ : ((i / M : ℕ) : ℝ≥0) * h ≤ i * (h / M) := by
    rw [← natCast_mul_mul_div hM]; gcongr; exact Nat.mul_div_le i M
  have h₂ : (i : ℝ≥0) * (h / M) ≤ (i / M + 1 : ℕ) * h := by
    refine le_trans ?_ (natCast_mul_mul_div hM (i / M + 1) h).le
    gcongr; exact (Nat.lt_mul_div_succ i hM).le
  rw [integral_sq_sub_sub_mul_sub hV h₁ h₂]
  push_cast [hi]
  field_simp
  ring

/-- The mean-square distance between the scheme with step `h` and the left-point Riemann sum with
step `h / M`. -/
private theorem integral_sq_riemannSum_sub {V W : ℝ≥0 → Ω → ℝ} (hV : IsPreBrownianReal V P)
    (hW : IsPreBrownianReal W P) (hVm : ∀ t, StronglyMeasurable (V t))
    (hWm : ∀ t, StronglyMeasurable (W t))
    (hind : IndepFun (fun ω t ↦ V t ω) (fun ω t ↦ W t ω) P) (θ : ℝ) (N : ℕ)
    (h : ℝ≥0) {M : ℕ} (hM : 0 < M) :
    ∫ ω, (∑ i ∈ range (M * N), V (i * (h / M)) ω *
          (W ((i + 1 : ℕ) * (h / M)) ω - W (i * (h / M)) ω) -
        ∑ n ∈ range N, (V (n * h) ω + θ * (V ((n + 1 : ℕ) * h) ω - V (n * h) ω)) *
          (W ((n + 1 : ℕ) * h) ω - W (n * h) ω)) ^ 2 ∂P =
      N * (h : ℝ) ^ 2 * ((1 - 2 * θ) * (1 - 1 / M) / 2 + θ ^ 2) := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  let w (n : ℕ) (ω : Ω) : ℝ := V (n * h) ω + θ * (V ((n + 1 : ℕ) * h) ω - V (n * h) ω)
  have hsum (ω : Ω) : ∑ i ∈ range (M * N), V (i * (h / M)) ω *
          (W ((i + 1 : ℕ) * (h / M)) ω - W (i * (h / M)) ω) -
        ∑ n ∈ range N, w n ω * (W ((n + 1 : ℕ) * h) ω - W (n * h) ω) =
      ∑ i ∈ range (M * N), (V (i * (h / M)) ω - w (i / M) ω) *
        (W ((i + 1 : ℕ) * (h / M)) ω - W (i * (h / M)) ω) := by
    rw [sum_sub_div_mul_sub hM N (fun i ↦ V (i * (h / M)) ω) (w · ω)
      (fun i ↦ W (i * (h / M)) ω)]
    simp only [natCast_mul_mul_div hM]
  have hV₂ (t : ℝ≥0) : MemLp (V t) 2 P := hV.memLp_eval t (by simp)
  have hVc (t : ℝ≥0) :
      StronglyMeasurable[.comap (fun ω t ↦ V t ω) inferInstance] (V t) :=
    ((measurable_pi_apply t).comp (comap_measurable fun ω t ↦ V t ω)).stronglyMeasurable
  change ∫ ω, (_ - ∑ n ∈ range N, w n ω * _) ^ 2 ∂P = _
  simp_rw [hsum]
  rw [hW.integral_sq_sum_mul_sub_of_indepFun (τ := fun i ↦ i * (h / M))
    (a := fun i ω ↦ V (i * (h / M)) ω - w (i / M) ω) hWm
    (Measurable.of_eval fun t ↦ (hVm t).measurable) hind.symm
    (Monotone.monotoneOn (fun i j hij ↦ by gcongr) _)
    (fun i _ ↦ (hVc _).sub ((hVc _).add (((hVc _).sub (hVc _)).const_mul θ)))
    (fun i _ ↦ (hV₂ _).sub ((hV₂ _).add (((hV₂ _).sub (hV₂ _)).const_mul θ)))]
  simp_rw [w, integral_sq_riemannWeight hV h hM]
  have hstep (i : ℕ) :
      (((i + 1 : ℕ) * (h / M) : ℝ≥0) : ℝ) - ((i * (h / M) : ℝ≥0) : ℝ) = h / M := by
    push_cast; ring
  simp_rw [hstep]
  rw [← sum_mul, sum_range_mul_mod_add]
  field_simp

private theorem memLp_add_mul_sub_mul_sub {V W : ℝ≥0 → Ω → ℝ} (hV : IsPreBrownianReal V P)
    (hW : IsPreBrownianReal W P) (hind : IndepFun (fun ω t ↦ V t ω) (fun ω t ↦ W t ω) P)
    (θ : ℝ) (a b c d : ℝ≥0) :
    MemLp (fun ω ↦ (V a ω + θ * (V b ω - V a ω)) * (W c ω - W d ω)) 2 P := by
  have hV₂ (t : ℝ≥0) : MemLp (V t) 2 P := hV.memLp_eval t (by simp)
  have hW₂ : MemLp (W c - W d) 2 P := hW.memLp_sub d c (by simp)
  have hVW : IndepFun (fun ω ↦ V a ω + θ * (V b ω - V a ω)) (W c - W d) P :=
    hind.comp (φ := fun v : ℝ≥0 → ℝ ↦ v a + θ * (v b - v a))
      (ψ := fun w : ℝ≥0 → ℝ ↦ w c - w d) (by fun_prop) (by fun_prop)
  exact hVW.memLp_two_mul ((hV₂ a).add (((hV₂ b).sub (hV₂ a)).const_mul θ)) hW₂

/-- The left-point Riemann sums with step `h / M` converge to the Itô integral in mean square. -/
private theorem tendsto_eLpNorm_riemannSum_sub {V W H I : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hV : IsPreBrownianReal V P)
    (hVs : StronglyAdapted ℱ V)
    (hH : ∀ T, Function.uncurry V =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    (hI : IsItoIntegral ℱ P W H I) (N : ℕ) (h : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ eLpNorm ((fun ω ↦ ∑ i ∈ range ((m + 1) * N),
      V (i * (h / (m + 1 : ℕ))) ω * (W ((i + 1 : ℕ) * (h / (m + 1 : ℕ))) ω -
        W (i * (h / (m + 1 : ℕ))) ω)) - I (N * h)) 2 P) atTop (𝓝 0) := by
  have hbound (m : ℕ) := hI.eLpNorm_sum_mul_sub_sub_sq_le hW hV hVs hH
    (T := N * h) (δ := h / (m + 1 : ℕ)) (n := (m + 1) * N) (τ := fun i ↦ i * (h / (m + 1 : ℕ)))
    (Monotone.monotoneOn (fun i j hij ↦ by gcongr) _) (by simp)
    (by push_cast; field_simp) (fun j _ ↦ by push_cast; rw [add_one_mul])
  have hzero : Tendsto (fun m : ℕ ↦ ((h / (m + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * (N * h : ℝ≥0)) atTop
      (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ h / ((m + 1 : ℕ) : ℝ≥0) * (N * h)) atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      simpa using ((tendsto_add_atTop_iff_nat 1).2
        (tendsto_const_div_atTop_nhds_zero_nat (h : ℝ))).mul_const (N * h : ℝ)
    simpa only [ENNReal.coe_mul, ENNReal.coe_zero] using ENNReal.tendsto_coe.2 h0
  have hsq := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ zero_le) hbound
  have hsqrt := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp hsq
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hsqrt
  refine hsqrt.congr fun m ↦ ?_
  simp only [Function.comp_apply]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_one_div_cancel two_ne_zero,
    ENNReal.rpow_one, Pi.sub_def]

/-- **The mean-square error without the iterated integral.** Let `V` and `W` be independent
pre-Brownian motions, `W` relative to a filtration to which `V` is adapted, and let `I` be the Itô
integral against `W` of a predictable version `H` of `V`. Approximate `I` at time `N h` by the sum
over the `N` steps of length `h` of the increment of `W` times the value of `V` at the left endpoint
plus `θ` times the increment of `V`. The mean-square error is `N h² ((1 - θ)² + θ²) / 2`. -/
theorem integral_sq_itoIntegral_sub_sum_mul_sub_of_indepFun {V W H I : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hV : IsPreBrownianReal V P) (hVa : Adapted ℱ V)
    (hind : IndepFun (fun ω t ↦ V t ω) (fun ω t ↦ W t ω) P)
    (hH : ∀ T, Function.uncurry V =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    (hI : IsItoIntegral ℱ P W H I) (θ : ℝ) (N : ℕ) (h : ℝ≥0) :
    ∫ ω, (I (N * h) ω - ∑ n ∈ range N,
        (V (n * h) ω + θ * (V ((n + 1 : ℕ) * h) ω - V (n * h) ω)) *
          (W ((n + 1 : ℕ) * h) ω - W (n * h) ω)) ^ 2 ∂P =
      N * (h : ℝ) ^ 2 * (((1 - θ) ^ 2 + θ ^ 2) / 2) := by
  have hVs : StronglyAdapted ℱ V := fun t ↦ (hVa t).stronglyMeasurable
  have hVm (t : ℝ≥0) : StronglyMeasurable (V t) := (hVs t).mono (ℱ.le t)
  have hWm (t : ℝ≥0) : StronglyMeasurable (W t) :=
    ((hW.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable
  have hint := brownianIntegrable_of_ae_eq_isPreBrownianReal hV hI.isStronglyPredictable hH
  let R (m : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range ((m + 1) * N), V (i * (h / (m + 1 : ℕ))) ω *
    (W ((i + 1 : ℕ) * (h / (m + 1 : ℕ))) ω - W (i * (h / (m + 1 : ℕ))) ω)
  let S (ω : Ω) : ℝ := ∑ n ∈ range N, (V (n * h) ω + θ * (V ((n + 1 : ℕ) * h) ω - V (n * h) ω)) *
    (W ((n + 1 : ℕ) * h) ω - W (n * h) ω)
  have hprod := memLp_add_mul_sub_mul_sub hV hW.toIsPreBrownianReal hind
  have hS : MemLp S 2 P := memLp_finsetSum _ fun n _ ↦ hprod θ _ _ _ _
  have hR (m : ℕ) : MemLp (R m) 2 P := memLp_finsetSum _ fun i _ ↦ by
    simpa using hprod 0 (i * (h / (m + 1 : ℕ))) 0 _ _
  have hIS : MemLp (I (N * h) - S) 2 P := (hI.memLp hW hint _).sub hS
  -- The Riemann sums converge to the Itô integral in mean square.
  have hconv : Tendsto (fun m ↦ eLpNorm (R m - S - (I (N * h) - S)) 2 P) atTop (𝓝 0) := by
    simp_rw [sub_sub_sub_cancel_right]
    exact tendsto_eLpNorm_riemannSum_sub hW hV hVs hH hI N h
  have hlim := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hIS (fun m ↦ (hR m).sub hS) hconv
  have hval (m : ℕ) : ∫ ω, ‖(R m - S) ω‖ ^ 2 ∂P =
      N * (h : ℝ) ^ 2 * ((1 - 2 * θ) * (1 - 1 / (m + 1 : ℕ)) / 2 + θ ^ 2) := by
    simp only [Real.norm_eq_abs, sq_abs]
    exact integral_sq_riemannSum_sub hV hW.toIsPreBrownianReal hVm hWm hind θ N h m.succ_pos
  simp_rw [hval] at hlim
  have hlim' : Tendsto (fun m : ℕ ↦
      N * (h : ℝ) ^ 2 * ((1 - 2 * θ) * (1 - 1 / (m + 1 : ℕ)) / 2 + θ ^ 2)) atTop
      (𝓝 (N * (h : ℝ) ^ 2 * ((1 - 2 * θ) * (1 - 0) / 2 + θ ^ 2))) := by
    have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact ((((h0.const_sub 1).const_mul _).div_const 2).add_const _).const_mul _
  have hfin := tendsto_nhds_unique hlim hlim'
  simp only [Real.norm_eq_abs, sq_abs] at hfin
  exact hfin.trans (by ring)

/-- **The Clark–Cameron example.** Let `W 0` and `W 1` be independent pre-Brownian motions, `W 1`
relative to a filtration to which `W 0` is adapted, and let `I` be the Itô integral against `W 1` of
a predictable version `H` of `W 0`. The scheme with step `h` that replaces the iterated integral on
each step by half the product of the two increments approximates `I` at time `N h` with mean-square
error exactly `N h² / 4`. -/
theorem clarkCameron_meanSquareError {W : Fin 2 → ℝ≥0 → Ω → ℝ} {H I : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ (W 1) P) (hWa : Adapted ℱ (W 0))
    (hWv : IsPreBrownianVector W P)
    (hH : ∀ T, Function.uncurry (W 0) =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    (hI : IsItoIntegral ℱ P (W 1) H I) (N : ℕ) (h : ℝ≥0) :
    ∫ ω, (I (N * h) ω - ∑ n ∈ range N,
        (W 0 (n * h) ω + (W 0 ((n + 1 : ℕ) * h) ω - W 0 (n * h) ω) / 2) *
          (W 1 ((n + 1 : ℕ) * h) ω - W 1 (n * h) ω)) ^ 2 ∂P = N * (h : ℝ) ^ 2 / 4 := by
  have hmain := integral_sq_itoIntegral_sub_sum_mul_sub_of_indepFun hW (hWv.isPreBrownianReal 0)
    hWa (hWv.iIndepFun.indepFun zero_ne_one) hH hI (1 / 2) N h
  simp only [one_div_mul_eq_div] at hmain
  rw [hmain]
  ring

end TauCeti.Probability
