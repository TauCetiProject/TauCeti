/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Gaussian major arc

The *saddle cone* `TauCeti.saddleCone = {z : ℂ | 0 < Re z, |Im z| ≤ Re z}` is the cone of
the right half-plane along which the major arcs `z = t + iθ`, `|θ| ≤ t`, of the circle method
approach `0`. For a generating function `F(z) = ∑ aₙ e^{-nz}` of modular type,
suppose `F(z) ∼ C z^β e^{A/z}` as `z → 0` in the cone, with `C ≠ 0`. Set
`h(z) = F(z)/(C z^β e^{A/z})`, so `h(z) → 1`. On the circle `|q| = e^{-tₙ}` with
`tₙ = √(A/n)`, the major-arc contribution to `aₙ` is `C/(2π)` times the unnormalized
integral `∫_{-tₙ}^{tₙ} z^β e^{A/z + nz} h(z) dθ`.

Let `A > 0`, `β` real, and `h` continuous on the cone with `h(z) → c` as `z → 0` in the cone.
With `tₙ = √(A/n)` and `z = tₙ + iθ`, the normalized integral

`n^{β/2+3/4} / (A^{β/2+1/4} e^{2√(An)}) · ∫_{-tₙ}^{tₙ} z^β e^{A/z + nz} h(z) dθ`

tends to `√π c` (`TauCeti.tendsto_integral_majorArc`). For `c = 1` this is the asymptotic
equivalence `∫_{-tₙ}^{tₙ} z^β e^{A/z + nz} h(z) dθ ∼ √π A^{β/2+1/4} e^{2√(An)} n^{-β/2-3/4}`
(`TauCeti.isEquivalent_integral_majorArc`).

The proof substitutes `θ = tₙ u / sₙ` with `sₙ = √(n tₙ)`, so that `z = tₙ w`, `w = 1 + iu/sₙ`.
Since `n tₙ² = A` and `n tₙ = √(An)`, the exponent is `A/z + nz = 2√(An) - u²/w`, and the
integral becomes `tₙ^{β+1} sₙ⁻¹ e^{2√(An)} ∫_{-sₙ}^{sₙ} w^β e^{-u²/w} h(tₙ w) du`. For
`|u| ≤ sₙ`, `Re(1/w) ≥ 1/2` and `‖w^β‖ ≤ 2^|β|`, and `h` is bounded near `0` in the cone, so the
integrand is dominated by a multiple of `e^{-u²/2}`; it tends to `e^{-u²} c`, and dominated
convergence with `∫ e^{-u²} du = √π` gives the claim.

## Main definitions

* `TauCeti.saddleCone`: the cone `{z | 0 < Re z, |Im z| ≤ Re z}`.

## Main results

* `TauCeti.mem_saddleCone`, `TauCeti.zero_notMem_saddleCone`, `TauCeti.add_mul_I_mem_saddleCone`:
  membership in the cone; the points `t + iθ` with `t > 0` and `|θ| ≤ t` of the major arc lie in
  it, and its apex `0` does not.
* `TauCeti.zero_mem_closure_saddleCone`: the apex `0` lies in the closure of the cone, so limits
  at `0` within the cone are taken along a nontrivial filter.
* `TauCeti.tendsto_re_inv_saddleCone`: `Re (1 / z) → ∞` as `z → 0` in the cone.
* `TauCeti.tendsto_integral_majorArc`: the normalized major-arc integral tends to `√π c`.
* `TauCeti.isEquivalent_integral_majorArc`: the Gaussian major arc for `c = 1`.

The argument generalizes the major-arc step for the partition function in B. Braams, `lean-COMB`,
file `COMB/Asymptotics/HardyRamanujan/MajorArc.lean` (<https://github.com/bjbraams/lean-COMB>).

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Example VIII.8, part (i), pp. 575–576 (the central approximation for the partition integral).
-/

public section

open Complex Filter Topology MeasureTheory Asymptotics
open scoped Real

namespace TauCeti

/-- The cone `{z | 0 < Re z, |Im z| ≤ Re z}` of the right half-plane, along which the
major arcs of the circle method approach `0`. Its apex `0` is not in the cone. -/
def saddleCone : Set ℂ :=
  {z | 0 < z.re ∧ |z.im| ≤ z.re}

@[simp]
theorem mem_saddleCone {z : ℂ} : z ∈ saddleCone ↔ 0 < z.re ∧ |z.im| ≤ z.re :=
  Iff.rfl

/-- The apex `0` does not belong to the saddle cone. -/
theorem zero_notMem_saddleCone : (0 : ℂ) ∉ saddleCone := by
  simp

/-- The points `t + iθ` with `t > 0` and `|θ| ≤ t` of a major arc lie in the saddle cone. -/
theorem add_mul_I_mem_saddleCone {t θ : ℝ} (ht : 0 < t) (hθ : |θ| ≤ t) :
    (t + θ * I : ℂ) ∈ saddleCone := by
  simpa using ⟨ht, hθ⟩

/-- The apex `0` lies in the closure of the saddle cone. -/
theorem zero_mem_closure_saddleCone : (0 : ℂ) ∈ closure saddleCone := by
  have ht : Tendsto ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa using add_mul_I_mem_saddleCone (θ := 0) ht (by simpa using le_of_lt ht)

/-- Limits at the apex within the saddle cone are taken along a nontrivial filter. -/
instance : (𝓝[saddleCone] (0 : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp zero_mem_closure_saddleCone

/-- As `z → 0` in the saddle cone, `Re (1 / z) → ∞`: there `Re (1 / z) ≥ 1 / (2 Re z)`. -/
theorem tendsto_re_inv_saddleCone : Tendsto (fun z : ℂ ↦ (z⁻¹).re) (𝓝[saddleCone] 0) atTop := by
  have h0 : Tendsto (fun z : ℂ ↦ 2 * z.re) (𝓝[saddleCone] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun z : ℂ ↦ 2 * z.re := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_pos two_pos (mem_saddleCone.1 hz).1
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp h0)
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨hre, him⟩ := mem_saddleCone.1 hz
  have hsq : z.im * z.im ≤ z.re * z.re := by nlinarith [abs_le.1 him]
  have hN : 0 < normSq z := normSq_pos.2 fun h ↦ by simp [h] at hre
  rw [Function.comp_apply, inv_re, inv_eq_one_div, div_le_div_iff₀ (by positivity) hN, normSq_apply]
  linarith

/-- The points `t (1 + iv)` with `t > 0` and `|v| ≤ 1` lie in the saddle cone. -/
theorem ofReal_mul_one_add_mul_I_mem_saddleCone {t v : ℝ} (ht : 0 < t) (hv : |v| ≤ 1) :
    (t * (1 + v * I) : ℂ) ∈ saddleCone := by
  have h : (t * (1 + v * I) : ℂ) = t + (t * v : ℝ) * I := by push_cast; ring
  rw [h]
  refine add_mul_I_mem_saddleCone ht ?_
  rw [abs_mul, abs_of_pos ht]
  exact mul_le_of_le_one_right ht.le hv

/-- The normalized major-arc integrand `w^β e^{-u²/w} h(t w)`, with `w = 1 + i u/s`. -/
private noncomputable def majorArcKernel (β : ℝ) (h : ℂ → ℂ) (t s u : ℝ) : ℂ :=
  (1 + (u / s : ℝ) * I) ^ (β : ℂ) * cexp (-(u : ℂ) ^ 2 / (1 + (u / s : ℝ) * I)) *
    h (t * (1 + (u / s : ℝ) * I))

/-- **Gaussian domination of the major-arc integrand**: for `|u| ≤ s` and `‖h(t w)‖ ≤ M`,
`‖w^β e^{-u²/w} h(t w)‖ ≤ 2^|β| M e^{-u²/2}`. -/
private theorem norm_majorArcKernel_le {β : ℝ} {h : ℂ → ℂ} {t s u M : ℝ} (hu : |u| ≤ s)
    (hM : ‖h (t * (1 + (u / s : ℝ) * I))‖ ≤ M) :
    ‖majorArcKernel β h t s u‖ ≤ 2 ^ |β| * M * Real.exp (-u ^ 2 / 2) := by
  set v := u / s
  have hv : |v| ≤ 1 := abs_div_le_one_of_abs_le hu
  set w : ℂ := 1 + v * I
  have hw1 : 1 ≤ ‖w‖ := by simpa [w] using Complex.re_le_norm w
  -- `‖w^β‖ = ‖w‖^β ≤ 2^|β|`.
  have h1 : ‖w ^ (β : ℂ)‖ ≤ 2 ^ |β| := by
    rw [Complex.norm_cpow_real]
    have hw : ‖w‖ ≤ 1 + |v| := by simpa [w] using Complex.norm_le_abs_re_add_abs_im w
    exact Real.rpow_le_rpow_abs (norm_nonneg w) (hw.trans (by linarith))
      ((inv_le_one_of_one_le₀ hw1).trans one_le_two) β
  -- `Re(-u²/w) = -u²/(1 + v²) ≤ -u²/2`.
  have h2 : ‖cexp (-(u : ℂ) ^ 2 / w)‖ ≤ Real.exp (-u ^ 2 / 2) := by
    have hu2 : -(u : ℂ) ^ 2 = ((-u ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_exp, Real.exp_le_exp, div_eq_mul_inv, hu2, re_ofReal_mul]
    have hre : (1 : ℝ) / 2 ≤ (w⁻¹).re := by
      have hz : -((v : ℂ) * I) ≠ 1 := fun h ↦ by simpa using congrArg Complex.re h
      simpa [w] using (one_half_le_re_inv_one_sub_iff hz).mpr (by simpa [norm_mul] using hv)
    nlinarith [sq_nonneg u]
  calc ‖majorArcKernel β h t s u‖ = ‖w ^ (β : ℂ)‖ * ‖cexp (-(u : ℂ) ^ 2 / w)‖ *
        ‖h (t * w)‖ := by simp only [majorArcKernel, norm_mul, w, v]
    _ ≤ 2 ^ |β| * Real.exp (-u ^ 2 / 2) * M := by gcongr
    _ = 2 ^ |β| * M * Real.exp (-u ^ 2 / 2) := by ring

/-- **Pointwise limit of the major-arc integrand**: if `t → 0⁺` and `s → ∞`, then
`w^β e^{-u²/w} h(t w) → e^{-u²} c` for every real `u`. -/
private theorem tendsto_majorArcKernel {β : ℝ} {h : ℂ → ℂ} {c : ℂ}
    (hlim : Tendsto h (𝓝[saddleCone] 0) (𝓝 c)) {t s : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    (hs : Tendsto s atTop atTop) (u : ℝ) :
    Tendsto (fun n ↦ majorArcKernel β h (t n) (s n) u) atTop (𝓝 (cexp (-(u : ℂ) ^ 2) * c)) := by
  have hv : Tendsto (fun n ↦ u / s n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have hw : Tendsto (fun n ↦ (1 + (u / s n : ℝ) * I : ℂ)) atTop (𝓝 1) := by
    simpa using (((continuous_ofReal.tendsto 0).comp hv).mul_const I).const_add 1
  have h1 : Tendsto (fun n ↦ (1 + (u / s n : ℝ) * I : ℂ) ^ (β : ℂ)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((continuousAt_cpow_const one_mem_slitPlane).tendsto).comp hw
  have h2 : Tendsto (fun n ↦ cexp (-(u : ℂ) ^ 2 / (1 + (u / s n : ℝ) * I))) atTop
      (𝓝 (cexp (-(u : ℂ) ^ 2))) := by
    simpa [Function.comp_def] using
      (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.div hw one_ne_zero)
  have h3 : Tendsto (fun n ↦ h (t n * (1 + (u / s n : ℝ) * I))) atTop (𝓝 c) := by
    refine hlim.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have ht0 : Tendsto (fun n ↦ (t n : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (continuous_ofReal.tendsto 0).comp (ht.mono_right nhdsWithin_le_nhds)
      simpa using ht0.mul hw
    · filter_upwards [ht self_mem_nhdsWithin, hs.eventually_ge_atTop |u|] with n htn hsn
      exact ofReal_mul_one_add_mul_I_mem_saddleCone htn (abs_div_le_one_of_abs_le hsn)
  simpa [majorArcKernel] using (h1.mul h2).mul h3

/-- The major-arc integrand is continuous on `[-s, s]` for `t > 0`. -/
private theorem continuousOn_majorArcKernel {β : ℝ} {h : ℂ → ℂ}
    (hcont : ContinuousOn h saddleCone) {t s : ℝ} (ht : 0 < t) :
    ContinuousOn (majorArcKernel β h t s) (Set.Icc (-s) s) := by
  have hwc : Continuous fun u : ℝ ↦ (1 + (u / s : ℝ) * I : ℂ) := by fun_prop
  have hw (v : ℝ) : (1 + v * I : ℂ) ∈ slitPlane :=
    one_add_ofReal_mul_mem_slitPlane (c := I) (by simp) v
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · exact fun u _ ↦ ((continuousAt_cpow_const (hw (u / s))).comp
      (f := fun x : ℝ ↦ (1 + (x / s : ℝ) * I : ℂ)) hwc.continuousAt).continuousWithinAt
  · exact (Complex.continuous_exp.comp ((by fun_prop : Continuous fun u : ℝ ↦ -(u : ℂ) ^ 2).div
      hwc (fun u ↦ slitPlane_ne_zero (hw (u / s))))).continuousOn
  · refine hcont.comp (by fun_prop : Continuous fun u : ℝ ↦
      (t : ℂ) * (1 + (u / s : ℝ) * I)).continuousOn fun u hu ↦ ?_
    exact ofReal_mul_one_add_mul_I_mem_saddleCone ht (abs_div_le_one_of_abs_le (abs_le.mpr hu))

/-- **The normalized major-arc integral**: if `t → 0⁺` and `s → ∞`, then
`∫_{-s}^{s} w^β e^{-u²/w} h(t w) du → √π c`. -/
private theorem tendsto_integral_majorArcKernel {β : ℝ} {h : ℂ → ℂ} {c : ℂ}
    (hcont : ContinuousOn h saddleCone) (hlim : Tendsto h (𝓝[saddleCone] 0) (𝓝 c))
    {t s : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0)) (hs : Tendsto s atTop atTop) :
    Tendsto (fun n ↦ ∫ u in -s n..s n, majorArcKernel β h (t n) (s n) u) atTop
      (𝓝 (√π * c)) := by
  -- `h` is bounded by `M` near `0` in the cone.
  obtain ⟨δ, hδ, hhδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim 1 one_pos
  set M := ‖c‖ + 1
  have hev : ∀ᶠ n in atTop, 0 < t n ∧ 2 * t n < δ ∧ 0 < s n := by
    filter_upwards [ht self_mem_nhdsWithin, (ht.mono_right nhdsWithin_le_nhds)
      (Iio_mem_nhds (half_pos hδ)), hs.eventually_gt_atTop 0] with n h1 h2 h3
    rw [Set.mem_preimage, Set.mem_Iio] at h2
    exact ⟨h1, by linarith, h3⟩
  have hS : ∀ᶠ n in atTop, ∫ u in -s n..s n, majorArcKernel β h (t n) (s n) u =
      ∫ u, (Set.Ioc (-s n) (s n)).indicator (majorArcKernel β h (t n) (s n)) u := by
    filter_upwards [hev] with n ⟨_, _, hsn⟩
    rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Ioc]
  -- `∫ e^{-u²} c du = √π c`, Mathlib's complex Gaussian integral at rate `1`.
  have hG : ∫ u : ℝ, cexp (-(u : ℂ) ^ 2) * c = √π * c := by
    rw [integral_mul_const]; congr 1
    simpa [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le] using
      integral_gaussian_complex (b := 1) (by simp)
  rw [← hG]
  refine Tendsto.congr' (EventuallyEq.symm hS) (tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ 2 ^ |β| * M * Real.exp (-u ^ 2 / 2)) ?_ ?_ ?_ ?_)
  · filter_upwards [hev] with n ⟨htn, _, _⟩
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      (((continuousOn_majorArcKernel hcont htn).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  · filter_upwards [hev] with n ⟨htn, htδ, _⟩
    refine Eventually.of_forall fun u ↦ ?_
    by_cases hu : u ∈ Set.Ioc (-s n) (s n)
    · rw [Set.indicator_of_mem hu]
      have hu' : |u| ≤ s n := abs_le.mpr ⟨hu.1.le, hu.2⟩
      have hv := abs_div_le_one_of_abs_le hu'
      refine norm_majorArcKernel_le hu' ?_
      have hz := hhδ (ofReal_mul_one_add_mul_I_mem_saddleCone htn hv) ?_
      · rw [dist_eq_norm] at hz
        linarith [norm_le_norm_add_norm_sub' (h (t n * (1 + (u / s n : ℝ) * I))) c]
      · rw [dist_zero_right, norm_mul, norm_real, Real.norm_of_nonneg htn.le]
        have hw := Complex.norm_le_abs_re_add_abs_im (1 + (u / s n : ℝ) * I)
        simp [-ofReal_div] at hw
        nlinarith
    · rw [Set.indicator_of_notMem hu, norm_zero]
      positivity
  · refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (2 ^ |β| * M)).congr (Eventually.of_forall fun u ↦ ?_)
    simp only; ring_nf
  · refine Eventually.of_forall fun u ↦ ?_
    have hmem : ∀ᶠ n in atTop, u ∈ Set.Ioc (-s n) (s n) := by
      filter_upwards [hs.eventually_gt_atTop |u|] with n hn
      exact ⟨by linarith [neg_abs_le u], (le_abs_self u).trans hn.le⟩
    refine Tendsto.congr' ?_ (tendsto_majorArcKernel (β := β) hlim ht hs u)
    filter_upwards [hmem] with n hn
    rw [Set.indicator_of_mem hn]

/-- On the major arc `θ = (t/s) u`, with `n t² = A` and `s² = n t`, the integrand
`z^β e^{A/z + nz} h(z)`, `z = t + iθ`, is `t^β e^{2nt}` times the normalized integrand. -/
private theorem integrand_majorArc_eq {A β : ℝ} (h : ℂ → ℂ) {n : ℕ} {t s : ℝ} (hs : 0 < s)
    (hnt : n * t ^ 2 = A) (hs2 : s ^ 2 = n * t) (u : ℝ) :
    ((t : ℂ) + ((t / s * u : ℝ) : ℂ) * I) ^ (β : ℂ) *
        cexp (A / ((t : ℂ) + ((t / s * u : ℝ) : ℂ) * I) +
          n * ((t : ℂ) + ((t / s * u : ℝ) : ℂ) * I)) *
        h ((t : ℂ) + ((t / s * u : ℝ) : ℂ) * I) =
      ((t ^ β : ℝ) : ℂ) * cexp (2 * n * t) * majorArcKernel β h t s u := by
  set w : ℂ := 1 + (u / s : ℝ) * I
  have ht : 0 < t := pos_of_mul_pos_right (hs2 ▸ pow_pos hs 2) n.cast_nonneg
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hz : (t : ℂ) + ((t / s * u : ℝ) : ℂ) * I = t * w := by
    simp only [w]
    push_cast
    field_simp
  have hexp : (A : ℂ) / (t * w) + n * (t * w) = 2 * n * t + -(u : ℂ) ^ 2 / w := by
    have hnt' : (n : ℂ) * t ^ 2 = A := by exact_mod_cast hnt
    have hs2' : (s : ℂ) ^ 2 = n * t := by exact_mod_cast hs2
    have hsu : (s : ℂ) + u * I ≠ 0 := fun h0 ↦ by
      simpa [hs.ne'] using congrArg Complex.re h0
    rw [← hnt']
    simp only [w]
    push_cast
    field_simp
    linear_combination (u : ℂ) ^ 2 * hs2' + (n * t * u ^ 2 : ℂ) * I_sq
  rw [hz, ofReal_mul_cpow ht.le, ← ofReal_cpow ht.le, hexp, Complex.exp_add, majorArcKernel]
  ring

/-- The normalizing constant of the major arc: with `t = √(A/n)` and `s = √(n t)`,
`n^{β/2+3/4} (t/s) t^β = A^{β/2+1/4}`. -/
private theorem rpow_mul_majorArc_eq {A β n : ℝ} (hA : 0 < A) (hn : 0 < n) :
    n ^ (β / 2 + 3 / 4) * (√(A / n) / √(n * √(A / n)) * √(A / n) ^ β) = A ^ (β / 2 + 1 / 4) := by
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_sqrt]
  ring

/-- **The normalized Gaussian major arc.** Let `A > 0`, `β` real and `h` continuous on the saddle
cone with `h(z) → c` as `z → 0` in the cone. With `tₙ = √(A/n)` and `z = tₙ + iθ`,
`n^{β/2+3/4} / (A^{β/2+1/4} e^{2√(An)}) · ∫_{-tₙ}^{tₙ} z^β e^{A/z + nz} h(z) dθ → √π c`. -/
theorem tendsto_integral_majorArc {A β : ℝ} (hA : 0 < A) {h : ℂ → ℂ} {c : ℂ}
    (hcont : ContinuousOn h saddleCone) (hlim : Tendsto h (𝓝[saddleCone] 0) (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ (β / 2 + 3 / 4) /
        (A ^ (β / 2 + 1 / 4) * Real.exp (2 * √(A * n))) : ℝ) : ℂ) *
      ∫ θ in -√(A / n)..√(A / n), ((√(A / n) : ℂ) + θ * I) ^ (β : ℂ) *
        cexp (A / ((√(A / n) : ℂ) + θ * I) + n * ((√(A / n) : ℂ) + θ * I)) *
        h ((√(A / n) : ℂ) + θ * I)) atTop (𝓝 (√π * c)) := by
  set t : ℕ → ℝ := fun n ↦ √(A / n) with ht_def
  set s : ℕ → ℝ := fun n ↦ √(n * t n) with hs_def
  have hnt (n : ℕ) : (n : ℝ) * t n = √(A * n) :=
    (Real.sqrt_mul_eq_mul_sqrt_div A (Nat.cast_nonneg n)).symm
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    Real.tendsto_sqrt_nhdsGT_zero.comp (tendsto_const_div_atTop_nhdsGT_zero_nat hA)
  have hs : Tendsto s atTop atTop := by
    simp only [hs_def, hnt]
    exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hA))
  refine (tendsto_integral_majorArcKernel (β := β) hcont hlim ht hs).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htn : 0 < t n := Real.sqrt_pos.mpr (div_pos hA hn')
  have hsn : 0 < s n := Real.sqrt_pos.mpr (mul_pos hn' htn)
  have hnt2 : (n : ℝ) * t n ^ 2 = A := by
    rw [ht_def, Real.sq_sqrt (div_pos hA hn').le]
    field_simp
  have hs2 : s n ^ 2 = n * t n := Real.sq_sqrt (mul_pos hn' htn).le
  -- Substitute `θ = (t/s) u`.
  have hsub := intervalIntegral.smul_integral_comp_mul_left (a := -s n) (b := s n)
    (fun θ : ℝ ↦ ((t n : ℂ) + θ * I) ^ (β : ℂ) * cexp (A / ((t n : ℂ) + θ * I) +
      n * ((t n : ℂ) + θ * I)) * h ((t n : ℂ) + θ * I)) (t n / s n)
  rw [mul_neg, div_mul_cancel₀ _ hsn.ne'] at hsub
  simp only [integrand_majorArc_eq h hsn hnt2 hs2, intervalIntegral.integral_const_mul] at hsub
  rw [← hsub, real_smul]
  -- The constant in front is `1`.
  have hc : (((n : ℝ) ^ (β / 2 + 3 / 4) / (A ^ (β / 2 + 1 / 4) *
      Real.exp (2 * √(A * n))) : ℝ) : ℂ) * ((t n / s n : ℝ) * ((t n ^ β : ℝ) : ℂ) *
      cexp (2 * n * t n)) = 1 := by
    have h2nt : 2 * (n : ℂ) * (t n : ℂ) = ((2 * √(A * n) : ℝ) : ℂ) := by
      rw [← hnt n]; push_cast; ring
    rw [h2nt, ← ofReal_exp]
    have key : (n : ℝ) ^ (β / 2 + 3 / 4) * (t n / s n * t n ^ β) = A ^ (β / 2 + 1 / 4) :=
      rpow_mul_majorArc_eq hA hn'
    have hexp := (Real.exp_pos (2 * √(A * n))).ne'
    have hsn' := hsn.ne'
    norm_cast
    rw [← key]
    field_simp
  linear_combination -(∫ u in -s n..s n, majorArcKernel β h (t n) (s n) u) * hc

/-- **The Gaussian major arc.** Let `A > 0`, `β` real and `h` continuous on the saddle cone with
`h(z) → 1` as `z → 0` in the cone. With `tₙ = √(A/n)` and `z = tₙ + iθ`,
`∫_{-tₙ}^{tₙ} z^β e^{A/z + nz} h(z) dθ ∼ √π A^{β/2+1/4} e^{2√(An)} n^{-β/2-3/4}`. -/
theorem isEquivalent_integral_majorArc {A β : ℝ} (hA : 0 < A) {h : ℂ → ℂ}
    (hcont : ContinuousOn h saddleCone) (hlim : Tendsto h (𝓝[saddleCone] 0) (𝓝 1)) :
    (fun n : ℕ => ∫ θ in -√(A / n)..√(A / n),
        ((√(A / n) : ℂ) + θ * I) ^ (β : ℂ) *
          cexp (A / ((√(A / n) : ℂ) + θ * I) + n * ((√(A / n) : ℂ) + θ * I)) *
          h ((√(A / n) : ℂ) + θ * I)) ~[atTop]
      fun n : ℕ => ((√π * A ^ (β / 2 + 1 / 4) * Real.exp (2 * √(A * n)) /
        (n : ℝ) ^ (β / 2 + 3 / 4) : ℝ) : ℂ) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine isEquivalent_of_tendsto_one ?_
  have h2 := (tendsto_integral_majorArc (β := β) hA hcont hlim).div_const (√π : ℂ)
  rw [mul_one, div_self hπ] at h2
  refine h2.congr' ?_
  refine Eventually.of_forall fun n ↦ ?_
  have key (J : ℂ) : ((((n : ℝ) ^ (β / 2 + 3 / 4) / (A ^ (β / 2 + 1 / 4) *
      Real.exp (2 * √(A * n))) : ℝ) : ℂ) * J) / √π = J / ((√π * A ^ (β / 2 + 1 / 4) *
      Real.exp (2 * √(A * n)) / (n : ℝ) ^ (β / 2 + 3 / 4) : ℝ) : ℂ) := by
    push_cast
    field_simp
  exact key _

end TauCeti
