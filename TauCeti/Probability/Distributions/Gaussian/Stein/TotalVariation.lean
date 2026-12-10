/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Continuous
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Stein.Bounds

/-!
# Stein bounds for the total variation and Kolmogorov distances to a centred Gaussian law

For a variance `v > 0`, Stein's method bounds the distance from a probability measure `μ` on `ℝ`
to the centred Gaussian law `N(0, v) = gaussianReal 0 v` by the size of the Stein operator
`f ↦ v f′(x) - x f(x)` of `N(0, v)` integrated against `μ`, uniformly over a class of test
functions `f`. This file treats the total variation distance and, pointwise in the distribution
function, the Kolmogorov distance. The classes consist of continuously differentiable functions
with explicit bounds on `f` and `f′`:

* `TauCeti.Probability.tvSteinClass v`: `|f| ≤ √(π/2)/√v` and `|f′| ≤ 2/v`;
* `TauCeti.Probability.kolSteinClass v`: `|f| ≤ √(2π)/(4√v)` and `|f′| ≤ 1/v`.

Since the classes consist of `C¹` functions, `∫ f′ dμ` makes sense for every law `μ`, and the
bounds need no density for `μ`: they apply to laws with atoms. This is the form needed for
functionals of a Gaussian process, whose laws are not known to have densities.

For a continuous test function `h` with values in `[0, 1]`, rescaling the Stein solution of the
standard normal law gives `f` in the Kolmogorov class with `v f′(x) - x f(x) = h(x) - ∫ h dN(0, v)`
at every `x`; its bounds are those of
`TauCeti.Probability.abs_steinSolution_le_mul_sqrt_two_mul_pi_div_four` and
`TauCeti.Probability.abs_mul_steinSolution_add_sub_integral_le`. Continuous test functions with
values in `[0, 1]` determine the total variation distance
(`MeasureTheory.etvDist_le_two_mul_of_forall_continuous`), and half the total variation distance
bounds the difference of the masses of every set, in particular of the distribution functions.
The Kolmogorov class is contained in the total-variation class, so the bounds through it are the
sharper ones.

Mathlib's `tvDist` is the total variation norm of the difference, twice the distance `d_TV` of
Nourdin–Peccati, so the total-variation bound carries a factor `2`.

## Main definitions

* `TauCeti.Probability.tvSteinClass`, `TauCeti.Probability.kolSteinClass`: the two classes.

## Main statements

* `TauCeti.Probability.exists_mem_kolSteinClass_forall_eq`: for continuous `h` with values in
  `[0, 1]`, some `f` in the Kolmogorov class solves `v f′(x) - x f(x) = h(x) - ∫ h dN(0, v)`.
* `TauCeti.Probability.etvDist_le_two_mul_iSup_kolSteinClass`,
  `TauCeti.Probability.etvDist_le_two_mul_iSup_tvSteinClass`: for every probability measure `μ`,
  `etvDist μ N(0, v)` is at most twice the supremum over the class of
  `|∫ (v f′(x) - x f(x)) dμ(x)|`.
* `TauCeti.Probability.enorm_measureReal_sub_le_iSup_kolSteinClass`: the masses of every set under
  `μ` and `N(0, v)` differ by at most the supremum over the Kolmogorov class.
* `TauCeti.Probability.enorm_cdf_sub_le_iSup_kolSteinClass`: the same at every point for the
  distribution functions.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge
  University Press, 2012, Theorem 3.3.1, (3.3.2), p. 63, Remark 3.3.2, p. 64, Theorem 3.4.2, p. 65,
  and (3.4.3), p. 66.
* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, Cambridge University Press,
  2018, (8.12) and (8.13), pp. 135–136, and the remark on p. 136.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace TauCeti.Probability

/-- The **total-variation Stein class** of `N(0, v)`: the `C¹` functions `f : ℝ → ℝ` with
`|f| ≤ √(π/2)/√v` and `|f′| ≤ 2/v`. -/
def tvSteinClass (v : ℝ≥0) : Set (ℝ → ℝ) :=
  {f | ContDiff ℝ 1 f ∧ (∀ x, |f x| ≤ √(π / 2) / √(v : ℝ)) ∧ ∀ x, |deriv f x| ≤ 2 / (v : ℝ)}

@[simp]
theorem mem_tvSteinClass {v : ℝ≥0} {f : ℝ → ℝ} :
    f ∈ tvSteinClass v ↔ ContDiff ℝ 1 f ∧ (∀ x, |f x| ≤ √(π / 2) / √(v : ℝ)) ∧
      ∀ x, |deriv f x| ≤ 2 / (v : ℝ) :=
  Iff.rfl

/-- The **Kolmogorov Stein class** of `N(0, v)`: the `C¹` functions `f : ℝ → ℝ` with
`|f| ≤ √(2π)/(4√v)` and `|f′| ≤ 1/v`. -/
def kolSteinClass (v : ℝ≥0) : Set (ℝ → ℝ) :=
  {f | ContDiff ℝ 1 f ∧ (∀ x, |f x| ≤ √(2 * π) / (4 * √(v : ℝ))) ∧ ∀ x, |deriv f x| ≤ 1 / (v : ℝ)}

@[simp]
theorem mem_kolSteinClass {v : ℝ≥0} {f : ℝ → ℝ} :
    f ∈ kolSteinClass v ↔ ContDiff ℝ 1 f ∧ (∀ x, |f x| ≤ √(2 * π) / (4 * √(v : ℝ))) ∧
      ∀ x, |deriv f x| ≤ 1 / (v : ℝ) :=
  Iff.rfl

/-- The Kolmogorov Stein class is contained in the total-variation Stein class: its bounds
`√(2π)/4 = √(π/8)` and `1` are below `√(π/2)` and `2`. -/
theorem kolSteinClass_subset_tvSteinClass (v : ℝ≥0) : kolSteinClass v ⊆ tvSteinClass v := by
  intro f ⟨hf, hb, hd⟩
  have hs : 0 ≤ √(v : ℝ) := sqrt_nonneg _
  have hπ : √(2 * π) / 4 ≤ √(π / 2) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), ← sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
      ← sqrt_mul (by positivity)]
    exact sqrt_le_sqrt (by nlinarith [pi_pos])
  refine ⟨hf, fun x ↦ (hb x).trans ?_, fun x ↦ (hd x).trans ?_⟩
  · rw [← div_div]
    exact div_le_div_of_nonneg_right hπ hs
  · exact div_le_div_of_nonneg_right (by norm_num) v.coe_nonneg

/-- **Stein solutions in the Kolmogorov class.** For `v ≠ 0` and a continuous `h` with values in
`[0, 1]`, some `f` in the Kolmogorov Stein class of `N(0, v)` solves the Stein equation
`v f′(x) - x f(x) = h(x) - ∫ h dN(0, v)` at every `x`. It is the rescaled Stein solution
`f(x) = f_k(x/√v)/√v` of the standard normal law, with `k(y) = h(√v y)`. -/
theorem exists_mem_kolSteinClass_forall_eq {v : ℝ≥0} (hv : v ≠ 0) {h : ℝ → ℝ}
    (hc : Continuous h) (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    ∃ f ∈ kolSteinClass v, ∀ x, (v : ℝ) * deriv f x - x * f x =
      h x - ∫ y, h y ∂gaussianReal 0 v := by
  obtain ⟨s, hs, hss⟩ : ∃ s : ℝ, 0 < s ∧ s * s = v :=
    ⟨√(v : ℝ), sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)), mul_self_sqrt v.coe_nonneg⟩
  have hsv : √(v : ℝ) = s := by rw [← hss, sqrt_mul_self hs.le]
  -- the test function rescaled to the standard normal law, and its Stein solution `g`
  set h' : ℝ → ℝ := fun y ↦ h (s * y) with hh'_def
  have hc' : Continuous h' := hc.comp (continuous_const.mul continuous_id)
  have hh' (y : ℝ) : h' y ∈ Icc (0 : ℝ) 1 := hh _
  have hint : Integrable h' (gaussianReal 0 1) :=
    .of_mem_Icc 0 1 hc'.aemeasurable (ae_of_all _ hh')
  have hmean : ∫ y, h' y ∂gaussianReal 0 1 = ∫ y, h y ∂gaussianReal 0 v := by
    rw [← gaussianReal_zero_one_map_const_mul (v := v) s (by rw [sq, hss]),
      integral_map (by fun_prop) hc.aestronglyMeasurable]
  set g := steinSolution h'
  have hg (y : ℝ) := hasDerivAt_steinSolution hint (hc'.continuousAt (x := y))
  -- the rescaled solution and its derivative
  set f : ℝ → ℝ := fun x ↦ g (x / s) / s with hf_def
  have hf (x : ℝ) : HasDerivAt f ((x / s * g (x / s) + h' (x / s) -
      ∫ y, h' y ∂gaussianReal 0 1) / s / s) x :=
    (((hg (x / s)).comp x ((hasDerivAt_id x).div_const s)).div_const s).congr_deriv (by ring)
  have hfd (x : ℝ) := (hf x).deriv
  refine ⟨f, ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · exact ((contDiff_steinSolution hint hc').comp (contDiff_id.div_const s)).div_const s
  · have hb := abs_steinSolution_le_mul_sqrt_two_mul_pi_div_four hc'.aestronglyMeasurable hh'
      (x / s)
    rw [sub_zero, one_mul] at hb
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, hsv]
    exact hb.trans_eq (by field_simp)
  · have hb := abs_mul_steinSolution_add_sub_integral_le hc'.aestronglyMeasurable hh' (x / s)
    rw [sub_zero] at hb
    rw [hfd, abs_div, abs_div, abs_of_pos hs, ← hss, div_div, div_le_div_iff_of_pos_right
      (mul_pos hs hs)]
    exact hb
  · rw [hfd, hf_def, ← hss, ← hmean]
    have hx : h' (x / s) = h x := by
      simp only [hh'_def]
      rw [mul_div_cancel₀ x hs.ne']
    rw [← hx]
    field_simp
    ring

/-- The Stein operator of `N(0, v)`, integrated against a probability measure `μ` and bounded
uniformly over the Kolmogorov class, bounds `|∫ h dμ - ∫ h dN(0, v)|` for every continuous `h`
with values in `[0, 1]`. -/
private theorem enorm_integral_sub_le_iSup_kolSteinClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) {h : ℝ → ℝ} (hc : Continuous h) (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    ‖∫ x, h x ∂μ - ∫ x, h x ∂gaussianReal 0 v‖ₑ ≤
      ⨆ f ∈ kolSteinClass v, ‖∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ‖ₑ := by
  obtain ⟨f, hf, hstein⟩ := exists_mem_kolSteinClass_forall_eq hv hc hh
  have hint : Integrable h μ := .of_mem_Icc 0 1 hc.aemeasurable (ae_of_all _ hh)
  refine le_iSup₂_of_le (f := fun f _ ↦ ‖∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ‖ₑ) f hf
    (le_of_eq ?_)
  simp only [hstein, integral_sub hint (integrable_const _), integral_const, probReal_univ,
    one_smul]

/-- **Stein's bound for the total variation distance, Kolmogorov class.** For every probability
measure `μ` on `ℝ` and every variance `v ≠ 0`, `etvDist μ N(0, v)` is at most twice the supremum
over the Kolmogorov Stein class of `|∫ (v f′(x) - x f(x)) dμ(x)|`. No density or moment of `μ` is
needed. -/
theorem etvDist_le_two_mul_iSup_kolSteinClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    etvDist μ (gaussianReal 0 v) ≤
      2 * ⨆ f ∈ kolSteinClass v, ‖∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ‖ₑ :=
  etvDist_le_two_mul_of_forall_continuous fun _ hc hh ↦
    enorm_integral_sub_le_iSup_kolSteinClass μ hv hc hh

/-- **Stein's bound for the total variation distance.** For every probability measure `μ` on `ℝ`
and every variance `v ≠ 0`, `etvDist μ N(0, v)` is at most twice the supremum over the
total-variation Stein class of `|∫ (v f′(x) - x f(x)) dμ(x)|`. No density or moment of `μ` is
needed. See Nourdin–Peccati, Theorem 3.3.1, (3.3.2), and Nualart–Nualart, (8.12), with `tvDist`
twice their `d_TV`. -/
theorem etvDist_le_two_mul_iSup_tvSteinClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    etvDist μ (gaussianReal 0 v) ≤
      2 * ⨆ f ∈ tvSteinClass v, ‖∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ‖ₑ :=
  (etvDist_le_two_mul_iSup_kolSteinClass μ hv).trans <| mul_le_mul_of_nonneg_left
    (biSup_mono fun _ hf ↦ kolSteinClass_subset_tvSteinClass v hf) zero_le

/-- **Stein's bound for the masses of sets.** For every probability measure `μ` on `ℝ`, every
variance `v ≠ 0` and every set `A`, the masses of `A` under `μ` and `N(0, v)` differ by at most
the supremum over the Kolmogorov Stein class of `|∫ (v f′(x) - x f(x)) dμ(x)|`. -/
theorem enorm_measureReal_sub_le_iSup_kolSteinClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) (A : Set ℝ) :
    ‖μ.real A - (gaussianReal 0 v).real A‖ₑ ≤
      ⨆ f ∈ kolSteinClass v, ‖∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ‖ₑ := by
  set S := ⨆ f ∈ kolSteinClass v, ‖∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ‖ₑ
  rcases eq_or_ne S ∞ with hS | hS
  · rw [hS]
    exact le_top
  -- half the total variation distance bounds the difference of the masses
  have htv : tvDist μ (gaussianReal 0 v) ≤ 2 * S.toReal := by
    rw [tvDist, ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hS)
      (etvDist_le_two_mul_iSup_kolSteinClass μ hv)
  have hA := abs_measureReal_sub_le_tvDist_div_two (μ := μ) (ν := gaussianReal 0 v) (by simp) A
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hS]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Stein's bound for the Kolmogorov distance.** For every probability measure `μ` on `ℝ`, every
variance `v ≠ 0` and every `z`, the distribution functions of `μ` and `N(0, v)` at `z` differ by at
most the supremum over the Kolmogorov Stein class of `|∫ (v f′(x) - x f(x)) dμ(x)|`. No density or
moment of `μ` is needed. See Nourdin–Peccati, Theorem 3.4.2 with (3.4.3), and Nualart–Nualart,
(8.13). -/
theorem enorm_cdf_sub_le_iSup_kolSteinClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    ‖cdf μ z - cdf (gaussianReal 0 v) z‖ₑ ≤
      ⨆ f ∈ kolSteinClass v, ‖∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ‖ₑ := by
  rw [cdf_eq_real, cdf_eq_real]
  exact enorm_measureReal_sub_le_iSup_kolSteinClass μ hv (Iic z)

end TauCeti.Probability
