/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Cdf.KolmogorovDist
public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Stein.Bounds

/-!
# The Stein classes for the total variation and Kolmogorov distances to a normal law

Let `γ_v = gaussianReal 0 v` be the centred normal law of variance `v > 0`. Its *Stein operator*
sends `f : ℝ → ℝ` to `x ↦ v f′(x) - x f(x)`, and a probability measure `μ` on `ℝ` is close to
`γ_v` when the integral of the Stein operator against `μ` is small, uniformly over a class of
functions `f` with explicit bounds. This file defines the two classes that control the total
variation and the Kolmogorov distance, and proves the two bounds

* `tvDist μ γ_v ≤ 2 sup |∫ (v f′(x) - x f(x)) dμ(x)|` over the *total variation Stein class*
  of continuously differentiable `f` with `|f| ≤ √(π/2) / √v` and `|f′| ≤ 2 / v`;
* `|cdf μ z - cdf γ_v z| ≤ sup |∫ (v f′(x) - x f(x)) dμ(x)|`, at every `z`, over the
  *Kolmogorov Stein class* of continuously differentiable `f` with `|f| ≤ √(2π) / (4 √v)` and
  `|f′| ≤ 1 / v`.

The classes consist of continuously differentiable functions, so `f′` is defined everywhere and
`μ` needs no density. Neither bound needs a moment of `μ`: the solutions `f` of the Stein
equation that are used are bounded, and the Stein operator applied to them is a bounded function.

For the total variation bound, the indicator of a Borel set `A` is approximated from inside and
outside: a closed `F ⊆ A` nearly exhausts `μ A`, an open `U ⊇ A` nearly has the mass `γ_v A`, and
a continuous `h` with values in `[0, 1]`, equal to `1` on `F` and to `0` off `U`, has
`μ F ≤ ∫ h dμ` and `∫ h dγ_v ≤ γ_v U`. The Stein solution of `y ↦ h(√v y)`, rescaled, lies in the
class. For the Kolmogorov bound the indicator of `(-∞, z]` is replaced by the upper tail
`t ↦ ν [t, ∞)` of the uniform law `ν` on a short interval `(a, a + ε]`: this is the `ν`-average
of the indicators of `(-∞, s]`, its Stein solution is the average of their Stein solutions, and
so it inherits their bounds; then `ε → 0`.

## Main definitions

* `TauCeti.Probability.tvSteinClass v`, `TauCeti.Probability.kolSteinClass v`: the two classes.

## Main results

* `TauCeti.Probability.exists_mem_tvSteinClass_stein`: for a continuous `h` with values in
  `[0, 1]`, the equation `v f′(x) - x f(x) = h(x) - ∫ h dγ_v` has a solution in the total variation
  class.
* `TauCeti.Probability.steinSolution_measureReal_Ici`: the Stein solution of the upper tail of a
  finite measure `ν` is the `ν`-integral of the Stein solutions of half-line indicators.
* `TauCeti.Probability.exists_mem_kolSteinClass_stein`: the Stein equation of the upper tail of
  an atomless probability measure has a solution in the Kolmogorov class.
* `TauCeti.Probability.tvDist_le_iSup_tvSteinClass`: the total variation bound.
* `TauCeti.Probability.abs_cdf_sub_le_iSup_kolSteinClass`,
  `TauCeti.Probability.kolmogorovDist_le_iSup_kolSteinClass`: the Kolmogorov bound, at a point and
  for the Kolmogorov distance `ProbabilityTheory.kolmogorovDist`.

## References

* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, Cambridge University Press,
  2018, (8.12)–(8.13), pp. 135–136.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge
  University Press, 2012, Theorem 3.3.1, p. 63, and Theorem 3.4.2, p. 65.
* L. H. Y. Chen, L. Goldstein and Q.-M. Shao, *Normal Approximation by Stein's Method*, Springer,
  2011, Lemma 2.5, p. 17.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace TauCeti.Probability

/-! ### The Stein classes -/

/-- The **total variation Stein class** of the centred normal law of variance `v`: the
continuously differentiable `f : ℝ → ℝ` with `|f| ≤ √(π/2) / √v` and `|f′| ≤ 2 / v`. -/
def tvSteinClass (v : ℝ≥0) : Set (ℝ → ℝ) :=
  {f | ContDiff ℝ 1 f ∧ (∀ x, |f x| ≤ √(π / 2) / √(v : ℝ)) ∧ ∀ x, |deriv f x| ≤ 2 / (v : ℝ)}

/-- Membership in the total variation Stein class, unfolded. -/
theorem mem_tvSteinClass {v : ℝ≥0} {f : ℝ → ℝ} :
    f ∈ tvSteinClass v ↔ ContDiff ℝ 1 f ∧ (∀ x, |f x| ≤ √(π / 2) / √(v : ℝ)) ∧
      ∀ x, |deriv f x| ≤ 2 / (v : ℝ) :=
  Iff.rfl

/-- The **Kolmogorov Stein class** of the centred normal law of variance `v`: the continuously
differentiable `f : ℝ → ℝ` with `|f| ≤ √(2π) / (4 √v)` and `|f′| ≤ 1 / v`. -/
def kolSteinClass (v : ℝ≥0) : Set (ℝ → ℝ) :=
  {f | ContDiff ℝ 1 f ∧ (∀ x, |f x| ≤ √(2 * π) / (4 * √(v : ℝ))) ∧
    ∀ x, |deriv f x| ≤ 1 / (v : ℝ)}

/-- Membership in the Kolmogorov Stein class, unfolded. -/
theorem mem_kolSteinClass {v : ℝ≥0} {f : ℝ → ℝ} :
    f ∈ kolSteinClass v ↔ ContDiff ℝ 1 f ∧ (∀ x, |f x| ≤ √(2 * π) / (4 * √(v : ℝ))) ∧
      ∀ x, |deriv f x| ≤ 1 / (v : ℝ) :=
  Iff.rfl

/-- The Kolmogorov Stein class is contained in the total variation Stein class. -/
theorem kolSteinClass_subset_tvSteinClass (v : ℝ≥0) : kolSteinClass v ⊆ tvSteinClass v := by
  refine fun f hf ↦ ⟨hf.1, fun x ↦ (hf.2.1 x).trans ?_, fun x ↦ (hf.2.2 x).trans ?_⟩
  · rw [← div_div, show (2 : ℝ) * π = 4 * (π / 2) by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    gcongr
    nlinarith [Real.sqrt_nonneg (π / 2)]
  · gcongr
    norm_num

/-! ### Rescaling a solution of the standard Stein equation -/

/-- If `g` solves the standard Stein equation `g′(y) - y g(y) = k(y) - c` for a continuous `k`,
with `|g| ≤ a` and `g` `b`-Lipschitz, then `f(x) = g(x / √v) / √v` is continuously differentiable
with `|f| ≤ a / √v` and `|f′| ≤ b / v`, and it solves the Stein equation of variance `v`,
`v f′(x) - x f(x) = k(x / √v) - c`. -/
private theorem scaled_stein {v : ℝ≥0} (hv : v ≠ 0) {g k : ℝ → ℝ} {c a : ℝ} {b : ℝ≥0}
    (hk : Continuous k) (hg : ∀ y, HasDerivAt g (y * g y + k y - c) y)
    (ha : ∀ y, |g y| ≤ a) (hb : LipschitzWith b g) :
    ContDiff ℝ 1 (fun x ↦ g (x / √(v : ℝ)) / √(v : ℝ)) ∧
      (∀ x, |g (x / √(v : ℝ)) / √(v : ℝ)| ≤ a / √(v : ℝ)) ∧
      (∀ x, |deriv (fun x ↦ g (x / √(v : ℝ)) / √(v : ℝ)) x| ≤ b / v) ∧
      ∀ x, v * deriv (fun x ↦ g (x / √(v : ℝ)) / √(v : ℝ)) x -
        x * (g (x / √(v : ℝ)) / √(v : ℝ)) = k (x / √(v : ℝ)) - c := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  set s := √(v : ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.2 hv0
  have hss : s * s = v := Real.mul_self_sqrt hv0.le
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y ↦ (hg y).continuousAt
  have hf (x : ℝ) : HasDerivAt (fun x ↦ g (x / s) / s)
      ((x / s * g (x / s) + k (x / s) - c) / v) x := by
    have h : HasDerivAt (fun x ↦ g (x / s) / s)
        ((x / s * g (x / s) + k (x / s) - c) * (1 / s) / s) x :=
      ((hg (x / s)).comp x ((hasDerivAt_id x).div_const s)).div_const s
    refine h.congr_deriv ?_
    rw [← hss]
    field_simp
  have hd : deriv (fun x ↦ g (x / s) / s) = fun x ↦ (x / s * g (x / s) + k (x / s) - c) / v :=
    funext fun x ↦ (hf x).deriv
  refine ⟨contDiff_one_iff_deriv.2 ⟨fun x ↦ (hf x).differentiableAt, by rw [hd]; fun_prop⟩,
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [abs_div, abs_of_pos hs0]
    exact div_le_div_of_nonneg_right (ha _) hs0.le
  · rw [congrFun hd x, ← (hg (x / s)).deriv, abs_div, abs_of_pos hv0]
    exact div_le_div_of_nonneg_right (by simpa using norm_deriv_le_of_lipschitz hb) hv0.le
  · rw [congrFun hd x]
    field_simp
    ring

/-- **A Stein solution in the total variation class.** For a continuous test function `h` with
values in `[0, 1]` and a variance `v > 0`, the Stein equation
`v f′(x) - x f(x) = h(x) - ∫ h dN(0, v)` has a solution in the total variation Stein class. -/
theorem exists_mem_tvSteinClass_stein {v : ℝ≥0} (hv : v ≠ 0) {h : ℝ → ℝ} (hc : Continuous h)
    (h01 : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    ∃ f ∈ tvSteinClass v,
      ∀ x, v * deriv f x - x * f x = h x - ∫ y, h y ∂gaussianReal 0 v := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hs0 : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv0
  have hkc : Continuous fun y ↦ h (√(v : ℝ) * y) := by fun_prop
  have hki : Integrable (fun y ↦ h (√(v : ℝ) * y)) (gaussianReal 0 1) :=
    Integrable.of_bound hkc.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 _).1]
      exact (h01 _).2)
  obtain ⟨ha, hb⟩ := abs_steinSolution_le_of_mem_Icc hkc.aestronglyMeasurable fun y ↦ h01 _
  obtain ⟨h1, h2, h3, h4⟩ := scaled_stein hv hkc
    (fun y ↦ hasDerivAt_steinSolution hki hkc.continuousAt) ha hb
  refine ⟨_, ⟨h1, h2, by simpa using h3⟩, fun x ↦ ?_⟩
  have hmap : (gaussianReal 0 1).map (√(v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hv0.le]
  rw [h4 x, ← hmap, integral_map (by fun_prop) hc.aestronglyMeasurable,
    mul_div_cancel₀ _ hs0.ne']

/-! ### Mixtures of half-line indicators -/

/-- Fubini for the upper tail of one finite measure integrated against another. -/
private theorem integral_measureReal_Ici (ν ρ : Measure ℝ) [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] : ∫ t, ν.real (Ici t) ∂ρ = ∫ s, ρ.real (Iic s) ∂ν := by
  have hT : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hF : Integrable (Function.uncurry fun t s : ℝ ↦
      {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (1 : ℝ × ℝ → ℝ) (t, s)) (ρ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hT
  calc ∫ t, ν.real (Ici t) ∂ρ
      = ∫ t, ∫ s, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (1 : ℝ × ℝ → ℝ) (t, s) ∂ν ∂ρ := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        exact (integral_indicator_one (μ := ν) measurableSet_Ici).symm.trans
          (integral_congr_ae (.of_forall fun s ↦ by simp [indicator]))
    _ = ∫ s, ∫ t, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (1 : ℝ × ℝ → ℝ) (t, s) ∂ρ ∂ν :=
        integral_integral_swap hF
    _ = ∫ s, ρ.real (Iic s) ∂ν := by
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        exact (integral_congr_ae (.of_forall fun t ↦ by simp [indicator])).trans
          (integral_indicator_one (μ := ρ) measurableSet_Iic)

/-- The mass of a lower half-line is integrable in its endpoint against a finite measure. -/
private theorem integrable_measureReal_Iic (ρ ν : Measure ℝ) [IsFiniteMeasure ρ]
    [IsFiniteMeasure ν] : Integrable (fun s ↦ ρ.real (Iic s)) ν := by
  have hm : Monotone fun s ↦ ρ.real (Iic s) := fun a b hab ↦
    measureReal_mono (Iic_subset_Iic.2 hab)
  exact Integrable.of_bound hm.measurable.aestronglyMeasurable (ρ.real univ)
    (ae_of_all _ fun s ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _))

/-- The Stein solution of an integrable test function, as a difference of Gaussian integrals
divided by the density. -/
private theorem steinSolution_eq_div {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    (w : ℝ) :
    steinSolution h w = (∫ t, h t ∂(gaussianReal 0 1).restrict (Iic w) -
      (gaussianReal 0 1).real (Iic w) * ∫ x, h x ∂gaussianReal 0 1) /
        gaussianPDFReal 0 1 w := by
  rw [steinSolution_eq_integral_gaussianReal, integral_sub hh.restrict (integrable_const _),
    setIntegral_const, smul_eq_mul]

/-- The Stein solution of the indicator of a half-line, as a function of the endpoint. -/
private theorem steinSolution_indicator_Iic_eq_div (s w : ℝ) :
    steinSolution ((Iic s).indicator 1) w =
      (((gaussianReal 0 1).restrict (Iic w)).real (Iic s) -
        (gaussianReal 0 1).real (Iic w) * (gaussianReal 0 1).real (Iic s)) /
          gaussianPDFReal 0 1 w := by
  have hi : Integrable ((Iic s).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  rw [steinSolution_eq_div hi, integral_indicator_one measurableSet_Iic,
    integral_indicator_one measurableSet_Iic]

/-- The Stein solution of the indicator of a half-line is integrable in the endpoint. -/
private theorem integrable_steinSolution_indicator_Iic (ν : Measure ℝ) [IsFiniteMeasure ν]
    (w : ℝ) : Integrable (fun s ↦ steinSolution ((Iic s).indicator 1) w) ν := by
  simp_rw [steinSolution_indicator_Iic_eq_div]
  exact ((integrable_measureReal_Iic _ ν).sub
    ((integrable_measureReal_Iic _ ν).const_mul _)).div_const _

/-- **The Stein solution of a mixture of half-line indicators.** For a finite measure `ν` on
`ℝ`, the upper tail `t ↦ ν [t, ∞)` is the `ν`-integral over `s` of the indicators of `(-∞, s]`,
and its Stein solution is the integral of their Stein solutions. -/
theorem steinSolution_measureReal_Ici (ν : Measure ℝ) [IsFiniteMeasure ν] (w : ℝ) :
    steinSolution (fun t ↦ ν.real (Ici t)) w =
      ∫ s, steinSolution ((Iic s).indicator 1) w ∂ν := by
  have hh : Integrable (fun t ↦ ν.real (Ici t)) (gaussianReal 0 1) := by
    have hm : Antitone fun t ↦ ν.real (Ici t) := fun a b hab ↦
      measureReal_mono (Ici_subset_Ici.2 hab)
    exact Integrable.of_bound hm.measurable.aestronglyMeasurable (ν.real univ)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _))
  simp_rw [steinSolution_indicator_Iic_eq_div]
  rw [steinSolution_eq_div hh, integral_measureReal_Ici, integral_measureReal_Ici, integral_div,
    integral_sub (integrable_measureReal_Iic _ ν) ((integrable_measureReal_Iic _ ν).const_mul _),
    integral_const_mul]

/-- **A Stein solution in the Kolmogorov class.** For an atomless probability measure `ν` on `ℝ`
and a variance `v > 0`, the Stein equation `v f′(x) - x f(x) = k(x / √v) - ∫ k dN(0, 1)` of the
continuous test function `k = 1 - cdf ν`, a mixture of half-line indicators, has a solution in
the Kolmogorov Stein class. -/
theorem exists_mem_kolSteinClass_stein {v : ℝ≥0} (hv : v ≠ 0) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∃ f ∈ kolSteinClass v, ∀ x, v * deriv f x - x * f x =
      (1 - cdf ν (x / √(v : ℝ))) - ∫ y, (1 - cdf ν y) ∂gaussianReal 0 1 := by
  have hk : (fun t ↦ ν.real (Ici t)) = fun t ↦ 1 - cdf ν t := funext fun t ↦ by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
    exact measureReal_congr Ioi_ae_eq_Ici.symm
  have hkc : Continuous fun t ↦ 1 - cdf ν t :=
    continuous_const.sub (Measure.continuous_cdf_of_noAtoms ν)
  have hki : Integrable (fun t ↦ 1 - cdf ν t) (gaussianReal 0 1) :=
    Integrable.of_bound hkc.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [cdf_nonneg ν t, cdf_le_one ν t])
  have ha (w : ℝ) : |steinSolution (fun t ↦ 1 - cdf ν t) w| ≤ √(2 * π) / 4 := by
    rw [← hk, steinSolution_measureReal_Ici, ← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := ν)
      (ae_of_all _ fun s ↦ (Real.norm_eq_abs _).trans_le ((steinSolution_indicator_Iic s).1 w))
  have hb : LipschitzWith 1 (steinSolution fun t ↦ 1 - cdf ν t) := by
    refine LipschitzWith.of_dist_le_mul fun w w' ↦ ?_
    have hL (s : ℝ) : ‖steinSolution ((Iic s).indicator 1) w -
        steinSolution ((Iic s).indicator 1) w'‖ ≤ dist w w' := by
      simpa [Real.dist_eq] using (steinSolution_indicator_Iic s).2.dist_le_mul w w'
    rw [← hk, Real.dist_eq, steinSolution_measureReal_Ici, steinSolution_measureReal_Ici,
      ← integral_sub (integrable_steinSolution_indicator_Iic ν w)
        (integrable_steinSolution_indicator_Iic ν w'), ← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hL)
  obtain ⟨h1, h2, h3, h4⟩ := scaled_stein hv hkc
    (fun y ↦ hasDerivAt_steinSolution hki hkc.continuousAt) ha hb
  exact ⟨_, ⟨h1, fun x ↦ (h2 x).trans_eq (div_div _ _ _), by simpa using h3⟩, h4⟩

/-! ### The total variation bound -/

/-- For a continuous test function `h` with values in `[0, 1]`, a bound `T` for the Stein operator
on the total variation class bounds `∫ h dμ - ∫ h dN(0, v)`. -/
private theorem integral_sub_integral_le_of_tvSteinClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) {T : ℝ}
    (hT : ∀ f ∈ tvSteinClass v, |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ| ≤ T) {h : ℝ → ℝ}
    (hc : Continuous h) (h01 : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    ∫ x, h x ∂μ - ∫ y, h y ∂gaussianReal 0 v ≤ T := by
  obtain ⟨f, hf, hfe⟩ := exists_mem_tvSteinClass_stein hv hc h01
  have hD := hT f hf
  have hi : Integrable h μ := Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 _).1]
    exact (h01 _).2)
  simp_rw [hfe] at hD
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at hD
  exact (le_abs_self _).trans hD

/-- A bound `T` for the Stein operator on the total variation class bounds the excess of the
mass `μ A` of a Borel set over its mass under `N(0, v)`, up to any `ε > 0`: approximate `A` by a
closed set from inside for `μ` and by an open set from outside for the normal law. -/
private theorem measureReal_le_add_of_tvSteinClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) {T : ℝ}
    (hT : ∀ f ∈ tvSteinClass v, |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ| ≤ T) {A : Set ℝ}
    (hA : MeasurableSet A) {ε : ℝ≥0} (hε : 0 < ε) :
    μ.real A ≤ (gaussianReal 0 v).real A + T + ε := by
  have hε2 : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  obtain ⟨F, hFA, hFc, hF⟩ := hA.exists_isClosed_lt_add (μ := μ) (measure_ne_top _ _) hε2
  obtain ⟨U, hAU, hUo, hU⟩ :=
    A.exists_isOpen_lt_add (μ := gaussianReal 0 v) (measure_ne_top _ _) hε2
  obtain ⟨h, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl hFc
    (disjoint_compl_left_iff_subset.2 (hFA.trans hAU))
  have key := integral_sub_integral_le_of_tvSteinClass μ hv hT h.continuous h01
  have hi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Integrable h ρ :=
    Integrable.of_bound h.continuous.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 _).1]
      exact (h01 _).2)
  have hμ : μ.real F ≤ ∫ x, h x ∂μ := by
    rw [← integral_indicator_one hFc.measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hFc.measurableSet) (hi μ)
      fun x ↦ ?_
    by_cases hx : x ∈ F
    · simp [hx, h1 hx]
    · simpa [hx] using (h01 x).1
  have hγ : ∫ y, h y ∂gaussianReal 0 v ≤ (gaussianReal 0 v).real U := by
    rw [← integral_indicator_one hUo.measurableSet]
    refine integral_mono (hi _) ((integrable_const (1 : ℝ)).indicator hUo.measurableSet)
      fun x ↦ ?_
    by_cases hx : x ∈ U
    · simpa [hx] using (h01 x).2
    · simp [hx, h0 hx]
  have a1 : μ.real A ≤ μ.real F + (ε / 2 : ℝ≥0) := by
    have h := ENNReal.toReal_mono (by finiteness) hF.le
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.coe_ne_top] at h
  have a2 : (gaussianReal 0 v).real U ≤ (gaussianReal 0 v).real A + (ε / 2 : ℝ≥0) := by
    have h := ENNReal.toReal_mono (by finiteness) hU.le
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.coe_ne_top] at h
  have : ((ε / 2 : ℝ≥0) : ℝ) = (ε : ℝ) / 2 := by simp
  linarith

/-- **Stein's bound for the total variation distance to a centred normal law.** For every
probability measure `μ` on `ℝ` and every variance `v > 0`, the total variation distance from `μ`
to `N(0, v)` is at most twice the supremum over the total variation Stein class of
`|∫ (v f′(x) - x f(x)) dμ(x)|`. The class consists of continuously differentiable functions, so
no density of `μ` is needed, and no moment of `μ` is assumed. -/
theorem tvDist_le_iSup_tvSteinClass (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ≥0}
    (hv : v ≠ 0) :
    ENNReal.ofReal (tvDist μ (gaussianReal 0 v)) ≤
      2 * ⨆ f ∈ tvSteinClass v, ENNReal.ofReal |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ| := by
  set S := ⨆ f ∈ tvSteinClass v, ENNReal.ofReal |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ|
  rw [tvDist, ENNReal.ofReal_toReal (etvDist_ne_top _ _)]
  refine (etvDist_le_two_mul_iff (by simp)).2 fun A hA ↦ ?_
  rcases eq_or_ne S ⊤ with hS | hS
  · simp [hS]
  have hT : ∀ f ∈ tvSteinClass v, |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ| ≤ S.toReal :=
    fun f hf ↦ (ENNReal.ofReal_le_iff_le_toReal hS).1 (le_iSup₂ (f := fun f _ ↦
      ENNReal.ofReal |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ|) f hf)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hreal := measureReal_le_add_of_tvSteinClass μ hv hT hA hε
  calc μ A = ENNReal.ofReal (μ.real A) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal ((gaussianReal 0 v).real A + S.toReal + ε) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = gaussianReal 0 v A + S + ε := by
      rw [ENNReal.ofReal_add (by positivity) ε.coe_nonneg,
        ENNReal.ofReal_add measureReal_nonneg ENNReal.toReal_nonneg, ofReal_measureReal,
        ENNReal.ofReal_toReal hS, ENNReal.ofReal_coe_nnreal]

/-! ### The Kolmogorov bound -/

/-- A measurable function between the indicators of two lower half-lines has its integral
against a probability measure between the values of the cumulative distribution function at
the two endpoints. -/
private theorem cdf_le_integral_and_integral_le_cdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g ρ) {p q : ℝ}
    (h1 : ∀ x, (Iic p).indicator (1 : ℝ → ℝ) x ≤ g x)
    (h2 : ∀ x, g x ≤ (Iic q).indicator (1 : ℝ → ℝ) x) :
    cdf ρ p ≤ ∫ x, g x ∂ρ ∧ ∫ x, g x ∂ρ ≤ cdf ρ q := by
  have hi : Integrable g ρ := Integrable.of_bound hg 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs,
      abs_of_nonneg ((indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (h1 x))]
    exact (h2 x).trans (indicator_le_self' (fun _ _ ↦ zero_le_one) x))
  have hind (r : ℝ) : Integrable ((Iic r).indicator (1 : ℝ → ℝ)) ρ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  rw [← Measure.integral_indicator_Iic_one_eq_cdf, ← Measure.integral_indicator_Iic_one_eq_cdf]
  exact ⟨integral_mono (hind p) hi h1, integral_mono hi (hind q) h2⟩

/-- One smoothing step of the Kolmogorov bound: a bound `T` for the Stein operator on the
Kolmogorov class compares the cumulative distribution functions of `μ` and of the standard
normal law at points `ε` apart. -/
private theorem cdf_sub_cdf_le_of_kolSteinClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) {T : ℝ}
    (hT : ∀ f ∈ kolSteinClass v, |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ| ≤ T) (a : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    cdf μ (√(v : ℝ) * a) - cdf (gaussianReal 0 1) (a + ε) ≤ T ∧
      cdf (gaussianReal 0 1) a - cdf μ (√(v : ℝ) * (a + ε)) ≤ T := by
  have hs0 : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  have hvol : volume (Ioc a (a + ε)) = ENNReal.ofReal ε := by simp [Real.volume_Ioc]
  -- the uniform law on `(a, a + ε]`
  let ν : Measure ℝ := ProbabilityTheory.cond volume (Ioc a (a + ε))
  have : IsProbabilityMeasure ν :=
    cond_isProbabilityMeasure_of_finite (by simp [hvol, hε]) (by simp [hvol])
  have : NullSingletonClass ν := ⟨fun x ↦ by simp [ν, ProbabilityTheory.cond]⟩
  have hmem : ∀ᵐ y ∂ν, y ∈ Ioc a (a + ε) := ae_cond_mem measurableSet_Ioc
  have hlow (y : ℝ) : (Iic a).indicator (1 : ℝ → ℝ) y ≤ 1 - cdf ν y := by
    by_cases hy : y ≤ a
    · simp [hy, Measure.cdf_eq_zero_of_ae_lt ν (hmem.mono fun _ ht ↦ hy.trans_lt ht.1)]
    · simpa [hy] using cdf_le_one ν y
  have hupp (y : ℝ) : 1 - cdf ν y ≤ (Iic (a + ε)).indicator (1 : ℝ → ℝ) y := by
    by_cases hy : y ≤ a + ε
    · simpa [hy] using cdf_nonneg ν y
    · simp [hy, Measure.cdf_eq_one_of_ae_le ν (hmem.mono fun _ ht ↦ ht.2.trans (not_le.1 hy).le)]
  have hx (x p : ℝ) : (Iic (√(v : ℝ) * p)).indicator (1 : ℝ → ℝ) x =
      (Iic p).indicator (1 : ℝ → ℝ) (x / √(v : ℝ)) := by
    simp only [indicator, mem_Iic, div_le_iff₀' hs0, Pi.one_apply]
  have hkc : Continuous fun t ↦ 1 - cdf ν t :=
    continuous_const.sub (Measure.continuous_cdf_of_noAtoms ν)
  obtain ⟨f, hf, hfe⟩ := exists_mem_kolSteinClass_stein hv ν
  have hD := hT f hf
  have hkμ : Continuous fun x ↦ 1 - cdf ν (x / √(v : ℝ)) := hkc.comp (continuous_id.div_const _)
  obtain ⟨hμ1, hμ2⟩ := cdf_le_integral_and_integral_le_cdf μ hkμ.aestronglyMeasurable
    (p := √(v : ℝ) * a) (q := √(v : ℝ) * (a + ε)) (fun x ↦ hx x a ▸ hlow _)
    (fun x ↦ hx x (a + ε) ▸ hupp _)
  obtain ⟨hγ1, hγ2⟩ := cdf_le_integral_and_integral_le_cdf (gaussianReal 0 1)
    hkc.aestronglyMeasurable hlow hupp
  have hi : Integrable (fun x ↦ 1 - cdf ν (x / √(v : ℝ))) μ :=
    Integrable.of_bound hkμ.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [cdf_nonneg ν (x / √(v : ℝ)), cdf_le_one ν (x / √(v : ℝ))])
  simp_rw [hfe] at hD
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, abs_le]
    at hD
  constructor <;> linarith

/-- **Stein's bound for the Kolmogorov distance to a centred normal law.** For every probability
measure `μ` on `ℝ`, every variance `v > 0` and every point `z`, the distance between the
cumulative distribution functions of `μ` and of `N(0, v)` at `z` is at most the supremum over the
Kolmogorov Stein class of `|∫ (v f′(x) - x f(x)) dμ(x)|`. No moment of `μ` is assumed. -/
theorem abs_cdf_sub_le_iSup_kolSteinClass (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ≥0}
    (hv : v ≠ 0) (z : ℝ) :
    ENNReal.ofReal |cdf μ z - cdf (gaussianReal 0 v) z| ≤
      ⨆ f ∈ kolSteinClass v, ENNReal.ofReal |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ| := by
  set S := ⨆ f ∈ kolSteinClass v, ENNReal.ofReal |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ|
  rcases eq_or_ne S ⊤ with hS | hS
  · rw [hS]
    exact le_top
  have hT : ∀ f ∈ kolSteinClass v, |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ| ≤ S.toReal :=
    fun f hf ↦ (ENNReal.ofReal_le_iff_le_toReal hS).1 (le_iSup₂ (f := fun f _ ↦
      ENNReal.ofReal |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ|) f hf)
  have hs0 : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  have hΦ : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.2 fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  rw [cdf_gaussianReal_eq_cdf_zero_one 0 hv, sub_zero]
  refine ENNReal.ofReal_le_of_le_toReal (abs_sub_le_iff.2 ⟨?_, ?_⟩)
  · have hlim : Filter.Tendsto
        (fun ε : ℝ ↦ cdf μ z - cdf (gaussianReal 0 1) (z / √(v : ℝ) + ε))
        (nhdsWithin 0 (Ioi 0)) (nhds (cdf μ z - cdf (gaussianReal 0 1) (z / √(v : ℝ)))) := by
      have h : Filter.Tendsto
          (fun ε : ℝ ↦ cdf μ z - cdf (gaussianReal 0 1) (z / √(v : ℝ) + ε)) (nhds 0)
          (nhds (cdf μ z - cdf (gaussianReal 0 1) (z / √(v : ℝ) + 0))) :=
        (continuous_const.sub (hΦ.comp (continuous_const.add continuous_id))).tendsto 0
      rw [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_)
    have h := (cdf_sub_cdf_le_of_kolSteinClass μ hv hT (z / √(v : ℝ)) hε).1
    rwa [mul_div_cancel₀ _ hs0.ne'] at h
  · have hlim : Filter.Tendsto
        (fun ε : ℝ ↦ cdf (gaussianReal 0 1) (z / √(v : ℝ) - ε) - cdf μ z)
        (nhdsWithin 0 (Ioi 0)) (nhds (cdf (gaussianReal 0 1) (z / √(v : ℝ)) - cdf μ z)) := by
      have h : Filter.Tendsto
          (fun ε : ℝ ↦ cdf (gaussianReal 0 1) (z / √(v : ℝ) - ε) - cdf μ z) (nhds 0)
          (nhds (cdf (gaussianReal 0 1) (z / √(v : ℝ) - 0) - cdf μ z)) :=
        ((hΦ.comp (continuous_const.sub continuous_id)).sub continuous_const).tendsto 0
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_)
    have h := (cdf_sub_cdf_le_of_kolSteinClass μ hv hT (z / √(v : ℝ) - ε) hε).2
    rwa [sub_add_cancel, mul_div_cancel₀ _ hs0.ne'] at h

/-- **Stein's bound for the Kolmogorov distance, uniformly.** The Kolmogorov distance from a
probability measure `μ` on `ℝ` to `N(0, v)`, `v > 0`, is at most the supremum over the Kolmogorov
Stein class of `|∫ (v f′(x) - x f(x)) dμ(x)|`. -/
theorem kolmogorovDist_le_iSup_kolSteinClass (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ≥0}
    (hv : v ≠ 0) :
    ENNReal.ofReal (kolmogorovDist μ (gaussianReal 0 v)) ≤
      ⨆ f ∈ kolSteinClass v, ENNReal.ofReal |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ| := by
  rcases eq_or_ne (⨆ f ∈ kolSteinClass v,
    ENNReal.ofReal |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂μ|) ⊤ with hS | hS
  · rw [hS]
    exact le_top
  · exact ENNReal.ofReal_le_of_le_toReal (kolmogorovDist_le fun t ↦
      (ENNReal.ofReal_le_iff_le_toReal hS).1 (abs_cdf_sub_le_iSup_kolSteinClass μ hv t))

end TauCeti.Probability
