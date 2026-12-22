/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.Deriv.CountableLevels
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The square root of a nonnegative absolutely continuous function

The derivative formula for the square root can be integrated even across zeros of the
function, provided the quotient is integrable. This is the step that allows a density of
finite Fisher information to vanish in the theory of location models.

We regularize by adding a positive constant under the radical. The exceptional level at
zero is harmless by `Set.Countable.ae_deriv_eq_zero_on_preimage`. See Bickel, Klaassen,
Ritov and Wellner, *Efficient and Adaptive Estimation for Semiparametric Models*,
Appendix A.5, Corollary 1 (p. 460).
-/

public section

open MeasureTheory Set Filter Topology

namespace AbsolutelyContinuousOnInterval

variable {a b : ℝ} {f g : ℝ → ℝ}

/-- The fundamental theorem of calculus for `√(f + ε)` when `f` is nonnegative and absolutely
continuous with a.e. derivative `g` and `ε` is positive. -/
theorem integral_div_two_mul_sqrt_add (hf : AbsolutelyContinuousOnInterval f a b)
    (h₀ : ∀ x ∈ uIcc a b, 0 ≤ f x) (hg : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt f (g x) x)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x in a..b, g x / (2 * √(f x + ε)) = √(f b + ε) - √(f a + ε) := by
  have hac : AbsolutelyContinuousOnInterval (fun x ↦ √(f x + ε)) a b :=
    (Real.lipschitzOnWith_sqrt_Ici hε).comp_absolutelyContinuousOnInterval
      (fun x hx ↦ le_add_of_nonneg_left (h₀ x hx))
      (hf.add contDiffOn_const.absolutelyContinuousOnInterval)
  apply hac.integral_eq_sub_of_ae_hasDerivAt
  filter_upwards [hg] with x hx hmem
  exact ((hx hmem).add_const ε).sqrt
    (add_pos_of_nonneg_of_pos (h₀ x (uIoc_subset_uIcc hmem)) hε).ne'

/-- The fundamental theorem of calculus for the square root of a nonnegative absolutely
continuous function with a.e. derivative `g`. The integrand is taken to be zero where `f`
vanishes. -/
theorem integral_div_two_mul_sqrt_eq_sub (hf : AbsolutelyContinuousOnInterval f a b)
    (h₀ : ∀ x ∈ uIcc a b, 0 ≤ f x) (hg : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt f (g x) x)
    (hint : IntervalIntegrable (fun x ↦ g x / (2 * √(f x))) volume a b) :
    ∫ x in a..b, g x / (2 * √(f x)) = √(f b) - √(f a) := by
  have hz : ∀ᵐ x, x ∈ uIoc a b → f x = 0 → g x = 0 := by
    filter_upwards [hg, (countable_singleton 0).ae_deriv_eq_zero_on_preimage f volume]
      with x hx hzero hmem hfx
    exact (hx hmem).deriv.symm.trans (hzero hfx)
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ x in a..b, g x / (2 * √(f x + ε))) (𝓝[>] 0)
      (𝓝 (∫ x in a..b, g x / (2 * √(f x)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖g x / (2 * √(f x))‖) ?_ ?_ hint.norm ?_
    · have hm := (hf.intervalIntegrable_of_ae_hasDerivAt hg)
        |>.aestronglyMeasurable_restrict_uIoc.aemeasurable
      have hfm := hf.continuousOn.mono uIoc_subset_uIcc
      exact .of_forall fun ε ↦ (hm.div (aemeasurable_const.mul
        ((hfm.add (continuousOn_const (c := ε))).sqrt.aemeasurable measurableSet_uIoc)))
          |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [hz] with x hx hmem
      rcases (h₀ x (uIoc_subset_uIcc hmem)).eq_or_lt with h | h
      · simp [hx hmem h.symm]
      simp only [norm_div, Real.norm_eq_abs, abs_mul, abs_two,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      exact le_add_of_nonneg_right hε.le
    · filter_upwards [hz] with x hx hmem
      rcases (h₀ x (uIoc_subset_uIcc hmem)).eq_or_lt with h | h
      · simp [hx hmem h.symm]
      have ht : Tendsto (fun ε : ℝ ↦ f x + ε) (𝓝[>] 0) (𝓝 (f x)) := by
        simpa using (tendsto_const_nhds (x := f x)).add
          (tendsto_id.mono_left (nhdsWithin_le_nhds (a := 0) (s := Ioi (0 : ℝ))))
      exact tendsto_const_nhds.div (tendsto_const_nhds.mul ht.sqrt) (by positivity)
  have hcont : Continuous (fun ε : ℝ ↦ √(f b + ε) - √(f a + ε)) := by fun_prop
  refine tendsto_nhds_unique hlim ?_
  have ht := hcont.continuousWithinAt (s := Ioi 0) (x := 0)
  simp only [ContinuousWithinAt, add_zero] at ht
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun _ hε ↦
    (hf.integral_div_two_mul_sqrt_add h₀ hg hε).symm)

end AbsolutelyContinuousOnInterval

/-- If a nonnegative primitive `f` of `g` has finite Fisher integral `∫ g² / f`, then `√f`
is a primitive of the square-integrable function `g / (2 √f)`, including on intervals
containing zeros of `f`. -/
theorem TauCeti.memLp_div_two_mul_sqrt_and_integral_eq_sub {f g : ℝ → ℝ}
    (h₀ : ∀ x, 0 ≤ f x) (hg : ∀ a b, IntervalIntegrable g volume a b)
    (hf : ∀ x, f x = f 0 + ∫ y in (0 : ℝ)..x, g y)
    (hi : Integrable fun x ↦ g x ^ 2 / f x) :
    MemLp (fun x ↦ g x / (2 * √(f x))) 2 volume ∧
      ∀ a b, ∫ x in a..b, g x / (2 * √(f x)) = √(f b) - √(f a) := by
  have hg' : LocallyIntegrable g volume := fun x ↦
    ⟨Ioc (x - 1) (x + 1), Ioc_mem_nhds (by linarith) (by linarith),
      (hg (x - 1) (x + 1)).1⟩
  have hfc : Continuous f :=
    (continuous_const.add (intervalIntegral.continuous_primitive hg 0)).congr
      (fun x ↦ (hf x).symm)
  have hL : MemLp (fun x ↦ g x / (2 * √(f x))) 2 volume := by
    rw [memLp_two_iff_integrable_sq]
    · simp_rw [div_mul_eq_div_div_swap, div_pow _ (2 : ℝ), Real.div_sqrt_sq (h₀ _)]
      exact hi.div_const _
    exact (hg'.aestronglyMeasurable.aemeasurable.div
      (aemeasurable_const.mul hfc.sqrt.aemeasurable)).aestronglyMeasurable
  refine ⟨hL, fun a b ↦ ?_⟩
  have heq : f = fun x ↦ f a + ∫ y in a..x, g y := by
    funext x
    rw [hf x, hf a, add_assoc, intervalIntegral.integral_add_adjacent_intervals (hg 0 a) (hg a x)]
  have hac : AbsolutelyContinuousOnInterval f a b := by
    rw [heq]
    exact contDiffOn_const.absolutelyContinuousOnInterval.add
      ((hg a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine hac.integral_div_two_mul_sqrt_eq_sub (fun x _ ↦ h₀ x) ?_
    ((hL.locallyIntegrable one_le_two).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg'] with x hx _
  rw [heq]
  exact (hx a).const_add _
