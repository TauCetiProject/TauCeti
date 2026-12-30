/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Probability.PointProcess.Poisson.Filtered
public import TauCeti.Probability.Process.LeftLimProcess
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Probability.PointProcess.Poisson.PredictableIntegrability
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.Order.Cadlag

/-!
# The jump terms of Itô's formula converge absolutely

Let `N` be a Poisson random measure of intensity `ds ⊗ ν` relative to a filtration `ℱ`, and let `X`
be an adapted càdlàg process whose jumps are `φ(s, z)` at the points `(s, z)` of `N` with mark in
`U`, and `γ(s, z)` at those with mark outside `U`. The jumps of the first kind may be infinitely
many in bounded time. They enter the equation of `X` through a compensated integral, which needs
only that the energy `∫_{(0,t] × U} ‖φ‖² ds dν` is almost surely finite. The jumps of the second
kind are summed as they are, with `ν Uᶜ < ∞`. In Itô's formula for `f(X)` with `f` of class `C²`
the jumps contribute the two integrals

`∫_{(0,t] × U} (f(X₋ + φ) - f(X₋) - Df(X₋) φ) dN` and
`∫_{(0,t] × Uᶜ} (f(X₋ + γ) - f(X₋)) dN`,

where `X₋` is the left-limit process. This file proves that both converge absolutely, almost surely
for all times `t` at once. No moments of `X`, `φ` or `γ` are assumed, and no growth of `f`.

For the first one, the path of `X₋` up to the time `t` stays in a ball, on which the Taylor
remainder is at most `C ‖φ‖²` as long as `‖φ‖ ≤ 1`. So the remainder, truncated at `1`, has a
finite integral against `ds ⊗ ν`, and this suffices for a predictable integrand.

## Main results

The following are in the namespace `TauCeti.Probability.IsFilteredPoissonRandomMeasure`.

* `ae_forall_integrableOn_add_sub_sub_fderiv`: the first integrand is integrable, for a predictable
  process with locally bounded paths in place of `X₋`.
* `ae_forall_integrableOn_leftLim_add_sub_sub_fderiv`: the first integrand is integrable.
* `ae_forall_integrableOn_leftLim_add_sub`: the second integrand is integrable.

## References

* J. Poisat, *Lecture notes on jump processes*, Université Paris-Dauphine, 2023, §5.2.
-/

public section

open Bornology Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability.IsFilteredPoissonRandomMeasure

variable {Ω E V F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
  [NormedAddCommGroup V] [NormedAddCommGroup F]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  [SigmaFinite ν] {X Y : ℝ≥0 → Ω → V} {φ : ℝ≥0 → Ω → E → V} {f : V → F} {U : Set E}

section Taylor

variable [NormedSpace ℝ V] [ProperSpace V] [NormedSpace ℝ F]

/-- On a ball of the base points, the Taylor remainder of a `C²` map, truncated at `1`, is at most a
constant multiple of the squared increment, for increments of any size. -/
private theorem exists_min_eNorm_add_sub_sub_fderiv_le (hf : ContDiff ℝ 2 f) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ x, ‖x‖ ≤ R → ∀ v,
      min ‖f (x + v) - f x - fderiv ℝ f x v‖ₑ 1 ≤ C * ‖v‖ₑ ^ 2 := by
  obtain ⟨C, hC⟩ := hf.exists_norm_sub_sub_fderiv_le (isCompact_closedBall (0 : V) (R + 1))
    (convex_closedBall 0 (R + 1))
  refine ⟨max C 1, fun x hx v ↦ ?_⟩
  rcases le_total ‖v‖ 1 with hv | hv
  · have h := hC x (mem_closedBall_zero_iff.2 (by linarith)) (x + v)
      (mem_closedBall_zero_iff.2 ((norm_add_le x v).trans (add_le_add hx hv)))
    rw [add_sub_cancel_left] at h
    have h' : ‖f (x + v) - f x - fderiv ℝ f x v‖ₑ ≤ C * ‖v‖ₑ ^ 2 := by
      simp only [eNorm_eq_nnNorm]
      exact_mod_cast h
    calc _ ≤ (C : ℝ≥0∞) * ‖v‖ₑ ^ 2 := (min_le_left _ _).trans h'
      _ ≤ _ := by gcongr; exact le_max_left C 1
  · have h1 : (1 : ℝ≥0∞) ≤ ‖v‖ₑ := by
      rw [← ofReal_norm]
      exact ENNReal.one_le_ofReal.2 hv
    exact (min_le_right _ _).trans (one_le_mul_of_one_le_of_one_le
      (ENNReal.one_le_coe_iff.2 (le_max_right C 1)) (one_le_pow₀ h1))

/-- Let `N` be a Poisson random measure relative to `ℱ` whose mark measure `ν` is σ-finite. Let `Y`
be a predictable process whose paths are almost surely bounded in bounded time, `φ` a predictable
integrand and `U` a measurable set of marks such that `∫_{(0,t] × U} ‖φ‖² ds dν` is almost surely
finite for every `t`. Then, for `f` of class `C²`, almost surely the Taylor remainder
`f(Y + φ) - f(Y) - Df(Y) φ` is integrable over `(0, t] × U` against `N`, for all `t` at once. -/
theorem ae_forall_integrableOn_add_sub_sub_fderiv (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hY : IsStronglyPredictable ℱ Y) (hYb : ∀ᵐ ω ∂P, ∀ t, IsBounded ((Y · ω) '' Ioc 0 t))
    (hφ : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ φ p.1.1 p.1.2 p.2) (hU : MeasurableSet U)
    (hφE : ∀ t, ∀ᵐ ω ∂P, ∫⁻ p in Ioc 0 t ×ˢ U, ‖φ p.1 ω p.2‖ₑ ^ 2 ∂(nnvolume.prod ν) < ∞)
    (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, IntegrableOn
      (fun p ↦ f (Y p.1 ω + φ p.1 ω p.2) - f (Y p.1 ω) - fderiv ℝ f (Y p.1 ω) (φ p.1 ω p.2))
      (Ioc 0 t ×ˢ U) (N ω) := by
  have hY' : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ Y p.1.1 p.1.2 :=
    hY.stronglyMeasurable_uncurry.comp_measurable measurable_fst
  have hr : StronglyMeasurable[ℱ.predictable.prod inferInstance] fun p : (ℝ≥0 × Ω) × E ↦
      f (Y p.1.1 p.1.2 + φ p.1.1 p.1.2 p.2) - f (Y p.1.1 p.1.2) -
        fderiv ℝ f (Y p.1.1 p.1.2) (φ p.1.1 p.1.2 p.2) := by
    have hc : Continuous fun q : V × V ↦ f (q.1 + q.2) - f q.1 - fderiv ℝ f q.1 q.2 := by
      have h1 := hf.continuous
      have h2 := hf.continuous_fderiv two_ne_zero
      fun_prop
    exact hc.comp_stronglyMeasurable (hY'.prodMk hφ)
  have hφE' : ∀ᵐ ω ∂P, ∀ n : ℕ,
      ∫⁻ p in Ioc 0 (n : ℝ≥0) ×ˢ U, ‖φ p.1 ω p.2‖ₑ ^ 2 ∂(nnvolume.prod ν) < ∞ :=
    ae_all_iff.2 fun n ↦ hφE n
  filter_upwards [hN.ae_forall_integrableOn_of_lintegral_min_lt_top (h := fun s ω z ↦
    f (Y s ω + φ s ω z) - f (Y s ω) - fderiv ℝ f (Y s ω) (φ s ω z)) hr hU, hYb, hφE']
    with ω hω hb hE t
  refine hω t ?_
  obtain ⟨R, hR⟩ := (hb t).exists_norm_le
  obtain ⟨C, hC⟩ := exists_min_eNorm_add_sub_sub_fderiv_le hf R
  obtain ⟨n, hn⟩ := exists_nat_ge t
  calc _ ≤ ∫⁻ p in Ioc 0 t ×ˢ U, C * ‖φ p.1 ω p.2‖ₑ ^ 2 ∂(nnvolume.prod ν) :=
        setLIntegral_mono' (measurableSet_Ioc.prod hU) fun p hp ↦
          hC _ (hR _ (mem_image_of_mem _ hp.1)) _
    _ = C * ∫⁻ p in Ioc 0 t ×ˢ U, ‖φ p.1 ω p.2‖ₑ ^ 2 ∂(nnvolume.prod ν) :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top ((lintegral_mono_set
        (prod_mono (Ioc_subset_Ioc_right hn) subset_rfl)).trans_lt (hE n))

/-- **The compensated jump term of Itô's formula converges absolutely.** Let `N` be a Poisson random
measure relative to `ℱ` whose mark measure `ν` is σ-finite. Let `X` be an adapted càdlàg process,
`φ` a predictable integrand and `U` a measurable set of marks such that
`∫_{(0,t] × U} ‖φ‖² ds dν` is almost surely finite for every `t`. Then, for `f` of class `C²`,
almost surely `f(X₋ + φ) - f(X₋) - Df(X₋) φ` is integrable over `(0, t] × U` against `N`, for all
`t` at once. -/
theorem ae_forall_integrableOn_leftLim_add_sub_sub_fderiv
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hφ : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ φ p.1.1 p.1.2 p.2) (hU : MeasurableSet U)
    (hφE : ∀ t, ∀ᵐ ω ∂P, ∫⁻ p in Ioc 0 t ×ˢ U, ‖φ p.1 ω p.2‖ₑ ^ 2 ∂(nnvolume.prod ν) < ∞)
    (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, IntegrableOn
      (fun p ↦ f (Function.leftLim (X · ω) p.1 + φ p.1 ω p.2) - f (Function.leftLim (X · ω) p.1) -
        fderiv ℝ f (Function.leftLim (X · ω) p.1) (φ p.1 ω p.2)) (Ioc 0 t ×ˢ U) (N ω) := by
  have hpred := hX.isStronglyPredictable_leftLimProcess_of_isCadlag hXc
  rw [leftLimProcess_eq_leftLim] at hpred
  refine hN.ae_forall_integrableOn_add_sub_sub_fderiv (Y := fun t ω ↦ Function.leftLim (X · ω) t)
    hpred (.of_forall fun ω t ↦ ?_) hφ hU hφE hf
  obtain ⟨C, hC⟩ := (hXc ω).bddAbove_norm_image_Iic t
  refine isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_image.2 fun s hs ↦ ?_⟩
  have h := (hXc ω).dist_leftLim_le (IsCadlag.const (c := (0 : V))) (T := t) (C := C)
    (fun r hr ↦ by simpa only [dist_zero_right] using hC (mem_image_of_mem _ hr)) hs.2
  rwa [continuousWithinAt_const.leftLim_eq, dist_zero_right] at h

end Taylor

/-- **The uncompensated jump term of Itô's formula converges absolutely.** Let `N` be a Poisson
random measure relative to `ℱ` whose mark measure `ν` is σ-finite. Let `X` be an adapted càdlàg
process, `γ` a predictable integrand and `U` a measurable set of marks with `ν U < ∞`. Then, for `f`
continuous, almost surely `f(X₋ + γ) - f(X₋)` is integrable over `(0, t] × U` against `N`, for all
`t` at once. -/
theorem ae_forall_integrableOn_leftLim_add_sub (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, IsCadlag (X · ω)) {γ : ℝ≥0 → Ω → E → V}
    (hγ : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ γ p.1.1 p.1.2 p.2) (hU : MeasurableSet U) (hνU : ν U ≠ ∞)
    (hf : Continuous f) :
    ∀ᵐ ω ∂P, ∀ t, IntegrableOn
      (fun p ↦ f (Function.leftLim (X · ω) p.1 + γ p.1 ω p.2) - f (Function.leftLim (X · ω) p.1))
      (Ioc 0 t ×ˢ U) (N ω) := by
  have hpred := hX.isStronglyPredictable_leftLimProcess_of_isCadlag hXc
  rw [leftLimProcess_eq_leftLim] at hpred
  have hc : Continuous fun q : V × V ↦ f (q.1 + q.2) - f q.1 := by fun_prop
  exact hN.ae_forall_integrableOn (h := fun s ω z ↦ f (Function.leftLim (X · ω) s + γ s ω z) -
    f (Function.leftLim (X · ω) s)) (hc.comp_stronglyMeasurable
    ((hpred.stronglyMeasurable_uncurry.comp_measurable measurable_fst).prodMk hγ)) hU hνU

end TauCeti.Probability.IsFilteredPoissonRandomMeasure
