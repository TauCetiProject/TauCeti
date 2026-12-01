/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Averaging over cosets of a subgroup

Let `μ` be a right-invariant measure on an additive group and `M` a subgroup of positive finite
measure. If a set `S` is a union of cosets `v + M` and a measurable function integrable on `S` has
integral zero over every coset `v + M` with `v ∈ S`, then it has integral zero over `S`. The proof
averages the translates `v ↦ f (v + m)` over `m ∈ M`: each has the same integral over `S` by
invariance, and swapping the two integrals (Fubini) gives the integrals over the cosets.

## Main results

* `MeasureTheory.setIntegral_add_left_of_mem`: translating by an element of a subgroup `M` does
  not change an integral over `M`.
* `MeasureTheory.setIntegral_eq_zero_of_forall_setIntegral_add_eq_zero`: the integral over `S`
  vanishes when the integral over every coset in `S` does.
-/

public section

open Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {V E : Type*} [AddGroup V] [MeasurableSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translating by an element `y` of a subgroup `M` does not change an integral over `M` for a
left-invariant measure. -/
theorem setIntegral_add_left_of_mem [MeasurableAdd V] {μ : Measure V} [μ.IsAddLeftInvariant]
    {M : AddSubgroup V} (hM : MeasurableSet (M : Set V)) (f : V → E) {y : V} (hy : y ∈ M) :
    ∫ v in M, f (y + v) ∂μ = ∫ v in M, f v ∂μ := by
  rw [← integral_indicator hM, ← integral_indicator hM]
  conv_rhs => rw [← integral_add_left_eq_self (μ := μ) _ y]
  congr 1 with v
  have hv : y + v ∈ (M : Set V) ↔ v ∈ (M : Set V) := M.add_mem_cancel_left hy
  by_cases h : v ∈ (M : Set V)
  · rw [indicator_of_mem (hv.mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (fun h' ↦ h (hv.mp h')), indicator_of_notMem h]

variable [MeasurableAdd₂ V] (μ : Measure V) [μ.IsAddRightInvariant] [SFinite μ]

/-- **Averaging over a subgroup.** If `S` is a union of cosets of `M`, with `M` of positive finite
measure, and a strongly measurable `f`, integrable on `S`, has integral zero over every coset
`v + M` with `v ∈ S`, then `f` has integral zero over `S`. -/
theorem setIntegral_eq_zero_of_forall_setIntegral_add_eq_zero {M : AddSubgroup V} {S : Set V}
    (hM : MeasurableSet (M : Set V)) (hS : MeasurableSet S)
    (hSM : ∀ m ∈ M, ∀ v, v + m ∈ S ↔ v ∈ S) (hμM : μ M ≠ 0) (hμMfin : μ M ≠ ∞)
    {f : V → E} (hf : StronglyMeasurable f) (hfS : IntegrableOn f S μ)
    (h0 : ∀ v ∈ S, ∫ m in M, f (v + m) ∂μ = 0) :
    ∫ v in S, f v ∂μ = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  set g : V → E := S.indicator f with hg
  have hgint : Integrable g μ := (integrable_indicator_iff hS).mpr hfS
  have hgS : ∀ m ∈ M, ∀ v, g (v + m) = S.indicator (fun v ↦ f (v + m)) v := fun m hm v ↦ by
    by_cases hv : v ∈ S
    · rw [hg, indicator_of_mem ((hSM m hm v).2 hv), indicator_of_mem hv]
    · rw [hg, indicator_of_notMem (fun h ↦ hv ((hSM m hm v).1 h)), indicator_of_notMem hv]
  -- Each translate of `g` has the same integral as `g`, which is the integral of `f` over `S`.
  have htrans : ∀ m, ∫ v, g (v + m) ∂μ = ∫ v in S, f v ∂μ := fun m ↦ by
    rw [integral_add_right_eq_self (μ := μ) g m, hg, integral_indicator hS]
  -- Average over `M` and swap the integrals.
  have : IsFiniteMeasure (μ.restrict M) := isFiniteMeasure_restrict.mpr hμMfin
  have hF : Integrable (Function.uncurry fun (m v : V) ↦ g (v + m)) ((μ.restrict M).prod μ) := by
    refine (integrable_prod_iff ((hf.indicator hS).comp_measurable
      (measurable_snd.add measurable_fst)).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun m ↦ hgint.comp_add_right m, ?_⟩
    exact (integrable_const (∫ v, ‖g v‖ ∂μ)).congr (Eventually.of_forall fun m ↦
      (integral_add_right_eq_self (μ := μ) (fun v ↦ ‖g v‖) m).symm)
  have hswap := integral_integral_swap hF
  have hinner : ∀ v, ∫ m in M, g (v + m) ∂μ = 0 := fun v ↦ by
    by_cases hv : v ∈ S
    · rw [← h0 v hv]
      exact setIntegral_congr_fun hM fun m hm ↦ by rw [hgS m hm, indicator_of_mem hv]
    · refine (setIntegral_congr_fun hM fun m hm ↦ ?_).trans (integral_zero V E)
      rw [hgS m hm, indicator_of_notMem hv]
  simp only [hinner, integral_zero, htrans, setIntegral_const] at hswap
  exact (smul_eq_zero.mp hswap).resolve_left (ENNReal.toReal_ne_zero.mpr ⟨hμM, hμMfin⟩)

end MeasureTheory
