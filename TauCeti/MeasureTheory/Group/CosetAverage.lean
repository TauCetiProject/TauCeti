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
measure. If a set `S` is a union of cosets `v + M` and a bounded measurable function has integral
zero over every coset `v + M` with `v ∈ S`, then it has integral zero over `S`, provided `S` lies
in a set of finite measure. The proof averages the translates `v ↦ f (v + m)` over `m ∈ M`: each
has the same integral over `S` by invariance, and swapping the two integrals (Fubini) gives the
integrals over the cosets.

## Main results

* `MeasureTheory.setIntegral_eq_zero_of_forall_setIntegral_add_eq_zero`: the integral over `S`
  vanishes when the integral over every coset in `S` does.
-/

public section

open Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {V E : Type*} [AddGroup V] [MeasurableSpace V] [MeasurableAdd₂ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure V) [μ.IsAddRightInvariant] [SFinite μ]

/-- **Averaging over a subgroup.** If `S ⊆ L` is a union of cosets of `M`, with `L` of finite and
`M` of positive finite measure, and a bounded strongly measurable `f` has integral zero over every
coset `v + M` with `v ∈ S`, then `f` has integral zero over `S`. -/
theorem setIntegral_eq_zero_of_forall_setIntegral_add_eq_zero {M : AddSubgroup V} {S L : Set V}
    (hM : MeasurableSet (M : Set V)) (hS : MeasurableSet S) (hL : MeasurableSet L) (hSL : S ⊆ L)
    (hSM : ∀ m ∈ M, ∀ v, v + m ∈ S ↔ v ∈ S) (hμM : μ M ≠ 0) (hμMfin : μ M ≠ ∞) (hμL : μ L ≠ ∞)
    {f : V → E} (hf : StronglyMeasurable f) {C : ℝ} (hb : ∀ v, ‖f v‖ ≤ C)
    (h0 : ∀ v ∈ S, ∫ m in M, f (v + m) ∂μ = 0) :
    ∫ v in S, f v ∂μ = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  set g : V → E := S.indicator f with hg
  have hgS : ∀ m ∈ M, ∀ v, g (v + m) = S.indicator (fun v ↦ f (v + m)) v := fun m hm v ↦ by
    by_cases hv : v ∈ S
    · rw [hg, indicator_of_mem ((hSM m hm v).2 hv), indicator_of_mem hv]
    · rw [hg, indicator_of_notMem (fun h ↦ hv ((hSM m hm v).1 h)), indicator_of_notMem hv]
  -- Each translate of `g` by `m ∈ M` has the same integral over `L`.
  have htrans : ∀ m ∈ M, ∫ v in L, g (v + m) ∂μ = ∫ v in S, f v ∂μ := fun m hm ↦ by
    have hLall : ∫ v in L, g (v + m) ∂μ = ∫ v, g (v + m) ∂μ := by
      rw [← integral_indicator hL]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ L
      · rw [indicator_of_mem hv]
      · rw [indicator_of_notMem hv]
        exact ((hgS m hm v).trans (indicator_of_notMem (fun h ↦ hv (hSL h)) _)).symm
    rw [hLall, integral_add_right_eq_self (μ := μ) g m, hg, integral_indicator hS]
  -- Average over `M` and swap the integrals.
  have : IsFiniteMeasure (μ.restrict M) := isFiniteMeasure_restrict.mpr hμMfin
  have : IsFiniteMeasure (μ.restrict L) := isFiniteMeasure_restrict.mpr hμL
  have hF : Integrable (Function.uncurry fun (m v : V) ↦ g (v + m))
      ((μ.restrict M).prod (μ.restrict L)) :=
    Integrable.of_bound (C := C)
      ((hf.indicator hS).comp_measurable (measurable_snd.add measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ (norm_indicator_le_norm_self f (p.2 + p.1)).trans (hb _))
  have hswap := integral_integral_swap hF
  have hinner : ∀ v, ∫ m in M, g (v + m) ∂μ = 0 := fun v ↦ by
    by_cases hv : v ∈ S
    · rw [← h0 v hv]
      exact setIntegral_congr_fun hM fun m hm ↦ by rw [hgS m hm, indicator_of_mem hv]
    · refine (setIntegral_congr_fun hM fun m hm ↦ ?_).trans (integral_zero V E)
      rw [hgS m hm, indicator_of_notMem hv]
  simp only [hinner, integral_zero] at hswap
  rw [setIntegral_congr_fun hM (fun m hm ↦ htrans m hm), setIntegral_const] at hswap
  exact (smul_eq_zero.mp hswap).resolve_left (ENNReal.toReal_ne_zero.mpr ⟨hμM, hμMfin⟩)

end MeasureTheory
