/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.FundamentalDomain.Translation

/-!
# Averaging a periodic function along a segment

Let `f` be a continuous function on a proper normed space, periodic under a subgroup `Γ`
with a bounded fundamental domain `s`. Replacing `f` by its averages `x ↦ ∫₀¹ f (x + t v) dt` along
the translates of a segment does not change its integral over `s`
(`MeasureTheory.IsAddFundamentalDomain.setIntegral_intervalIntegral_add_smul`): the integral of each
translate of `f` over `s` is that of `f`.

## Main results

* `MeasureTheory.IsAddFundamentalDomain.setIntegral_intervalIntegral_add_smul`: the integral over a
  bounded fundamental domain of the averages of a continuous periodic function along a segment.
-/

public section

open Bornology Function
open scoped Pointwise

namespace MeasureTheory.IsAddFundamentalDomain

/-- For a continuous function `f`, periodic under a subgroup `Γ` with a bounded
fundamental domain `s`, the averages `x ↦ ∫₀¹ f (x + t v) dt` have the same integral over `s` as
`f`. -/
theorem setIntegral_intervalIntegral_add_smul {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {μ : Measure V} [μ.IsAddLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] {Γ : AddSubgroup V} {s : Set V}
    (hs : IsAddFundamentalDomain Γ s μ) (hsb : IsBounded s) {f : V → W}
    (hf : Continuous f) (hper : ∀ a ∈ Γ, Periodic f a) (v : V) :
    ∫ x in s, (∫ t in (0 : ℝ)..1, f (x + t • v)) ∂μ = ∫ x in s, f x ∂μ := by
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  -- If `s` is not a null set, then `Γ` is countable, since its translates are almost disjoint.
  rcases eq_or_ne (μ s) 0 with h | h
  · simp [Measure.restrict_eq_zero.2 h]
  have : Countable Γ := by
    have h' := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := μ) (As := fun a : Γ ↦ a +ᵥ s)
      (fun a ↦ hs.nullMeasurableSet_vadd a) hs.aedisjoint
    simpa [measure_vadd, pos_iff_ne_zero, h, Set.countable_univ_iff] using h'
  have hint : Integrable (uncurry fun (t : ℝ) (x : V) ↦ f (x + t • v))
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod (μ.restrict s)) := by
    rw [Measure.prod_restrict]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_Icc.prod hsb.isCompact_closure) |>.mono_set
      (Set.prod_mono (Set.uIoc_subset_uIcc.trans_eq (Set.uIcc_of_le zero_le_one)) subset_closure)
  have hae (a : Γ) : (fun x ↦ f (a +ᵥ x)) =ᵐ[μ] f := .of_forall fun x ↦ by
    simpa only [AddSubgroup.vadd_def, vadd_eq_add, add_comm (a : V)] using hper a a.property x
  rw [← intervalIntegral_integral_swap hint]
  simp [hs.setIntegral_comp_add_right hae]

end MeasureTheory.IsAddFundamentalDomain
