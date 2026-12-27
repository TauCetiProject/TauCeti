/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps
import TauCeti.Order.Interval.Set.Basic
import TauCeti.Topology.Order.LeftRight

/-!
# Stieltjes vector measures of step functions

Let `f s = ∑ k ∈ S with τ k ≤ s, y k` be the right-continuous step function to which each `k` in a
finite set `S` contributes `y k` from the point `τ k` on. Its jump at a point `t` which is not a
bottom element is the sum of the `y k` over the `k` with `τ k = t`, in which contributions may
cancel; the contributions at a bottom element are part of the initial value of `f`. The Stieltjes
vector measure of `f` is the sum of the Dirac vector measures `y k δ_{τ k}` over the points `τ k`
which are not a bottom element (`BoundedVariationOn.stieltjesMeasure_eq_sum_dirac`). Its variation
is therefore at most `∑ k, ‖y k‖ δ_{τ k}`
(`BoundedVariationOn.variation_stieltjesMeasure_le_sum_dirac`), with a strict inequality possible
when several `τ k` are equal, and every function is integrable against it
(`BoundedVariationOn.integrable_stieltjesMeasure_of_eq_sum`).

A function `b s = ∑ u ∈ A with u ≤ s, y u`, for a set `A` with finitely many points up to any point,
is such a step function once stopped at any `t`. This gives its integrals up to `t`
(`BoundedVariationOn.lintegral_variation_stieltjesMeasure_le_of_eq_sum_inter_Iic`,
`BoundedVariationOn.integrable_stieltjesMeasure_of_eq_sum_inter_Iic`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace BoundedVariationOn

variable {α κ E F : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [SecondCountableTopology α] [CompactIccSpace α] [MeasurableSpace α] [BorelSpace α]
  [NormedAddCommGroup E] [CompleteSpace E] {f : α → E}

section Finset

variable {S : Finset κ} {τ : κ → α} {y : κ → E}

/-- The Stieltjes vector measure of the step function `f s = ∑ k ∈ S with τ k ≤ s, y k`, for a
finite set `S`, is the sum of the Dirac vector measures `y k δ_{τ k}` over the points `τ k` which
are not a bottom element. The contributions `y k` at a bottom element belong to the initial value of
`f`, which the measure does not see. -/
theorem stieltjesMeasure_eq_sum_dirac [DecidablePred fun k ↦ IsBot (τ k)]
    (hf : BoundedVariationOn f univ) (h : ∀ s, f s = ∑ k ∈ S with τ k ≤ s, y k) :
    hf.stieltjesMeasure = ∑ k ∈ S with ¬ IsBot (τ k), VectorMeasure.dirac (τ k) (y k) := by
  have hrc : IsRightContinuous f := fun a ↦ by
    refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ x in 𝓝[>] a, ∀ k ∈ S, (τ k ≤ x ↔ τ k ≤ a) := by
      simpa only [mem_Iic] using
        (Finset.eventually_all S).2 fun k _ ↦ TauCeti.eventually_nhdsGT_mem_Iic_iff a (τ k)
    filter_upwards [hev] with x hx
    rw [h, h, Finset.filter_congr hx]
  have hlim (a : α) : f.rightLim a = f a := (continuousWithinAt_Ioi_iff_Ici.1 (hrc a)).rightLim_eq
  classical
  have happly {s : Set α} (hs : MeasurableSet s) :
      (∑ k ∈ S with ¬ IsBot (τ k), VectorMeasure.dirac (τ k) (y k)) s =
        ∑ k ∈ S with ¬ IsBot (τ k), if τ k ∈ s then y k else 0 := by
    rw [← FunLike.coeAddMonoidHom_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk <;> simp [hs, hk]
  refine (hf.eq_stieltjesMeasure_of_apply_Ioc (fun a b hab ↦ ?_) fun a ha ↦ ?_).symm
  · rw [happly measurableSet_Ioc, hlim, hlim, h, h, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hka : τ k ≤ a
    · simp [hka, hka.trans hab]
    · have hk : ¬ IsBot (τ k) := fun hk ↦ hka (hk a)
      simp [hka, not_le.1 hka, hk]
  · rw [happly (measurableSet_singleton a), hlim, sub_self]
    refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun hka ↦ ?_
    exact absurd ((mem_singleton_iff.1 hka).symm ▸ ha) (Finset.mem_filter.1 hk).2

/-- The variation of the Stieltjes vector measure of the step function
`f s = ∑ k ∈ S with τ k ≤ s, y k` is at most the sum of the point masses `‖y k‖` at the points `τ k`
which are not a bottom element. It can be smaller, since contributions `y k` at the same point may
cancel. -/
theorem variation_stieltjesMeasure_le_sum_dirac [DecidablePred fun k ↦ IsBot (τ k)]
    (hf : BoundedVariationOn f univ) (h : ∀ s, f s = ∑ k ∈ S with τ k ≤ s, y k) :
    hf.stieltjesMeasure.variation ≤ ∑ k ∈ S with ¬ IsBot (τ k), ‖y k‖ₑ • Measure.dirac (τ k) := by
  rw [hf.stieltjesMeasure_eq_sum_dirac h]
  simpa only [VectorMeasure.variation_dirac] using
    VectorMeasure.variation_finsetSum_le _ fun k ↦ VectorMeasure.dirac (τ k) (y k)

/-- Every function, measurable or not, is integrable against the Stieltjes vector measure of a step
function with finitely many jumps. -/
theorem integrable_stieltjesMeasure_of_eq_sum [NormedAddCommGroup F]
    (hf : BoundedVariationOn f univ) (h : ∀ s, f s = ∑ k ∈ S with τ k ≤ s, y k) (g : α → F) :
    hf.stieltjesMeasure.Integrable g := by
  classical
  refine Integrable.mono_measure ?_ (hf.variation_stieltjesMeasure_le_sum_dirac h)
  exact integrable_finsetSum_measure.2 fun k _ ↦
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)

end Finset

section InterIic

variable {b y : α → E} {A : Set α} {t : α}

/-- Let `b s = ∑ u ∈ A with u ≤ s, y u`, for a set `A` with finitely many points up to any
point. The integral up to `t` of a function `f ≥ 0`, measurable or not, against the variation of the
Stieltjes vector measure of `b` is at most `∑ u ∈ A with u ≤ t, f u * ‖y u‖`. -/
theorem lintegral_variation_stieltjesMeasure_le_of_eq_sum_inter_Iic
    (hv : BoundedVariationOn (fun s ↦ b (min s t)) univ) (hA : ∀ s, (A ∩ Iic s).Finite)
    (hb : ∀ s, b s = ∑ u ∈ (hA s).toFinset, y u) (f : α → ℝ≥0∞) :
    ∫⁻ s, f s ∂hv.stieltjesMeasure.variation ≤ ∑ u ∈ (hA t).toFinset, f u * ‖y u‖ₑ := by
  classical
  have h (s : α) : b (min s t) = ∑ u ∈ (hA t).toFinset with u ≤ s, y u := by
    rw [hb, (hA t).toFinset_inter_Iic_inf]
  refine (lintegral_mono' (hv.variation_stieltjesMeasure_le_sum_dirac h) le_rfl).trans ?_
  simp only [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    mul_comm ‖_‖ₑ]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Let `b s = ∑ u ∈ A with u ≤ s, y u`, for a set `A` with finitely many points up to any
point. Every function, measurable or not, is integrable up to `t` against the Stieltjes vector
measure of `b`. -/
theorem integrable_stieltjesMeasure_of_eq_sum_inter_Iic [NormedAddCommGroup F]
    (hv : BoundedVariationOn (fun s ↦ b (min s t)) univ) (hA : ∀ s, (A ∩ Iic s).Finite)
    (hb : ∀ s, b s = ∑ u ∈ (hA s).toFinset, y u) (g : α → F) :
    hv.stieltjesMeasure.Integrable g :=
  hv.integrable_stieltjesMeasure_of_eq_sum
    (fun s ↦ by rw [hb, (hA t).toFinset_inter_Iic_inf]) g

end InterIic

end BoundedVariationOn
