/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.BoundedVariation

/-!
# Measurability of path variation

A family of continuous paths with measurable evaluations has measurable total variation.
This includes infinite variation and therefore also makes the event of bounded variation
measurable. Restriction to a compact time interval gives the finite-horizon form used for
variation processes of adapted continuous paths.

The path-space step uses Mathlib's evaluation-generated Borel sigma algebra on continuous maps;
lower semicontinuity of variation then supplies measurability without choosing partitions.
-/

public section

open MeasureTheory Set

namespace Measurable

variable {Ω α E : Type*} [MeasurableSpace Ω] [LinearOrder α] [TopologicalSpace α]
  [SecondCountableTopology α] [LocallyCompactSpace α]
  [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {X : α → Ω → E}

/-- Total variation of a continuous random path is measurable, even when it is infinite. -/
theorem eVariationOn (hX : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous (fun t => X t ω)) (s : Set α) :
    Measurable (fun ω => eVariationOn (fun t => X t ω) s) := by
  let F : Ω → C(α, E) := fun ω => ⟨fun t => X t ω, hc ω⟩
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.mpr hX
  exact (ContinuousMap.lowerSemicontinuous_eVariationOn s).measurable.comp hF

/-- Variation on a closed interval is measurable when evaluations are measurable and paths
are continuous on that interval. No bounded-variation assumption is needed. -/
theorem eVariationOn_Icc [OrderClosedTopology α] {a b : α}
    (hX : ∀ t ∈ Icc a b, Measurable (X t))
    (hc : ∀ ω, ContinuousOn (fun t => X t ω) (Icc a b)) :
    Measurable (fun ω => _root_.eVariationOn (fun t => X t ω) (Icc a b)) := by
  let : LocallyCompactSpace (Icc a b) := isClosed_Icc.locallyCompactSpace
  have hm := Measurable.eVariationOn (X := fun t : Icc a b => X t)
    (fun t => hX t t.property) (fun ω => (hc ω).domRestrict) univ
  have he (ω : Ω) :
      _root_.eVariationOn (fun t : Icc a b => X t ω) univ =
        _root_.eVariationOn (fun t => X t ω) (Icc a b) := by
    convert _root_.eVariationOn.comp_eq_of_monotoneOn (t := univ) (fun t => X t ω)
      (Subtype.val : Icc a b → α) (fun _ _ _ _ h => h) using 1
    · rfl
    · congr 1
      exact (Subtype.coe_image_univ _).symm
  simpa only [he] using hm

end Measurable

/-- On an interval `[a, b]`, a real function of bounded variation differs from its mean by at
most its variation. -/
theorem BoundedVariationOn.abs_sub_inv_mul_integral_le {f : ℝ → ℝ} {a b y : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hab : a < b) (hy : y ∈ Icc a b) :
    |f y - (b - a)⁻¹ * ∫ t in a..b, f t| ≤ (eVariationOn f (Icc a b)).toReal := by
  have hba := sub_pos.2 hab
  have heq : f y - (b - a)⁻¹ * ∫ t in a..b, f t = (b - a)⁻¹ * ∫ t in a..b, (f y - f t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hf.intervalIntegrable (by rw [uIcc_of_le hab.le])), intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp
  -- Every value `f y - f t` with `t ∈ (a, b]` is bounded by the variation on `[a, b]`.
  have hint : ‖∫ t in a..b, (f y - f t)‖ ≤ (eVariationOn f (Icc a b)).toReal * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [uIoc_of_le hab.le] at ht
      rw [Real.norm_eq_abs, ← Real.dist_eq, dist_edist]
      exact ENNReal.toReal_mono hf (eVariationOn.edist_le f hy (Ioc_subset_Icc_self ht))
  rw [Real.norm_eq_abs, abs_of_pos hba] at hint
  rw [heq, abs_mul, abs_of_pos (inv_pos.2 hba), inv_mul_le_iff₀ hba]
  exact hint.trans_eq (mul_comm _ _)
