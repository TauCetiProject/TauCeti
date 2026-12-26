/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.Variational.GaugeGenerator.Trace
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Differentiability with unrestricted endpoint data

The complete generator has a smooth Hamiltonian field on smooth data. The bare bulk
functional has directional derivatives along the same smooth paths, but these derivatives
can be represented by a continuous Hamiltonian field exactly when the parameter vanishes
at both endpoints. The background momentum and its derivative slot may be chosen
independently. Only the velocity needs a compatible derivative. For the surface-term
method, see the reference in `GaugeGenerator.Interval`.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap unitInterval
open scoped ContDiff

namespace TauCeti.GaugeGenerator

open CotangentField

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] (B : L →L[ℝ] L →L[ℝ] L)
  {α dα q : C(ℝ, L)} {p dp : C(ℝ, StrongDual ℝ L)}

private theorem correction_add_smul (p dp w dw : C(ℝ, StrongDual ℝ L)) (t : ℝ) :
    (∫ x in (0 : ℝ)..1, (dp + t • dw) x (α x) + (p + t • w) x (dα x)) =
      (∫ x in (0 : ℝ)..1, dp x (α x) + p x (dα x)) +
        t * ∫ x in (0 : ℝ)..1, dw x (α x) + w x (dα x) := by
  have h₁ : Continuous fun x ↦ dp x (α x) + p x (dα x) :=
    (dp.continuous.clm_apply α.continuous).add (p.continuous.clm_apply dα.continuous)
  have h₂ : Continuous fun x ↦ t * (dw x (α x) + w x (dα x)) :=
    continuous_const.mul
      ((dw.continuous.clm_apply α.continuous).add (w.continuous.clm_apply dα.continuous))
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [add_apply, smul_apply, smul_eq_mul, mul_add]
  exact add_add_add_comm _ _ _ _

variable (hα : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt α (dα x) x)

include hα

/-- Differentiate the bulk integral along a line of fields, keeping the endpoint trace. -/
theorem hasDerivAt_bulk (q v : C(ℝ, L)) (w dw : C(ℝ, StrongDual ℝ L))
    (hw : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w (dw x) x) :
    HasDerivAt (fun t : ℝ ↦ bulk B α (q + t • v) (p + t • w) (dp + t • dw))
      (fieldSymplecticForm volume
        (variation B (α.restrict I) (dα.restrict I) (onInterval q p)) (onInterval v w) -
        surface (α.restrict I) (onInterval v w)) 0 := by
  let G := gaugeGenerator B (α.restrict I) (dα.restrict I) volume
  let c := ∫ x in (0 : ℝ)..1, dp x (α x) + p x (dα x)
  let d := ∫ x in (0 : ℝ)..1, dw x (α x) + w x (dα x)
  have hd : d = -surface (α.restrict I) (onInterval v w) := by
    refine (bulk_sub_gaugeGenerator B α dα v w dw).symm.trans ?_
    rw [← bulk_add_surface B α dα v w dw hα hw, ← sub_sub, sub_self, zero_sub]
  have he (t : ℝ) : bulk B α (q + t • v) (p + t • w) (dp + t • dw) =
      G (onInterval q p + t • onInterval v w) + (c + t * d) := by
    rw [sub_eq_iff_eq_add'.mp (bulk_sub_gaugeGenerator B α dα _ _ _),
      onInterval_add, onInterval_smul, correction_add_smul]
  simp_rw [he]
  have hG := HasFDerivAt.hasLineDerivAt (𝕜 := ℝ) (E := Phase I L) (F := ℝ)
    (hasFDerivAt_gaugeGenerator B (α.restrict I) (dα.restrict I) volume (onInterval q p))
    (onInterval v w)
  have hr : HasDerivAt (fun t : ℝ ↦ c + t * d) d 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add c
  unfold HasLineDerivAt at hG
  rw [hd] at hr
  simpa only [sub_eq_add_neg, integralPairing_apply, fieldSymplecticForm_apply,
    strongDualCotangentSymplecticFormL_apply, strongDualCotangentSymplecticForm_apply, G, hd]
    using! hG.add hr

/-- The bulk derivative is represented by a continuous phase field on all smooth
variations if and only if the parameter vanishes at both endpoints. -/
theorem bulk_representable_iff (q : C(ℝ, L)) :
    (∃ z : Phase I L, ∀ (v : C(ℝ, L)) (w dw : C(ℝ, StrongDual ℝ L)),
      ContDiff ℝ ∞ v → ContDiff ℝ ∞ w → (∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w (dw x) x) →
        HasDerivAt (fun t : ℝ ↦ bulk B α (q + t • v) (p + t • w) (dp + t • dw))
          (fieldSymplecticForm volume z (onInterval v w)) 0) ↔ α 0 = 0 ∧ α 1 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    let X := variation B (α.restrict I) (dα.restrict I) (onInterval q p)
    apply endpoints_eq_zero_of_surface_representable (α := α.restrict I) (z := X - z)
    intro w hw
    let dw : C(ℝ, StrongDual ℝ L) := ⟨deriv w, hw.continuous_deriv (by simp)⟩
    have h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w (dw x) x :=
      fun x _ ↦ (hw.differentiable (by simp) x).hasDerivAt
    have eq := (hasDerivAt_bulk (p := p) (dp := dp) B hα q 0 w dw h).unique
      (hz 0 w dw contDiff_const hw h)
    -- Expose the bilinear map under the coercion to use linearity in its first slot.
    change _ = (fieldSymplecticForm volume).toBilinForm (X - z) (onInterval 0 w)
    rw [map_sub, LinearMap.sub_apply]
    exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp eq).symm)
  · rintro ⟨h₀, h₁⟩
    refine ⟨variation B (α.restrict I) (dα.restrict I) (onInterval q p), ?_⟩
    intro v w dw _ _ hw
    apply (hasDerivAt_bulk (p := p) (dp := dp) B hα q v w dw hw).congr_deriv
    simp [ContinuousMap.restrict_apply, Set.Icc.coe_zero, Set.Icc.coe_one, h₀, h₁]

end TauCeti.GaugeGenerator
