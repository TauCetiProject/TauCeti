/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.Variational.GaugeGenerator.Gauss
public import TauCeti.Geometry.Variational.GaugeGenerator.Trace
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Abel

/-!
# Differentiability with unrestricted endpoint data

The complete generator has a smooth Hamiltonian field on smooth data. The bare bulk
functional has directional derivatives along the same smooth paths, but these derivatives
can be represented by a continuous Hamiltonian field exactly when the parameter vanishes
at both endpoints.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap unitInterval
open scoped ContDiff

namespace TauCeti.GaugeGenerator

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] (B : L →L[ℝ] L →L[ℝ] L)
  {α dα q : C(ℝ, L)} {p dp : C(ℝ, StrongDual ℝ L)}

theorem contDiff_variation {n : WithTop ℕ∞}
    (hα : ContDiff ℝ n α) (hdα : ContDiff ℝ n dα) (hq : ContDiff ℝ n q) (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (variation B α dα (q.prodMk p)) := by
  have ha := B.contDiff.comp hα
  have h := ((ha.clm_apply hq).sub hdα).prodMk (hp.clm_comp ha).neg
  -- Identify the pair of smooth component functions with the bundled variation.
  convert h using 1
  funext x
  apply Prod.ext
  · exact variation_fst _ _ _ _ _
  · ext u
    exact variation_snd _ _ _ _ _ _

theorem variation_restrict :
    variation B (α.restrict I) (dα.restrict I) (onInterval q p) =
      (variation B α dα (q.prodMk p)).restrict I := by
  apply ContinuousMap.ext
  intro x
  apply Prod.ext
  · rw [ContinuousMap.restrict_apply, variation_fst, variation_fst, onInterval_apply]
    rfl
  · ext u
    rw [ContinuousMap.restrict_apply, variation_snd, variation_snd, onInterval_apply]
    rfl

private theorem onInterval_line (q v : C(ℝ, L)) (p w : C(ℝ, StrongDual ℝ L)) (t : ℝ) :
    onInterval (q + t • v) (p + t • w) = onInterval q p + t • onInterval v w := by
  apply ContinuousMap.ext
  intro x
  simp only [onInterval_apply, add_apply, smul_apply]
  rfl

variable (hα : ∀ x ∈ I, HasDerivAt α (dα x) x) (hp : ∀ x ∈ I, HasDerivAt p (dp x) x)

include hα hp

/-- Differentiate the bulk integral along a line of fields, keeping the endpoint trace. -/
theorem hasDerivAt_bulk (q v : C(ℝ, L)) (w dw : C(ℝ, StrongDual ℝ L))
    (hw : ∀ x ∈ I, HasDerivAt w (dw x) x) :
    HasDerivAt (fun t : ℝ ↦ bulk B α (q + t • v) (p + t • w) (dp + t • dw))
      (fieldSymplecticForm volume
        (variation B (α.restrict I) (dα.restrict I) (onInterval q p)) (onInterval v w) -
        surface (α.restrict I) (onInterval v w)) 0 := by
  let G := current B (α.restrict I) (dα.restrict I) volume
  let S := surface (α.restrict I)
  have he (t : ℝ) : bulk B α (q + t • v) (p + t • w) (dp + t • dw) =
      (G - ⇑S) (onInterval q p + t • onInterval v w) := by
    rw [← onInterval_line, Pi.sub_apply]
    apply eq_sub_of_add_eq
    exact bulk_add_surface _ _ _ _ _ _ hα (fun x hx ↦ (hp x hx).add ((hw x hx).const_smul t))
  simp_rw [he]
  have hG := hasFDerivAt_current B (α.restrict I) (dα.restrict I) volume (onInterval q p)
  have hS : HasFDerivAt S S (onInterval q p) := S.hasFDerivAt
  have h := HasFDerivAt.hasLineDerivAt (𝕜 := ℝ) (E := Phase I L) (F := ℝ)
    (hG.sub hS) (onInterval v w)
  simpa only [HasLineDerivAt, sub_apply, integralPairing_apply, fieldSymplecticForm_apply,
    strongDualCotangentSymplecticFormL_apply, strongDualCotangentSymplecticForm_apply, G, S]
    using! h

/-- Test every smooth velocity, including those that change the boundary momentum. -/
theorem bulk_representable_iff (q : C(ℝ, L)) :
    (∃ z : Phase I L, ∀ (v : C(ℝ, L)) (w dw : C(ℝ, StrongDual ℝ L)),
      ContDiff ℝ ∞ v → ContDiff ℝ ∞ w → (∀ x ∈ I, HasDerivAt w (dw x) x) →
        HasDerivAt (fun t : ℝ ↦ bulk B α (q + t • v) (p + t • w) (dp + t • dw))
          (fieldSymplecticForm volume z (onInterval v w)) 0) ↔ α 0 = 0 ∧ α 1 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    let X := variation B (α.restrict I) (dα.restrict I) (onInterval q p)
    apply endpoints_zero_of_representable (α := α.restrict I) (z := X - z)
    intro w hw
    let dw : C(ℝ, StrongDual ℝ L) := ⟨deriv w, hw.continuous_deriv (by simp)⟩
    have h : ∀ x ∈ I, HasDerivAt w (dw x) x :=
      fun x _ ↦ (hw.differentiable (by simp) x).hasDerivAt
    have eq := (hasDerivAt_bulk B hα hp q 0 w dw h).unique
      (hz 0 w dw contDiff_const hw h)
    -- Expose the bilinear map under the coercion to use linearity in its first slot.
    change _ = (fieldSymplecticForm volume).toBilinForm (X - z) (onInterval 0 w)
    rw [map_sub, LinearMap.sub_apply]
    exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp eq).symm)
  · rintro ⟨h₀, h₁⟩
    refine ⟨variation B (α.restrict I) (dα.restrict I) (onInterval q p), ?_⟩
    intro v w dw _ _ hw
    apply (hasDerivAt_bulk B hα hp q v w dw hw).congr_deriv
    have ha : α.restrict I 0 = 0 := h₀
    have hb : α.restrict I 1 = 0 := h₁
    simp [surface_apply, ha, hb]

end TauCeti.GaugeGenerator
