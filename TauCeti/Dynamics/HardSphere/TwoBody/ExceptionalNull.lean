/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Differential
import TauCeti.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.MeasureTheory.Measure.Haar.Submersion

/-!
# Null exceptional sets for the Euclidean two-body map

For nonzero radius, grazing states with nonzero relative velocity are null for any additive Haar
measure on the phase space of a finite-dimensional real inner product space. In positive
dimension the zero-velocity states are null as well, so the full zero-discriminant set is null.
Free contact at a prescribed time is also Haar-null in any finite-dimensional real normed
position space, since it is the inverse image of a null sphere by a surjective linear map.

These two exceptional sets can be discarded when separating the two-body map into its free
and colliding branches for measure preservation.
-/

public section

open Set ContinuousLinearMap TauCeti.HardSphere
open scoped InnerProductSpace

namespace MeasureTheory.Measure

section Grazing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure (E × E)) [μ.IsAddHaarMeasure]

/-- Grazing states with nonzero relative velocity are null for every additive Haar measure on
phase space at nonzero collision radius. This version also covers zero-dimensional position
spaces. -/
theorem addHaar_grazing_nonzeroVelocity_eq_zero {ε : ℝ} (hε : ε ≠ 0) :
    μ {p : E × E | p.snd ≠ 0 ∧ collisionDiscriminant ε p.fst p.snd = 0} = 0 := by
  let D (z : E × E) := collisionDiscriminant ε z.fst z.snd
  have hs : volume ({0} : Set ℝ) = 0 := measure_singleton _
  have h := TauCeti.addHaar_preimage_inter_eq_zero_of_surjective_fderiv
    μ (A := {p : E × E | p.snd ≠ 0 ∧ D p = 0}) (θ := D)
    (fun _ _ ↦ (contDiff_collisionDiscriminant ε).contDiffAt)
    (fun _ hp ↦ surjective_fderiv_collisionDiscriminant_of_grazing hε hp.left hp.right) hs
  have he : D ⁻¹' ({0} : Set ℝ) ∩ {p | p.snd ≠ 0 ∧ D p = 0} =
      {p | p.snd ≠ 0 ∧ D p = 0} :=
    inter_eq_right.mpr (fun _ hp ↦ hp.right)
  rw [he] at h
  exact h

/-- The zero-discriminant set is null for every additive Haar measure on phase space in
positive dimension at nonzero collision radius. -/
theorem addHaar_grazing_eq_zero [Nontrivial E] {ε : ℝ} (hε : ε ≠ 0) :
    μ {p : E × E | collisionDiscriminant ε p.fst p.snd = 0} = 0 := by
  have hzero : μ {p : E × E | p.snd ≠ 0}ᶜ = 0 := by
    rw [compl_ofPred]
    simp only [not_not]
    exact ((LinearMap.snd ℝ E E).quasiMeasurePreserving_of_surjective LinearMap.snd_surjective
      μ addHaar).preimage_null (measure_singleton (0 : E))
  rw [← measure_inter_conull hzero]
  refine measure_mono_null ?_ (μ.addHaar_grazing_nonzeroVelocity_eq_zero hε)
  exact fun _ hp ↦ ⟨hp.2, hp.1⟩

end Grazing

section FixedTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure (E × E)) [μ.IsAddHaarMeasure]

/-- Free trajectories at distance exactly the nonzero radius at one fixed time form a null set
for every additive Haar measure on phase space. -/
theorem addHaar_freeContact_atTime_eq_zero {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    μ {p : E × E | ‖p.fst + s • p.snd‖ = ε} = 0 := by
  let L : (E × E) →L[ℝ] E :=
    (ContinuousLinearMap.id ℝ E).coprod (s • ContinuousLinearMap.id ℝ E)
  have hL : Function.Surjective L := fun x ↦ ⟨(x, 0), by simp [L]⟩
  have h := (L.toLinearMap.quasiMeasurePreserving_of_surjective hL μ addHaar).preimage_null
    (Measure.addHaar_sphere_of_ne_zero (addHaar : Measure E) 0 hε)
  have he : {p : E × E | ‖p.fst + s • p.snd‖ = ε} = L ⁻¹' Metric.sphere (0 : E) ε := by
    ext p
    simp [L]
  rw [he]
  exact h

end FixedTime

end MeasureTheory.Measure
