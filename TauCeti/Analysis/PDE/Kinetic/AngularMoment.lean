/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Angular moments of a Boltzmann collision kernel

In the σ-representation, a collision kernel depends on the relative speed and on the cosine
of the deflection angle. Integrating over outgoing directions gives the angular mass used
in Grad's cutoff. Weighting by the squared sine of the half-angle suppresses grazing
collisions and gives the moment used in the non-cutoff weak formulation.

Both integrals depend on the incoming direction only through its norm. Reflection transports
one integral to the other even for an infinite mass or a nonmeasurable kernel.
-/

public section

namespace TauCeti

open MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

/-- Angular mass of a collision kernel at relative speed `r` and incoming direction `e`.
Grad's cutoff requires finiteness at every speed for unit `e`. -/
noncomputable def collisionAngularMass (B : ℝ → ℝ → ℝ≥0∞) (r : ℝ) (e : E) : ℝ≥0∞ :=
  ∫⁻ σ : sphere (0 : E) 1, B r ⟪e, (σ : E)⟫ ∂volume.toSphere

/-- The angular moment weighted by `sin²(θ/2) = (1 - cos θ)/2` for unit `e`. -/
noncomputable def halfAngleMoment (B : ℝ → ℝ → ℝ≥0∞) (r : ℝ) (e : E) : ℝ≥0∞ :=
  collisionAngularMass (fun s c ↦ B s c * ENNReal.ofReal ((1 - c) / 2)) r e

variable (B : ℝ → ℝ → ℝ≥0∞) (r : ℝ) {e e' : E}

/-- On the unit ball the half-angle weight is at most one. In particular Grad's cutoff
implies finiteness of the half-angle moment. -/
theorem halfAngleMoment_le_collisionAngularMass (he : ‖e‖ ≤ 1) :
    halfAngleMoment B r e ≤ collisionAngularMass B r e := by
  refine lintegral_mono fun σ ↦ mul_le_of_le_one_right (by positivity) ?_
  have hσ : ‖(σ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp σ.property
  have h := abs_real_inner_le_norm e (σ : E)
  rw [hσ, mul_one] at h
  exact ENNReal.ofReal_le_one.mpr (by linarith [(abs_le.mp (h.trans he)).1])

variable [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Equal-length incoming directions give the same angular mass. -/
theorem collisionAngularMass_congr (h : ‖e‖ = ‖e'‖) :
    collisionAngularMass B r e = collisionAngularMass B r e' := by
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (e - e'))ᗮ.reflection
  have hR : R e = e' := Submodule.reflection_sub h
  refine Eq.trans ?_ ((R.measurePreserving_toSphere volume).lintegral_comp_emb
    (R.toHomeomorph.measurableEmbedding.subtype_map isClosed_sphere.measurableSet _)
    (fun σ ↦ B r ⟪e', (σ : E)⟫))
  refine lintegral_congr fun σ ↦ ?_
  change B r ⟪e, (σ : E)⟫ = B r ⟪e', R (σ : E)⟫
  rw [← hR, R.inner_map_map]

/-- Equal-length incoming directions give the same half-angle moment. -/
theorem halfAngleMoment_congr (h : ‖e‖ = ‖e'‖) :
    halfAngleMoment B r e = halfAngleMoment B r e' :=
  collisionAngularMass_congr _ _ h

end TauCeti
