/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomClosedSet.BooleanModel.Capacity
public import TauCeti.Probability.RandomClosedSet.Invariance

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Stationarity and isotropy of the Boolean model

The closed union set of a Boolean model in `ℝ^d` is a stationary random closed set. It is isotropic
when its grain law is isotropic, that is, invariant under every linear isometry of `ℝ^d`.

Both follow from the invariance of the capacity functional
`T(C) = 1 − exp(−γ ∫ λ_d(K − C) dQ)`: replacing `C` by `C + x` translates `K − C`, and replacing `C`
by `f '' C` for a linear isometry `f` amounts to replacing the grain `K` by `f⁻¹ '' K`.

## Main definitions

* `TauCeti.IsIsotropicGrainLaw Q`: the grain law `Q` is invariant under linear isometries.

## Main results

* `TauCeti.isIsotropicGrainLaw_of_ae_map_eq`: a law of grains that are almost surely fixed by every
  linear isometry, such as balls about the origin with random radii, is isotropic.
* `TauCeti.IsBooleanModel.isStationary`: the Boolean model is stationary.
* `TauCeti.IsBooleanModel.isIsotropic`: a Boolean model with an isotropic grain law is isotropic.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7, Cambridge
  University Press, 2018, Proposition 17.6, p. 182.
* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 2.4.5,
  p. 41.
-/

public section

open MeasureTheory Set TopologicalSpace TauCeti.RandomClosedSet
open scoped Pointwise

attribute [local instance] TauCeti.compactsMeasurableSpace TauCeti.fellMeasurableSpace

namespace TauCeti

section GrainLaw

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {Q : Measure (NonemptyCompacts E)}

/-- A grain law `Q` on the nonempty compact sets is **isotropic** when it is invariant under every
linear isometry of the space. -/
def IsIsotropicGrainLaw (Q : Measure (NonemptyCompacts E)) : Prop :=
  ∀ f : E ≃ₗᵢ[ℝ] E, Q.map (fun K ↦ K.map f f.continuous) = Q

theorem isIsotropicGrainLaw_iff :
    IsIsotropicGrainLaw Q ↔ ∀ f : E ≃ₗᵢ[ℝ] E, Q.map (fun K ↦ K.map f f.continuous) = Q :=
  Iff.rfl

/-- A law of grains that are almost surely fixed by every linear isometry is isotropic. -/
theorem isIsotropicGrainLaw_of_ae_map_eq
    (h : ∀ f : E ≃ₗᵢ[ℝ] E, ∀ᵐ K ∂Q, K.map f f.continuous = K) : IsIsotropicGrainLaw Q :=
  fun f ↦ (Measure.map_congr (h f)).trans Measure.map_id

end GrainLaw

namespace IsBooleanModel

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Ω → ℕ∞} {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ}
  {Q : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}

/-- **The Boolean model is stationary**: the law of its closed union set is translation
invariant. -/
theorem isStationary (h : IsBooleanModel P κ X G γ Q) : IsStationary P (booleanClosed κ X G) := by
  refine (isStationary_iff_capacity h.measurable_booleanClosed.aemeasurable).2 fun x C hC ↦ ?_
  rw [h.capacity_eq hC, h.capacity_eq (hC.image (continuous_add_const x))]
  -- `K - (C + x)` is a translate of `K - C`.
  have hvol (K : NonemptyCompacts (EuclideanSpace ℝ (Fin d))) :
      volume ((K : Set (EuclideanSpace ℝ (Fin d))) - (· + x) '' C) =
        volume ((K : Set (EuclideanSpace ℝ (Fin d))) - C) := by
    rw [← Set.add_singleton, sub_add_eq_sub_sub, Set.sub_singleton, Set.image_sub_right,
      measure_preimage_add_right]
  simp_rw [hvol]

/-- **A Boolean model with an isotropic grain law is isotropic**: the law of its closed union set
is invariant under linear isometries. -/
theorem isIsotropic (h : IsBooleanModel P κ X G γ Q) (hQ : IsIsotropicGrainLaw Q) :
    IsIsotropic P (booleanClosed κ X G) := by
  refine (isIsotropic_iff_capacity h.measurable_booleanClosed.aemeasurable).2 fun f C hC ↦ ?_
  have hfC : IsCompact (f '' C) := hC.image f.continuous
  have : BorelSpace (NonemptyCompacts (EuclideanSpace ℝ (Fin d))) := borelSpace_nonemptyCompacts _
  have hmeas : Measurable fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
      K.map f f.continuous := (f.continuous.nonemptyCompacts_map).measurable
  rw [h.capacity_eq hC, h.capacity_eq hfC]
  -- Substitute `f '' K` for the grain `K`; then `f '' K - f '' C = f '' (K - C)`.
  nth_rw 1 [← hQ f]
  rw [lintegral_map (Measure.measurable_measure_coe_sub volume
    (measurableSet_setOf_vadd_inter_nonempty hfC.isClosed)) hmeas]
  have hvol (S : Set (EuclideanSpace ℝ (Fin d))) : volume (f '' S) = volume S :=
    f.toAffineIsometryEquiv.addHaar_image volume S
  simp_rw [NonemptyCompacts.coe_map, ← Set.image_sub, hvol]

end IsBooleanModel

end TauCeti
