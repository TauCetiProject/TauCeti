/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.ComplexProjectiveSpace.Measurable
public import TauCeti.Topology.ComplexProjectiveSpace.ProjectiveUnitary

/-!
# The Fubini–Study measure

The **Fubini–Study measure** on complex projective space `CPⁿ` is the law of the complex line
through a uniformly random unit vector of `ℂⁿ⁺¹`: the image of the uniform measure on the sphere
`S²ⁿ⁺¹` under the projection `S²ⁿ⁺¹ → CPⁿ`. This file shows that it is invariant under the unitary
group `U(n + 1)`, that it is the only invariant probability measure, and that it is the law of the
image of any fixed point under a Haar-random unitary matrix. It is also the law of the line of any
random vector of `ℂⁿ⁺¹` whose law is unitarily invariant and does not charge the origin.

Uniqueness comes from the general theorem on transitive actions,
`MeasureTheory.eq_measure_univ_smul_map_smul_const`: an s-finite invariant measure equals its total
mass times the law of the orbit map of any point under the Haar probability measure.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.fubiniStudyMeasure`: the Fubini–Study probability measure.

## Main results

* `TauCeti.ComplexProjectiveSpace.smulInvariantMeasure_fubiniStudyMeasure`: it is invariant under
  `U(n + 1)`, in particular under permutation matrices and diagonal unitary matrices, and
  `smulInvariantMeasure_projectiveUnitaryGroup_fubiniStudyMeasure` under `PU(n + 1)`.
* `TauCeti.ComplexProjectiveSpace.map_haarProb_smul_eq_fubiniStudyMeasure`: a Haar-random unitary
  matrix carries any fixed point to a point with law the Fubini–Study measure.
* `TauCeti.ComplexProjectiveSpace.eq_measure_univ_smul_fubiniStudyMeasure`: every s-finite
  invariant measure is its total mass times the Fubini–Study measure.
* `TauCeti.ComplexProjectiveSpace.eq_fubiniStudyMeasure`: the Fubini–Study measure is the only
  invariant probability measure.
* `TauCeti.ComplexProjectiveSpace.map_ofVector_eq_measure_univ_smul_fubiniStudyMeasure`: the ray
  map carries an s-finite unitarily invariant measure that does not charge the origin to its total
  mass times the Fubini–Study measure.
* `TauCeti.ComplexProjectiveSpace.map_ofVector_eq_fubiniStudyMeasure`: the line of a unitarily
  invariant random vector.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, Theorem 8.36
  (invariant measures on homogeneous spaces).
* K. Zyczkowski and H.-J. Sommers, *Induced measures in the space of mixed quantum states*,
  J. Phys. A 34 (2001), 7111–7125, §§I and II.A (random pure states).
-/

public section

noncomputable section

open MeasureTheory Metric Set Matrix TauCeti.Probability

namespace TauCeti.ComplexProjectiveSpace

variable (n : ℕ)

/-- The **Fubini–Study measure** on `CPⁿ`: the law of the complex line through a uniformly random
unit vector of `ℂⁿ⁺¹`. -/
def fubiniStudyMeasure : Measure (ComplexProjectiveSpace n) :=
  (uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))).map (mk n)

/-- The projection from the sphere carries the uniform measure to the Fubini–Study measure. -/
@[simp]
theorem map_mk_uniformSphereMeasure :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))).map (mk n) = fubiniStudyMeasure n := by
  rw [fubiniStudyMeasure]

variable {n}

/-- The Fubini–Study measure is a probability measure. -/
instance isProbabilityMeasure_fubiniStudyMeasure :
    IsProbabilityMeasure (fubiniStudyMeasure n) := by
  rw [← map_mk_uniformSphereMeasure]
  infer_instance

/-- **The Fubini–Study measure is unitarily invariant**: the action of `U(n + 1)` on `CPⁿ`
preserves it. -/
instance smulInvariantMeasure_fubiniStudyMeasure :
    SMulInvariantMeasure (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n)
      (fubiniStudyMeasure n) := by
  -- The uniform measure on the sphere is invariant: a unitary matrix `A` acts on the sphere as a
  -- real linear isometry `f`.
  have : SMulInvariantMeasure (unitaryGroup (Fin (n + 1)) ℂ)
      (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (uniformSphereMeasure _) := by
    refine ⟨fun A s hs ↦ ?_⟩
    let f : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
      { (UnitaryGroup.toLinearIsometryEquiv A).toLinearEquiv.restrictScalars ℝ with
        norm_map' := (UnitaryGroup.toLinearIsometryEquiv A).norm_map }
    -- Restricting the scalars from `ℂ` to `ℝ` keeps the underlying function.
    have hf (v) : f v = UnitaryGroup.toLinearIsometryEquiv A v := rfl
    have hA : (A • · : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → _) =
        Subtype.map f fun x hx ↦ by simpa using hx :=
      funext fun x ↦ Subtype.ext <| by
        rw [UnitaryGroup.smul_unitSphere_def, LinearIsometryEquiv.coe_smul_unitSphere,
          Subtype.map_coe, hf]
    rw [hA, ← Measure.map_apply (f.continuous.measurable.subtype_map _) hs,
      f.map_uniformSphereMeasure]
  -- The projection intertwines the actions on the sphere and on `CPⁿ`, so the image measure is
  -- invariant too.
  rw [← map_mk_uniformSphereMeasure]
  exact smulInvariantMeasure_map _ (mk n)
    (fun A x ↦ by rw [UnitaryGroup.smul_unitSphere_def, smul_mk]) (measurable_mk n)

/-- The Fubini–Study measure is invariant under the projective unitary group `PU(n + 1)`. -/
instance smulInvariantMeasure_projectiveUnitaryGroup_fubiniStudyMeasure :
    SMulInvariantMeasure (ProjectiveUnitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n)
      (fubiniStudyMeasure n) where
  measure_preimage_smul g s hs := by
    induction g using QuotientGroup.induction_on with
    | H A =>
      simp only [mk_smul_projectiveUnitaryGroup]
      exact SMulInvariantMeasure.measure_preimage_smul A hs

/-- **A Haar-random unitary matrix carries any fixed point of `CPⁿ` to a Fubini–Study random
point.** For the base point `[e₀]`, this is the law of the line of the first column of a Haar-random
unitary matrix. -/
@[simp]
theorem map_haarProb_smul_eq_fubiniStudyMeasure (p : ComplexProjectiveSpace n) :
    (haarProb (unitaryGroup (Fin (n + 1)) ℂ)).map (· • p) = fubiniStudyMeasure n := by
  have h := eq_measure_univ_smul_map_smul_const (haarProb (unitaryGroup (Fin (n + 1)) ℂ))
    (fubiniStudyMeasure n) p
  rwa [measure_univ, one_smul, eq_comm] at h

/-- **Uniqueness of the Fubini–Study measure, up to mass.** Every s-finite measure on `CPⁿ`
invariant under the unitary group is its total mass times the Fubini–Study measure. -/
theorem eq_measure_univ_smul_fubiniStudyMeasure (ν : Measure (ComplexProjectiveSpace n))
    [SFinite ν] [SMulInvariantMeasure (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n) ν] :
    ν = ν univ • fubiniStudyMeasure n := by
  rw [← map_haarProb_smul_eq_fubiniStudyMeasure (basePoint n)]
  exact eq_measure_univ_smul_map_smul_const _ ν _

/-- **Uniqueness of the Fubini–Study measure.** It is the only probability measure on `CPⁿ`
invariant under the unitary group. -/
theorem eq_fubiniStudyMeasure (ν : Measure (ComplexProjectiveSpace n)) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n) ν] :
    ν = fubiniStudyMeasure n := by
  simpa using eq_measure_univ_smul_fubiniStudyMeasure ν

/-- **The ray map carries a unitarily invariant measure to a multiple of the Fubini–Study
measure**, provided the measure is s-finite and does not charge the origin. The multiple is its
total mass. -/
theorem map_ofVector_eq_measure_univ_smul_fubiniStudyMeasure
    (μ : Measure (EuclideanSpace ℂ (Fin (n + 1)))) [SFinite μ] (h0 : μ {0} = 0)
    (hμ : ∀ A : unitaryGroup (Fin (n + 1)) ℂ, μ.map (UnitaryGroup.toLinearIsometryEquiv A) = μ) :
    μ.map (ofVector n) = μ univ • fubiniStudyMeasure n := by
  -- The image measure is invariant, because the ray map is equivariant off the origin.
  have : SMulInvariantMeasure (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n)
      (μ.map (ofVector n)) := by
    refine ⟨fun A s hs ↦ ?_⟩
    have hA : Measurable (UnitaryGroup.toLinearIsometryEquiv A) :=
      (UnitaryGroup.toLinearIsometryEquiv A).continuous.measurable
    have hne : ∀ᵐ v ∂μ, v ≠ 0 := compl_mem_ae_iff.2 h0
    have hae : (A • ·) ∘ ofVector n =ᵐ[μ] ofVector n ∘ UnitaryGroup.toLinearIsometryEquiv A :=
      hne.mono fun v hv ↦ (ofVector_toLinearIsometryEquiv A hv).symm
    rw [← Measure.map_apply (measurable_const_smul A) hs,
      Measure.map_map (measurable_const_smul A) (measurable_ofVector n), Measure.map_congr hae,
      ← Measure.map_map (measurable_ofVector n) hA, hμ]
  -- Its total mass is that of `μ`, so uniqueness applies.
  have h := eq_measure_univ_smul_fubiniStudyMeasure (μ.map (ofVector n))
  rwa [Measure.map_apply (measurable_ofVector n) MeasurableSet.univ, preimage_univ] at h

/-- **The line of a unitarily invariant random vector has law the Fubini–Study measure**, provided
the vector is nonzero almost surely. -/
theorem map_ofVector_eq_fubiniStudyMeasure (μ : Measure (EuclideanSpace ℂ (Fin (n + 1))))
    [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (hμ : ∀ A : unitaryGroup (Fin (n + 1)) ℂ, μ.map (UnitaryGroup.toLinearIsometryEquiv A) = μ) :
    μ.map (ofVector n) = fubiniStudyMeasure n := by
  simpa using map_ofVector_eq_measure_univ_smul_fubiniStudyMeasure μ h0 hμ

end TauCeti.ComplexProjectiveSpace
