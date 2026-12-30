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
image of any fixed point under a Haar-random unitary matrix.

Uniqueness comes from the general theorem on transitive actions,
`MeasureTheory.eq_measure_univ_smul_map_smul_const`: an invariant measure equals its total mass
times the law of the orbit map of any point under Haar measure.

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

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, Theorem 8.36
  (invariant measures on homogeneous spaces).
* K. Życzkowski and H.-J. Sommers, *Induced measures in the space of mixed quantum states*,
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
theorem map_mk_uniformSphereMeasure :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))).map (mk n) = fubiniStudyMeasure n := by
  rw [fubiniStudyMeasure]

variable {n}

/-- The Fubini–Study measure is a probability measure. -/
instance isProbabilityMeasure_fubiniStudyMeasure :
    IsProbabilityMeasure (fubiniStudyMeasure n) := by
  rw [← map_mk_uniformSphereMeasure]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_mk n).aemeasurable).2 inferInstance

/-- **The Fubini–Study measure is unitarily invariant.** A unitary matrix acts on `ℂⁿ⁺¹` as a real
linear isometry, which preserves the uniform measure on the sphere, and the projection from the
sphere intertwines the two actions. -/
instance smulInvariantMeasure_fubiniStudyMeasure :
    SMulInvariantMeasure (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n)
      (fubiniStudyMeasure n) where
  measure_preimage_smul A s hs := by
    let f : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
      { (UnitaryGroup.toLinearIsometryEquiv A).toLinearEquiv.restrictScalars ℝ with
        norm_map' := (UnitaryGroup.toLinearIsometryEquiv A).norm_map }
    have hf : Measurable (Subtype.map f fun x hx ↦ by simpa using hx :
        sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
          sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
      f.continuous.measurable.subtype_map _
    have hA : (A • ·) ∘ mk n = mk n ∘ Subtype.map f fun x hx ↦ by simpa using hx :=
      funext fun x ↦ (smul_mk A x).trans (congrArg (mk n) (Subtype.ext
        (LinearIsometryEquiv.coe_smul_unitSphere _ x)))
    rw [← Measure.map_apply (measurable_const_smul A) hs, ← map_mk_uniformSphereMeasure,
      Measure.map_map (measurable_const_smul A) (measurable_mk n), hA,
      ← Measure.map_map (measurable_mk n) hf, f.map_uniformSphereMeasure]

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

end TauCeti.ComplexProjectiveSpace
