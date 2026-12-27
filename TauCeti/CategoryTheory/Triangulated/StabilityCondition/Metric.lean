/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.CategoryTheory.Triangulated.Slicing.Metric
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.SupportProperty

/-!
# Bridgeland's generalised metric on stability conditions

Let `C` be an essentially small pretriangulated category and `v : K₀(C) →+ Λ` a class map, for
`[AddZero Λ]`. The distance between two pre-stability conditions `σ` and `τ` with respect to `v` is
the supremum, over the nonzero objects `E` of `C`, of the largest of

`|φ⁻_σ(E) - φ⁻_τ(E)|`, `|φ⁺_σ(E) - φ⁺_τ(E)|` and `|log (m_τ(E) / m_σ(E))|`,

where `m_σ(E)` is the mass `σ.mass E` (Bridgeland, Proposition 8.1). It is `∞` when these numbers
are unbounded. It is the larger of the distance between the slicings and the supremum of the
distances between the logarithms of the masses, and it is an extended pseudometric.

At distance `0` the slicings agree and so do the central charges `Z(v[E])` of all objects, but the
values of `Z` outside the image of `v` need not agree. Let `Λ` be an additive commutative group.
When the image of `v` spans `ℝ ⊗[ℤ] Λ`, that is, when the real extension of `v` is surjective, for
instance for `v` surjective, `Z` is determined by its values on the image, and the distance is an
extended metric. It need not be one without this hypothesis: for `Λ = ℤ × ℤ` and a class map with
image `ℤ × 0`, the value of `Z` at `(0, 1)` does not enter the distance.

The distance is an instance of `EDist`. The extended (pseudo)metric spaces that it gives are
definitions and not instances, since the topology on the space of stability conditions from which
the deformation theory starts is the coarsest one for which the central charge and the slicing are
continuous (Bayer, §2), and the two topologies can differ when the image of `v` does not span
`ℝ ⊗[ℤ] Λ`.

## Main definitions

* `TauCeti.PreStabilityCondition.instEDist`, `TauCeti.StabilityCondition.instEDist`: Bridgeland's
  generalised distance.
* `TauCeti.PreStabilityCondition.pseudoEMetricSpace`,
  `TauCeti.StabilityCondition.pseudoEMetricSpace`: the extended pseudometric.
* `TauCeti.PreStabilityCondition.emetricSpace`, `TauCeti.StabilityCondition.emetricSpace`: the
  extended metric, when the image of `v` spans `ℝ ⊗[ℤ] Λ`.

## Main results

* `TauCeti.PreStabilityCondition.edist_def`: Bridgeland's formula.
* `TauCeti.PreStabilityCondition.edist_eq_max`: the distance in terms of the distance between the
  slicings and of the masses.
* `TauCeti.PreStabilityCondition.edist_le_coe_iff`: the distance is at most `ε` exactly when the
  slicings are within `ε` and the masses of each object are within a factor `exp ε`.
* `TauCeti.PreStabilityCondition.edist_eq_zero_iff`,
  `TauCeti.StabilityCondition.edist_eq_zero_iff`: the distance is `0` exactly when the slicings
  agree and the central charges agree on the image of `v`.
* `TauCeti.PreStabilityCondition.edist_eq_zero_iff_eq`,
  `TauCeti.StabilityCondition.edist_eq_zero_iff_eq`: when the image of `v` spans `ℝ ⊗[ℤ] Λ`, the
  distance separates the points.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Proposition 8.1.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), §2.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, folder `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Metric/Distance/`
  (MIT licence), for stability conditions, with masses in `ℝ≥0∞`. In `Basic.lean`, `stabilityDist`
  and `stabilityDist_triangle` are the counterparts of `TauCeti.StabilityCondition.instEDist` and
  `TauCeti.StabilityCondition.pseudoEMetricSpace`, and `slicingDist_le_stabilityDist` and
  `massDist_le_stabilityDist` those of `TauCeti.PreStabilityCondition.edist_slicing_le_edist` and
  `TauCeti.PreStabilityCondition.edist_log_mass_le_edist`. In `Separation.lean`,
  `stabilityDist_eq_zero_iff`, for `v` surjective, is that of
  `TauCeti.StabilityCondition.edist_eq_zero_iff_eq`. In `Topology.lean`,
  `stabilityMass_toReal_lt_exp_mul_of_stabilityDist` is that of one direction of
  `TauCeti.PreStabilityCondition.edist_le_coe_iff`.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated
open scoped NNReal TensorProduct

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

namespace PreStabilityCondition

section AddZero

variable {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ} (σ τ : PreStabilityCondition v)

/-- Bridgeland's generalised distance between pre-stability conditions (Bridgeland,
Proposition 8.1): the supremum, over the nonzero objects `E`, of the largest of
`|φ⁻_σ(E) - φ⁻_τ(E)|`, `|φ⁺_σ(E) - φ⁺_τ(E)|` and `|log (m_τ(E) / m_σ(E))|`, for `m` the mass. -/
@[no_expose]
noncomputable instance instEDist : EDist (PreStabilityCondition v) where
  edist σ τ := ⨆ (E : C) (_ : ¬ IsZero E), ENNReal.ofReal
    (max (max |σ.slicing.phiMinus E - τ.slicing.phiMinus E|
      |σ.slicing.phiPlus E - τ.slicing.phiPlus E|) |Real.log (τ.mass E / σ.mass E)|)

/-- **Bridgeland's generalised distance** (Bridgeland, Proposition 8.1), as a supremum over the
nonzero objects. -/
theorem edist_def : edist σ τ = ⨆ (E : C) (_ : ¬ IsZero E), ENNReal.ofReal
    (max (max |σ.slicing.phiMinus E - τ.slicing.phiMinus E|
      |σ.slicing.phiPlus E - τ.slicing.phiPlus E|) |Real.log (τ.mass E / σ.mass E)|) :=
  -- The instance above is this supremum. `(rfl)` rather than `rfl`: the instance is
  -- `@[no_expose]`, and this lemma is the supported interface instead.
  (rfl)

/-- The distance is the larger of the distance between the slicings and the supremum of the
distances between the logarithms of the masses. A zero object contributes `0`. -/
theorem edist_eq_max : edist σ τ = max (edist σ.slicing τ.slicing)
    (⨆ E : C, edist (Real.log (σ.mass E)) (Real.log (τ.mass E))) := by
  rw [edist_def, Slicing.edist_eq_iSup, ← iSup_sup_eq]
  refine iSup_congr fun E ↦ ?_
  by_cases hE : IsZero E
  · simp [hE]
  rw [Real.log_div (τ.mass_pos_iff.2 hE).ne' (σ.mass_pos_iff.2 hE).ne', max_comm |_ - _|]
  simp [hE, ENNReal.ofReal_max, edist_dist, Real.dist_eq, abs_sub_comm (Real.log (τ.mass E))]

/-- The distance between the slicings is at most the distance. -/
theorem edist_slicing_le_edist : edist σ.slicing τ.slicing ≤ edist σ τ := by
  rw [edist_eq_max]
  exact le_max_left _ _

/-- The distance between the logarithms of the masses of one object is at most the distance. -/
theorem edist_log_mass_le_edist (E : C) :
    edist (Real.log (σ.mass E)) (Real.log (τ.mass E)) ≤ edist σ τ := by
  rw [edist_eq_max]
  exact le_max_of_le_right (le_iSup_of_le E le_rfl)

/-- The distance is at most `ε` exactly when the slicings are within `ε` of each other and, for
every object, each of its two masses is at most `exp ε` times the other. -/
theorem edist_le_coe_iff {ε : ℝ≥0} : edist σ τ ≤ ε ↔ edist σ.slicing τ.slicing ≤ ε ∧
    ∀ E : C, σ.mass E ≤ Real.exp ε * τ.mass E ∧ τ.mass E ≤ Real.exp ε * σ.mass E := by
  rw [edist_eq_max, max_le_iff, iSup_le_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun E ↦ ?_
  by_cases hE : IsZero E
  · simp [hE]
  have hσ := σ.mass_pos_iff.2 hE
  have hτ := τ.mass_pos_iff.2 hE
  simp [edist_le_coe, ← NNReal.coe_le_coe, Real.dist_eq, abs_sub_le_iff, Real.log_le_iff_le_exp,
    Real.exp_add, Real.exp_log, hσ, hτ]

/-- The extended pseudometric space of pre-stability conditions under Bridgeland's generalised
distance. It is not an instance, since its topology can differ from the coarsest one for which the
central charge and the slicing are continuous. -/
noncomputable abbrev pseudoEMetricSpace : PseudoEMetricSpace (PreStabilityCondition v) where
  edist_self σ := by simp [edist_eq_max]
  edist_comm σ τ := by simp only [edist_eq_max, edist_comm]
  edist_triangle σ τ υ := by
    rw [edist_eq_max σ υ]
    exact max_le ((edist_triangle _ _ _).trans
        (add_le_add (σ.edist_slicing_le_edist τ) (τ.edist_slicing_le_edist υ)))
      (iSup_le fun E ↦ (edist_triangle _ _ _).trans
        (add_le_add (σ.edist_log_mass_le_edist τ E) (τ.edist_log_mass_le_edist υ E)))

variable {σ τ}

/-- **Distance zero.** Two pre-stability conditions are at distance `0` exactly when they have the
same slicing and their central charges agree on the image of the class map `v`. -/
@[simp]
theorem edist_eq_zero_iff :
    edist σ τ = 0 ↔ σ.slicing = τ.slicing ∧ σ.Z.comp v = τ.Z.comp v := by
  have h := σ.edist_le_coe_iff τ (ε := 0)
  simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, edist_eq_zero, NNReal.coe_zero, Real.exp_zero,
    one_mul, ← le_antisymm_iff] at h
  rw [h, and_congr_right fun h ↦ (σ.Z_comp_eq_iff_mass_eq h).symm]

end AddZero

/-- When the image of the class map `v` spans `ℝ ⊗[ℤ] Λ`, that is, when its real extension is
surjective, two pre-stability conditions are at distance `0` exactly when they are equal. -/
theorem edist_eq_zero_iff_eq {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ}
    (hv : Function.Surjective (v.toIntLinearMap.baseChange ℝ)) {σ τ : PreStabilityCondition v} :
    edist σ τ = 0 ↔ σ = τ := by
  rw [edist_eq_zero_iff, PreStabilityCondition.ext_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hZ : σ.realCharge = τ.realCharge := (LinearMap.cancel_right hv).1 <| by
    ext x
    simpa using DFunLike.congr_fun h x
  ext x
  simpa using DFunLike.congr_fun hZ ((1 : ℝ) ⊗ₜ x)

/-- The extended metric space of pre-stability conditions under Bridgeland's generalised distance,
when the image of the class map `v` spans `ℝ ⊗[ℤ] Λ`, that is, when its real extension is surjective
(Bridgeland, Proposition 8.1, for `v` the identity). -/
noncomputable abbrev emetricSpace {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ}
    (hv : Function.Surjective (v.toIntLinearMap.baseChange ℝ)) :
    EMetricSpace (PreStabilityCondition v) where
  __ := pseudoEMetricSpace
  eq_of_edist_eq_zero := (edist_eq_zero_iff_eq hv).1

end PreStabilityCondition

namespace StabilityCondition

variable {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ} (σ τ : StabilityCondition v)

/-- Bridgeland's generalised distance between stability conditions (Bridgeland, Proposition 8.1):
the distance between their pre-stability conditions. -/
noncomputable instance instEDist : EDist (StabilityCondition v) where
  edist σ τ := edist σ.toPreStabilityCondition τ.toPreStabilityCondition

/-- The distance between two stability conditions is the distance between their pre-stability
conditions. -/
theorem edist_toPreStabilityCondition :
    edist σ.toPreStabilityCondition τ.toPreStabilityCondition = edist σ τ :=
  -- The instance above is defined as this distance.
  (rfl)

/-- The extended pseudometric space of stability conditions under Bridgeland's generalised distance
(Bridgeland, Proposition 8.1), induced from the one of pre-stability conditions. It is not an
instance, since its topology can differ from the coarsest one for which the central charge and the
slicing are continuous. -/
noncomputable abbrev pseudoEMetricSpace : PseudoEMetricSpace (StabilityCondition v) :=
  .induced toPreStabilityCondition PreStabilityCondition.pseudoEMetricSpace

variable {σ τ}

/-- **Distance zero.** Two stability conditions are at distance `0` exactly when they have the same
slicing and their central charges agree on the image of the class map `v`. -/
@[simp]
theorem edist_eq_zero_iff :
    edist σ τ = 0 ↔ σ.slicing = τ.slicing ∧ σ.Z.comp v = τ.Z.comp v := by
  rw [← edist_toPreStabilityCondition, PreStabilityCondition.edist_eq_zero_iff]

/-- When the image of the class map `v` spans `ℝ ⊗[ℤ] Λ`, that is, when its real extension is
surjective, two stability conditions are at distance `0` exactly when they are equal. -/
theorem edist_eq_zero_iff_eq (hv : Function.Surjective (v.toIntLinearMap.baseChange ℝ)) :
    edist σ τ = 0 ↔ σ = τ := by
  rw [← edist_toPreStabilityCondition, PreStabilityCondition.edist_eq_zero_iff_eq hv,
    PreStabilityCondition.ext_iff, StabilityCondition.ext_iff]

/-- The extended metric space of stability conditions under Bridgeland's generalised distance, when
the image of the class map `v` spans `ℝ ⊗[ℤ] Λ`, that is, when its real extension is
surjective, induced from the one of pre-stability conditions. -/
noncomputable abbrev emetricSpace (hv : Function.Surjective (v.toIntLinearMap.baseChange ℝ)) :
    EMetricSpace (StabilityCondition v) :=
  .induced toPreStabilityCondition
    (fun _ _ h ↦ StabilityCondition.ext (congrArg (·.slicing) h) (congrArg (·.Z) h))
    (PreStabilityCondition.emetricSpace hv)

end StabilityCondition

end TauCeti
