/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.RepresentationTheory.Compact.Haar

/-!
# The rotation probability and the uniform law on the sphere

The orthogonal group `O(d)`, as the matrix group `Matrix.orthogonalGroup (Fin d) ℝ`, acts on
`ℝ^d = EuclideanSpace ℝ (Fin d)` by `Matrix.UnitaryGroup.toLinearIsometryEquiv`. Its
**rotation probability** `TauCeti.rotationMeasure d` is the Euclidean Haar measure
`TauCeti.orthogonalGroupMeasure d` divided by its total mass. It is the normalized Haar measure
of the compact group `O(d)`: a probability, invariant under left and right translation and under
inversion, and the only left-invariant probability on `O(d)`.

For a unit vector `e`, the law of `ϑ e` for a random rotation `ϑ` is the uniform law on the unit
sphere, `TauCeti.uniformSphere d`, the normalized surface measure carried to `ℝ^d`. For the last
basis vector this is the fibration `O(d) → S^{d-1}` of
`TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure`; right invariance moves the last
basis vector to any unit vector.

## Main definitions

* `TauCeti.rotationMeasure`: the normalized Haar measure of `O(d)`.
* `TauCeti.uniformSphere`: the uniform law on the unit sphere, as a measure on `ℝ^d`.

## Main results

* `TauCeti.rotationMeasure_spec`: `rotationMeasure d` is a left, right and inversion invariant
  probability, and the only left-invariant probability on `O(d)`.
* `TauCeti.map_rotationMeasure_eq_uniformSphere`: the image of `rotationMeasure d` under
  `ϑ ↦ ϑ e` is `uniformSphere d` for every unit vector `e`.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 13.2.9,
  p. 584.
* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, (6.3.11)–(6.3.12),
  p. 145.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

/-- The **rotation probability** on the orthogonal group `O(d)`: Tau Ceti's Euclidean Haar
measure `TauCeti.orthogonalGroupMeasure d` divided by its total mass. -/
def rotationMeasure (d : ℕ) : Measure (Matrix.orthogonalGroup (Fin d) ℝ) :=
  (orthogonalGroupMeasure d univ)⁻¹ • orthogonalGroupMeasure d

/-- The rotation probability is the Euclidean Haar measure divided by its total mass. -/
theorem rotationMeasure_def (d : ℕ) :
    rotationMeasure d = (orthogonalGroupMeasure d univ)⁻¹ • orthogonalGroupMeasure d :=
  (rfl)

/-- The **uniform law on the unit sphere** of `ℝ^d`: Tau Ceti's normalized surface measure
`TauCeti.Probability.uniformSphereMeasure` carried to `ℝ^d` by the inclusion of the sphere. -/
def uniformSphere (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val

/-- The uniform law on the unit sphere is the image of the normalized surface measure. -/
theorem uniformSphere_def (d : ℕ) :
    uniformSphere d =
      (Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val :=
  (rfl)

/-- The total mass of the Euclidean Haar measure of `O(d)` is neither `0` nor `∞`. -/
private theorem orthogonalGroupMeasure_univ_ne_zero_ne_top (d : ℕ) :
    orthogonalGroupMeasure d univ ≠ 0 ∧ orthogonalGroupMeasure d univ ≠ ∞ := by
  refine ⟨fun h ↦ (orthogonalGroupVolume_pos d).ne' ?_, measure_ne_top _ _⟩
  rw [orthogonalGroupVolume_def, measureReal_def, h, ENNReal.toReal_zero]

/-- The rotation probability is the normalized Haar measure `TauCeti.haarProb` of `O(d)`. -/
private theorem rotationMeasure_eq_haarProb (d : ℕ) :
    rotationMeasure d = haarProb (Matrix.orthogonalGroup (Fin d) ℝ) := by
  obtain ⟨h0, htop⟩ := orthogonalGroupMeasure_univ_ne_zero_ne_top d
  have : IsProbabilityMeasure (rotationMeasure d) :=
    ⟨by rw [rotationMeasure_def, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]⟩
  have : (rotationMeasure d).IsHaarMeasure := by
    rw [rotationMeasure_def]
    exact Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 htop)
      (ENNReal.inv_ne_top.2 h0)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- **The rotation probability.** `rotationMeasure d` is a probability on `O(d)`, invariant under
left and right translation and under inversion, and it is the only left-invariant probability on
`O(d)`. -/
theorem rotationMeasure_spec (d : ℕ) :
    IsProbabilityMeasure (rotationMeasure d) ∧ (rotationMeasure d).IsMulLeftInvariant ∧
      (rotationMeasure d).IsMulRightInvariant ∧ (rotationMeasure d).IsInvInvariant ∧
      ∀ μ : Measure (Matrix.orthogonalGroup (Fin d) ℝ), IsProbabilityMeasure μ →
        μ.IsMulLeftInvariant → μ = rotationMeasure d := by
  rw [rotationMeasure_eq_haarProb]
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun μ _ _ ↦ ?_⟩
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact univ
    isCompact_univ (by simp)
  have : μ.IsHaarMeasure := { }
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- The orbit map `ϑ ↦ ϑ e` of a vector under the orthogonal group is continuous. -/
private theorem continuous_toLinearIsometryEquiv_apply {d : ℕ} (e : EuclideanSpace ℝ (Fin d)) :
    Continuous fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv g e := by
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_subtypeVal.matrix_mulVec continuous_const)

/-- **The uniform law on the sphere from the rotation probability.** For a unit vector `e` of
`ℝ^d`, the image of the rotation probability under the orbit map `ϑ ↦ ϑ e` is the uniform law on
the unit sphere. -/
theorem map_rotationMeasure_eq_uniformSphere {d : ℕ} {e : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) :
    (rotationMeasure d).map (fun g ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv g e) =
      uniformSphere d := by
  rcases d with _ | n
  · exact absurd he (by simp [Subsingleton.elim e 0])
  set e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  set rot := fun g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↦
    Matrix.UnitaryGroup.toLinearIsometryEquiv g
  set S := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  -- The last basis vector `eₙ`: the fibration `O(n + 1) → Sⁿ`.
  have hlast : (rotationMeasure (n + 1)).map (fun g ↦ rot g e₀) = uniformSphere (n + 1) := by
    have hf : (fun g ↦ rot g e₀) = Subtype.val ∘ orthogonalGroupLastColumn n :=
      funext fun g ↦ (coe_orthogonalGroupLastColumn n g).symm
    obtain ⟨h0, htop⟩ := orthogonalGroupMeasure_univ_ne_zero_ne_top n
    have hS0 : S univ ≠ 0 := by
      have := orthogonalGroupMeasure_univ_ne_zero_ne_top (n + 1)
      rw [orthogonalGroupMeasure_univ_succ] at this
      exact left_ne_zero_of_mul this.1
    have hStop : S univ ≠ ∞ := measure_ne_top _ _
    rw [hf, rotationMeasure_def, Measure.map_smul,
      ← Measure.map_map continuous_subtypeVal.measurable
        (continuous_orthogonalGroupLastColumn n).measurable,
      map_orthogonalGroupLastColumn_orthogonalGroupMeasure, Measure.map_smul, smul_smul,
      orthogonalGroupMeasure_univ_succ, uniformSphere_def, Probability.uniformSphereMeasure_def,
      Measure.map_smul, ENNReal.mul_inv (Or.inl hS0) (Or.inl hStop), mul_assoc,
      ENNReal.inv_mul_cancel h0 htop, mul_one]
    all_goals first
      | exact measurable_subtypeVal.aemeasurable
      | exact (continuous_subtypeVal.comp (continuous_orthogonalGroupLastColumn n)).aemeasurable
  -- A rotation `g₀` with `g₀ eₙ = e`, and right invariance.
  obtain ⟨g₀, hg₀⟩ := orthogonalGroupLastColumn_surjective n ⟨e, mem_sphere_zero_iff_norm.2 he⟩
  have hg₀e : rot g₀ e₀ = e :=
    (coe_orthogonalGroupLastColumn n g₀).symm.trans (congrArg Subtype.val hg₀)
  have := (rotationMeasure_spec (n + 1)).2.2.1
  calc (rotationMeasure (n + 1)).map (fun g ↦ rot g e)
      = ((rotationMeasure (n + 1)).map (· * g₀)).map (fun g ↦ rot g e₀) := by
        rw [Measure.map_map (continuous_toLinearIsometryEquiv_apply _).measurable
          (measurable_mul_const g₀), ← hg₀e]
        congr 1
        funext g
        simp only [Function.comp_apply, rot, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
    _ = uniformSphere (n + 1) := by rw [map_mul_right_eq_self, hlast]

end TauCeti
