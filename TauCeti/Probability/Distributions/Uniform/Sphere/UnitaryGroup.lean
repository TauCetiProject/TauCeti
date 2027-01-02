/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Rotation

/-!
# Haar-random orthogonal and unitary matrices acting on the unit sphere

Over `𝕜 = ℝ` or `ℂ`, the matrix group `Matrix.unitaryGroup ι 𝕜`, which is `O(n)` or `U(n)`, acts on
the unit sphere of `EuclideanSpace 𝕜 ι`. For `𝕜 = ℂ` it is smaller than the rotation group of the
underlying real space, but it still acts transitively. The uniform law on the sphere is therefore
invariant under it, and it is the law of `U • x` for a Haar-random matrix `U` and a fixed unit
vector `x`.

## Main results

* `TauCeti.Probability.smulInvariantMeasure_unitaryGroup_uniformSphereMeasure`: the uniform law on
  the unit sphere of `EuclideanSpace 𝕜 ι` is invariant under `Matrix.unitaryGroup ι 𝕜`.
* `TauCeti.Probability.map_smul_haarProb_unitaryGroup`,
  `TauCeti.Probability.hasLaw_smul_haarProb_unitaryGroup`: the image of a fixed unit vector of
  `EuclideanSpace 𝕜 ι` under a Haar-random matrix in `Matrix.unitaryGroup ι 𝕜` has the uniform law.

## References

* F. Hiai and D. Petz, *The Semicircle Law, Free Random Variables and Entropy*, Mathematical
  Surveys and Monographs 77, American Mathematical Society, 2000, §4.2.
-/

public section

open MeasureTheory ProbabilityTheory Metric

namespace TauCeti.Probability

variable {𝕜 ι : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype ι] [DecidableEq ι]

/-- The uniform law on the unit sphere of `EuclideanSpace 𝕜 ι` is invariant under the group of
unitary matrices, which is `O(n)` for `𝕜 = ℝ` and `U(n)` for `𝕜 = ℂ`. -/
instance smulInvariantMeasure_unitaryGroup_uniformSphereMeasure :
    SMulInvariantMeasure (Matrix.unitaryGroup ι 𝕜) (sphere (0 : EuclideanSpace 𝕜 ι) 1)
      (uniformSphereMeasure (EuclideanSpace 𝕜 ι)) where
  measure_preimage_smul U s _ := by
    let f : EuclideanSpace 𝕜 ι ≃ₗᵢ[ℝ] EuclideanSpace 𝕜 ι :=
      ⟨(Matrix.UnitaryGroup.toLinearIsometryEquiv U).toLinearEquiv.restrictScalars ℝ,
        (Matrix.UnitaryGroup.toLinearIsometryEquiv U).norm_map⟩
    -- Restricting the scalars to `ℝ` does not change the underlying map.
    have hf (x : EuclideanSpace 𝕜 ι) : f x = Matrix.UnitaryGroup.toLinearIsometryEquiv U x := rfl
    -- `U` acts on the sphere as the real orthogonal operator `f`.
    have hU (x : sphere (0 : EuclideanSpace 𝕜 ι) 1) :
        U • x = Unitary.linearIsometryEquiv.symm f • x :=
      Subtype.ext <| by
        rw [Unitary.coe_symm_linearIsometryEquiv_smul_sphere, hf,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.UnitaryGroup.coe_smul_unitSphere]
    simp only [hU, measure_preimage_smul]

/-- **A Haar-random unitary image of a unit vector is uniform on the sphere.** The image of a fixed
unit vector `x` of `EuclideanSpace 𝕜 ι` under a matrix drawn from normalized Haar measure on
`Matrix.unitaryGroup ι 𝕜` has the uniform law on the unit sphere. -/
theorem map_smul_haarProb_unitaryGroup (x : sphere (0 : EuclideanSpace 𝕜 ι) 1) :
    (haarProb (Matrix.unitaryGroup ι 𝕜)).map (· • x) =
      uniformSphereMeasure (EuclideanSpace 𝕜 ι) := by
  have : Nontrivial (EuclideanSpace 𝕜 ι) := ⟨⟨x, 0, ne_zero_of_mem_sphere one_ne_zero x⟩⟩
  have h := eq_measure_univ_smul_map_smul_const (haarProb (Matrix.unitaryGroup ι 𝕜))
    (uniformSphereMeasure (EuclideanSpace 𝕜 ι)) x
  rwa [measure_univ, one_smul, eq_comm] at h

/-- A Haar-random unitary matrix sends a fixed unit vector to a uniform point on the sphere. -/
theorem hasLaw_smul_haarProb_unitaryGroup (x : sphere (0 : EuclideanSpace 𝕜 ι) 1) :
    HasLaw (· • x) (uniformSphereMeasure (EuclideanSpace 𝕜 ι))
      (haarProb (Matrix.unitaryGroup ι 𝕜)) where
  aemeasurable := (measurable_smul_const x).aemeasurable
  map_eq := map_smul_haarProb_unitaryGroup x

end TauCeti.Probability
