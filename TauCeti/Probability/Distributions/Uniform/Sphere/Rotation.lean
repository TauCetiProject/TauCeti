/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Basic
public import TauCeti.Geometry.Sphere.Unitary
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Haar-random rotations of the sphere

Let `E` be a finite-dimensional real inner product space. Its rotation group is modelled as
`unitary (E →L[ℝ] E)`, the orthogonal operators on `E`, a compact topological group carrying the
normalized Haar measure `TauCeti.haarProb`. This file shows that the uniform law on the unit sphere
is the only rotation-invariant probability law on it, and that it is the law of a Haar-random
rotation of any fixed unit vector.

These are the two facts that let estimates for the uniform law on the sphere be transferred to a
Haar-random rotation. For a fixed point `x` of the sphere, `U • x` has the uniform law, so the
probability over `U` that a fixed finite set of points is moved into a bad set is bounded by a
union of uniform-law estimates. This is how random subspaces are produced from concentration of
measure on the sphere, as in the proof of Dvoretzky's theorem.

Over `𝕜 = ℝ` or `ℂ`, the matrix group `Matrix.unitaryGroup ι 𝕜`, which is `O(n)` or `U(n)`, acts on
the unit sphere of `EuclideanSpace 𝕜 ι`. For `𝕜 = ℂ` it is smaller than the rotation group of the
underlying real space, but it still acts transitively, and the uniform law is again invariant and
the law of `U • x` for a Haar-random matrix `U` and a fixed unit vector `x`.

## Main results

* `TauCeti.Probability.smulInvariantMeasure_uniformSphereMeasure`: the uniform law on the sphere
  is invariant under the rotation group.
* `TauCeti.Probability.eq_measure_univ_smul_uniformSphereMeasure`: every s-finite
  rotation-invariant measure on the sphere is its total mass times the uniform law.
* `TauCeti.Probability.map_smul_haarProb`, `TauCeti.Probability.hasLaw_smul_haarProb`: the
  rotation of a fixed unit vector by a Haar-random rotation has the uniform law.
* `TauCeti.Probability.map_smul_haarProb_of_norm_eq`: the same for a vector of norm
  `r > 0` and the uniform law on the sphere of radius `r`.
* `TauCeti.Probability.eq_fst_prod_map_smul_uniformSphereMeasure`: an s-finite measure on `α × E`
  which is invariant under rotations of the second coordinate and gives it norm `r > 0` is the
  product of its first marginal and the uniform law on the sphere of radius `r`.
* `TauCeti.Probability.eq_measure_univ_smul_map_smul_uniformSphereMeasure`: every s-finite
  rotation-invariant measure on `E` concentrated on the sphere of radius `r > 0` is its total mass
  times the uniform law on that sphere.
* `TauCeti.Probability.smulInvariantMeasure_unitaryGroup_uniformSphereMeasure`: the uniform law on
  the unit sphere of `EuclideanSpace 𝕜 ι` is invariant under `Matrix.unitaryGroup ι 𝕜`.
* `TauCeti.Probability.map_smul_haarProb_unitaryGroup`,
  `TauCeti.Probability.hasLaw_smul_haarProb_unitaryGroup`: the image of a fixed unit vector of
  `EuclideanSpace 𝕜 ι` under a Haar-random matrix in `Matrix.unitaryGroup ι 𝕜` has the uniform law.

## References

* V. D. Milman and G. Schechtman, *Asymptotic Theory of Finite Dimensional Normed Spaces*,
  Lecture Notes in Mathematics 1200, Springer, 1986.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The uniform law on the sphere is invariant under the rotation group
`unitary (E →L[ℝ] E)`. -/
instance smulInvariantMeasure_uniformSphereMeasure :
    SMulInvariantMeasure (unitary (E →L[ℝ] E)) (sphere (0 : E) 1) (uniformSphereMeasure E) where
  measure_preimage_smul U s hs := by
    set f := Unitary.linearIsometryEquiv U
    have hU : (U • · : sphere (0 : E) 1 → sphere (0 : E) 1) =
        Subtype.map f fun x hx ↦ by simpa using hx :=
      funext fun x ↦ by
        rw [← Unitary.linearIsometryEquiv_smul_unitSphere]
        exact Subtype.ext (LinearIsometryEquiv.coe_smul_unitSphere f x)
    rw [hU, ← Measure.map_apply (f.continuous.measurable.subtype_map _) hs,
      f.map_uniformSphereMeasure]

/-- **A Haar-random rotation of a unit vector is uniform on the sphere.** The image of a fixed
unit vector `x` under a rotation drawn from normalized Haar measure on `unitary (E →L[ℝ] E)` has
the uniform law on the sphere. -/
theorem map_smul_haarProb (x : sphere (0 : E) 1) :
    (haarProb (unitary (E →L[ℝ] E))).map (· • x) = uniformSphereMeasure E := by
  have : Nontrivial E := ⟨⟨x, 0, ne_zero_of_mem_sphere one_ne_zero x⟩⟩
  have h := eq_measure_univ_smul_map_smul_const (haarProb (unitary (E →L[ℝ] E)))
    (uniformSphereMeasure E) x
  rwa [measure_univ, one_smul, eq_comm] at h

/-- **Uniqueness of the uniform law on the sphere.** Every s-finite measure on the unit sphere that
is invariant under the rotation group is its total mass times the uniform law. In particular the
uniform law is the only rotation-invariant probability law on the sphere. -/
theorem eq_measure_univ_smul_uniformSphereMeasure (ν : Measure (sphere (0 : E) 1)) [SFinite ν]
    [SMulInvariantMeasure (unitary (E →L[ℝ] E)) (sphere (0 : E) 1) ν] :
    ν = ν univ • uniformSphereMeasure E := by
  rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hS | ⟨⟨x⟩⟩
  · simp [Measure.eq_zero_of_isEmpty ν]
  -- `ν` is a multiple of the law of a Haar-random rotation of `x`, which is the uniform law.
  rw [← map_smul_haarProb x]
  exact eq_measure_univ_smul_map_smul_const _ ν x

/-- **A Haar-random rotation of a vector of norm `r > 0` is uniform on the sphere of radius `r`.**
The image of a fixed vector `y` of norm `r` under a rotation drawn from normalized Haar measure on
`unitary (E →L[ℝ] E)` has the law of `r • u`, for `u` uniform on the unit sphere. -/
theorem map_smul_haarProb_of_norm_eq {r : ℝ} (hr : 0 < r) {y : E} (hy : ‖y‖ = r) :
    (haarProb (unitary (E →L[ℝ] E))).map (· • y) =
      (uniformSphereMeasure E).map fun u : sphere (0 : E) 1 ↦ r • (u : E) := by
  let x : sphere (0 : E) 1 := ⟨r⁻¹ • y, by simp [norm_smul, abs_of_pos hr, hy, hr.ne']⟩
  have hx : y = r • (x : E) := by simp [x, smul_smul, hr.ne']
  rw [← map_smul_haarProb x, Measure.map_map (by fun_prop) (measurable_smul_const x)]
  congr 1
  funext U
  rw [Function.comp_apply, Sphere.coe_smul_of_isIsometricSMul, hx, smul_comm]

/-- **Rotation-invariant laws of pairs.** Let `ν` be an s-finite measure on `α × E` whose second
coordinate has norm `r > 0` almost everywhere. If `ν` is invariant under all linear isometries
acting on the second coordinate, then it is the product of its first marginal and of the image of
the uniform law on the unit sphere under `u ↦ r • u`. -/
theorem eq_fst_prod_map_smul_uniformSphereMeasure {α : Type*} [MeasurableSpace α]
    {ν : Measure (α × E)} [SFinite ν] {r : ℝ} (hr : 0 < r) (hν : ∀ᵐ p ∂ν, ‖p.2‖ = r)
    (hinv : ∀ f : E ≃ₗᵢ[ℝ] E, ν.map (Prod.map id f) = ν) :
    ν = ν.fst.prod ((uniformSphereMeasure E).map fun u : sphere (0 : E) 1 ↦ r • (u : E)) :=
  eq_fst_prod_of_map_smul_eq (haarProb (unitary (E →L[ℝ] E))) ν
    -- `U` acts as `Unitary.linearIsometryEquiv U` by definition, as in
    -- `Unitary.coe_linearIsometryEquiv_apply`.
    (.of_forall fun U ↦ hinv (Unitary.linearIsometryEquiv U))
    (hν.mono fun _ hp ↦ map_smul_haarProb_of_norm_eq hr hp)

/-- **Rotation-invariant measures on a sphere of radius `r`.** An s-finite measure on `E` that is
concentrated on the sphere of radius `r > 0` about the origin and invariant under all linear
isometries is its total mass times the image of the uniform law on the unit sphere under
`u ↦ r • u`. -/
theorem eq_measure_univ_smul_map_smul_uniformSphereMeasure {ρ : Measure E} [SFinite ρ]
    {r : ℝ} (hr : 0 < r) (hρ : ∀ᵐ y ∂ρ, ‖y‖ = r) (hinv : ∀ f : E ≃ₗᵢ[ℝ] E, ρ.map f = ρ) :
    ρ = ρ univ • (uniformSphereMeasure E).map fun u : sphere (0 : E) 1 ↦ r • (u : E) :=
  eq_measure_univ_smul_of_map_smul_eq (haarProb (unitary (E →L[ℝ] E))) ρ
    -- `U` acts as `Unitary.linearIsometryEquiv U` by definition, as in
    -- `Unitary.coe_linearIsometryEquiv_apply`.
    (.of_forall fun U ↦ hinv (Unitary.linearIsometryEquiv U))
    (hρ.mono fun _ hy ↦ map_smul_haarProb_of_norm_eq hr hy)

/-- The random variable `U ↦ U • x` on the rotation group with normalized Haar measure has the
uniform law on the sphere. -/
theorem hasLaw_smul_haarProb (x : sphere (0 : E) 1) :
    HasLaw (· • x) (uniformSphereMeasure E) (haarProb (unitary (E →L[ℝ] E))) where
  aemeasurable := (measurable_smul_const x).aemeasurable
  map_eq := map_smul_haarProb x

section UnitaryGroup

variable {𝕜 ι : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype ι] [DecidableEq ι]

/-- The uniform law on the unit sphere of `EuclideanSpace 𝕜 ι` is invariant under the group of
unitary matrices, which is `O(n)` for `𝕜 = ℝ` and `U(n)` for `𝕜 = ℂ`. -/
instance smulInvariantMeasure_unitaryGroup_uniformSphereMeasure :
    SMulInvariantMeasure (Matrix.unitaryGroup ι 𝕜) (sphere (0 : EuclideanSpace 𝕜 ι) 1)
      (uniformSphereMeasure (EuclideanSpace 𝕜 ι)) where
  measure_preimage_smul U s hs := by
    let f : EuclideanSpace 𝕜 ι ≃ₗᵢ[ℝ] EuclideanSpace 𝕜 ι :=
      ⟨(Matrix.UnitaryGroup.toLinearIsometryEquiv U).toLinearEquiv.restrictScalars ℝ,
        (Matrix.UnitaryGroup.toLinearIsometryEquiv U).norm_map⟩
    -- Restricting the scalars to `ℝ` does not change the underlying map.
    have hf (x : EuclideanSpace 𝕜 ι) : f x = Matrix.UnitaryGroup.toLinearIsometryEquiv U x := rfl
    have hU : (U • · : sphere (0 : EuclideanSpace 𝕜 ι) 1 → _) =
        Subtype.map f fun x hx ↦ by simpa using hx :=
      funext fun x ↦ Subtype.ext <| by
        rw [Subtype.map_coe, hf, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
          Matrix.UnitaryGroup.coe_smul_unitSphere]
    rw [hU, ← Measure.map_apply (f.continuous.measurable.subtype_map _) hs,
      f.map_uniformSphereMeasure]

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

end UnitaryGroup

end TauCeti.Probability
