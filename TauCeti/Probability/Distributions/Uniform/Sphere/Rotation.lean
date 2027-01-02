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

/-! ### Radial measures and their polar coordinates -/

open scoped ENNReal

/-- A radial density is invariant under every linear isometry of the space, even if
no measurability assumption is made on the radial profile. -/
theorem map_linearIsometryEquiv_withDensity_norm (f : E ≃ₗᵢ[ℝ] E) (φ : ℝ → ℝ≥0∞) :
    ((volume : Measure E).withDensity fun x ↦ φ ‖x‖).map f =
      (volume : Measure E).withDensity fun x ↦ φ ‖x‖ := by
  have hvol : (volume : Measure E).map f = volume := f.measurePreserving.map_eq
  simpa [hvol] using f.toMeasurableEquiv.map_withDensity volume (fun x ↦ φ ‖x‖)

/-- For an isometry-invariant law with no mass at zero, the joint law of radius and
direction factors. Haar averaging only acts on the direction. -/
theorem map_norm_sphereDirection_of_map_eq_self (e : sphere (0 : E) 1) {μ : Measure E}
    [SFinite μ] (hzero : ∀ᵐ x ∂μ, x ≠ 0) (hinv : ∀ f : E ≃ₗᵢ[ℝ] E, μ.map f = μ) :
    μ.map (fun x ↦ (‖x‖, sphereDirection e x)) =
      (μ.map (‖·‖)).prod (uniformSphereMeasure E) := by
  let Φ : E → ℝ × sphere (0 : E) 1 := fun x ↦ (‖x‖, sphereDirection e x)
  have hΦ : Measurable Φ := measurable_norm.prodMk (measurable_sphereDirection e)
  have hrot (U : unitary (E →L[ℝ] E)) : (μ.map Φ).map (Prod.map id (U • ·)) = μ.map Φ := by
    let f := Unitary.linearIsometryEquiv U
    rw [Measure.map_map (by fun_prop) hΦ]
    calc
      _ = μ.map (Φ ∘ f) := by
        refine Measure.map_congr (hzero.mono fun x hx ↦ ?_)
        simp only [Function.comp_apply, Φ, Prod.map_apply, id_eq, LinearIsometryEquiv.norm_map,
          Prod.mk.injEq, true_and]
        have hfx : f x = ‖x‖ • (↑(U • sphereDirection e x) : E) := by
          rw [← Unitary.linearIsometryEquiv_smul_unitSphere,
            LinearIsometryEquiv.coe_smul_unitSphere, ← map_smul, norm_smul_sphereDirection]
        rw [hfx, sphereDirection_smul_of_pos e (norm_pos_iff.mpr hx)]
      _ = μ.map Φ := by rw [← Measure.map_map hΦ f.continuous.measurable, hinv f]
  have h := eq_fst_prod_of_map_smul_eq (haarProb (unitary (E →L[ℝ] E))) (μ.map Φ)
    (.of_forall hrot) (.of_forall fun p ↦ map_smul_haarProb p.2)
  rwa [Measure.fst_map_prodMk measurable_norm (measurable_sphereDirection e)] at h

/-- Polar factorization with the radius first. The radial profile need not be measurable. -/
theorem map_norm_sphereDirection_withDensity_norm (e : sphere (0 : E) 1) {φ : ℝ → ℝ≥0∞}
    [SFinite ((volume : Measure E).withDensity fun x ↦ φ ‖x‖)] :
    ((volume : Measure E).withDensity fun x ↦ φ ‖x‖).map (fun x ↦ (‖x‖, sphereDirection e x)) =
      (((volume : Measure E).withDensity fun x ↦ φ ‖x‖).map (‖·‖)).prod
        (uniformSphereMeasure E) := by
  have : Nontrivial E := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  exact map_norm_sphereDirection_of_map_eq_self e
    (withDensity_absolutelyContinuous _ _ |>.ae_le ((volume : Measure E).ae_ne 0))
    (fun f ↦ map_linearIsometryEquiv_withDensity_norm f φ)

/-- **Polar factorization of a scaled standard Gaussian.** For `σ ≠ 0`, the norm and direction of
`σ Z` are independent, with chi law of scale `|σ|` and uniform sphere law. -/
theorem map_norm_sphereDirection_smul_stdGaussian {σ : ℝ} (hσ : σ ≠ 0) (e : sphere (0 : E) 1) :
    ((stdGaussian E).map (σ • ·)).map (fun x ↦ (‖x‖, sphereDirection e x)) =
      (chiMeasure (Module.finrank ℝ E) |σ|).prod (uniformSphereMeasure E) := by
  let φ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal
    ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
  have h : (stdGaussian E).map (σ • ·) = volume.withDensity fun x : E ↦ φ ‖x‖ :=
    map_smul_stdGaussian_eq_withDensity_norm E hσ
  have : IsFiniteMeasure (volume.withDensity fun x : E ↦ φ ‖x‖) := h ▸ inferInstance
  rw [← map_norm_smul_stdGaussian hσ, h]
  exact map_norm_sphereDirection_withDensity_norm e

end TauCeti.Probability
