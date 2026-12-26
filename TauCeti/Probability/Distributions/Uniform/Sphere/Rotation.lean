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
* `TauCeti.Probability.map_linearIsometryEquiv_apply_haarProb`: the same for a vector of norm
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
theorem map_linearIsometryEquiv_apply_haarProb {r : ℝ} (hr : 0 < r) {y : E} (hy : ‖y‖ = r) :
    (haarProb (unitary (E →L[ℝ] E))).map (fun U ↦ Unitary.linearIsometryEquiv U y) =
      (uniformSphereMeasure E).map fun u : sphere (0 : E) 1 ↦ r • (u : E) := by
  let x : sphere (0 : E) 1 := ⟨r⁻¹ • y, by simp [norm_smul, abs_of_pos hr, hy, hr.ne']⟩
  have hx : y = r • (x : E) := by simp [x, smul_smul, hr.ne']
  rw [← map_smul_haarProb x, Measure.map_map (by fun_prop) (measurable_smul_const x)]
  congr 1
  funext U
  rw [Function.comp_apply, ← Unitary.linearIsometryEquiv_smul_unitSphere,
    LinearIsometryEquiv.coe_smul_unitSphere, hx, map_smul]

/-- **Rotation-invariant laws of pairs.** Let `ν` be an s-finite measure on `α × E` whose second
coordinate has norm `r > 0` almost everywhere. If `ν` is invariant under all linear isometries
acting on the second coordinate, then it is the product of its first marginal and of the image of
the uniform law on the unit sphere under `u ↦ r • u`. -/
theorem eq_fst_prod_map_smul_uniformSphereMeasure {α : Type*} [MeasurableSpace α]
    {ν : Measure (α × E)} [SFinite ν] {r : ℝ} (hr : 0 < r) (hν : ∀ᵐ p ∂ν, ‖p.2‖ = r)
    (hinv : ∀ f : E ≃ₗᵢ[ℝ] E, ν.map (Prod.map id f) = ν) :
    ν = ν.fst.prod ((uniformSphereMeasure E).map fun u : sphere (0 : E) 1 ↦ r • (u : E)) := by
  ext s hs
  have hrot : Continuous fun q : unitary (E →L[ℝ] E) × E ↦ (q.1 : E →L[ℝ] E) q.2 := by fun_prop
  have hact : Measurable fun q : unitary (E →L[ℝ] E) × (α × E) ↦
      (q.2.1, Unitary.linearIsometryEquiv q.1 q.2.2) :=
    (measurable_fst.comp measurable_snd).prodMk
      (hrot.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hs1 : Measurable (s.indicator (1 : α × E → ENNReal)) := measurable_one.indicator hs
  have hU (U : unitary (E →L[ℝ] E)) :
      ∫⁻ p, s.indicator 1 (p.1, Unitary.linearIsometryEquiv U p.2) ∂ν = ν s := by
    conv_rhs => rw [← hinv (Unitary.linearIsometryEquiv U), ← lintegral_indicator_one hs,
      lintegral_map hs1
        (measurable_id.prodMap (Unitary.linearIsometryEquiv U).continuous.measurable)]
    simp only [Prod.map, id_eq]
  -- Average the invariance over a Haar-random rotation and exchange the two integrals.
  calc ν s = ∫⁻ U, ∫⁻ p, s.indicator 1 (p.1, Unitary.linearIsometryEquiv U p.2) ∂ν
        ∂(haarProb (unitary (E →L[ℝ] E))) := by simp [hU]
    _ = ∫⁻ p, ∫⁻ U, s.indicator 1 (p.1, Unitary.linearIsometryEquiv U p.2)
        ∂(haarProb (unitary (E →L[ℝ] E))) ∂ν :=
        lintegral_lintegral_swap (hs1.comp hact).aemeasurable
    _ = ∫⁻ p, (uniformSphereMeasure E).map (fun u : sphere (0 : E) 1 ↦ r • (u : E))
        (Prod.mk p.1 ⁻¹' s) ∂ν := by
        refine lintegral_congr_ae (hν.mono fun p hp ↦ ?_)
        have hm : Measurable fun U : unitary (E →L[ℝ] E) ↦ Unitary.linearIsometryEquiv U p.2 :=
          measurable_snd.comp (hact.comp (measurable_id.prodMk measurable_const))
        have hsp : MeasurableSet (Prod.mk p.1 ⁻¹' s) := measurable_prodMk_left hs
        dsimp only
        rw [← map_linearIsometryEquiv_apply_haarProb hr hp, ← lintegral_indicator_one hsp,
          lintegral_map (measurable_one.indicator hsp) hm]
        refine lintegral_congr fun U ↦ ?_
        by_cases h : (p.1, Unitary.linearIsometryEquiv U p.2) ∈ s <;> simp [h]
    _ = _ := by
        rw [Measure.prod_apply hs, Measure.fst, lintegral_map (measurable_measure_prodMk_left hs)
          measurable_fst]

/-- **Rotation-invariant measures on a sphere of radius `r`.** An s-finite measure on `E` that is
concentrated on the sphere of radius `r > 0` about the origin and invariant under all linear
isometries is its total mass times the image of the uniform law on the unit sphere under
`u ↦ r • u`. -/
theorem eq_measure_univ_smul_map_smul_uniformSphereMeasure {ρ : Measure E} [SFinite ρ]
    {r : ℝ} (hr : 0 < r) (hρ : ∀ᵐ y ∂ρ, ‖y‖ = r) (hinv : ∀ f : E ≃ₗᵢ[ℝ] E, ρ.map f = ρ) :
    ρ = ρ univ • (uniformSphereMeasure E).map fun u : sphere (0 : E) 1 ↦ r • (u : E) := by
  have hν : ∀ᵐ p ∂(Measure.dirac ()).prod ρ, ‖p.2‖ = r := by
    rw [Measure.dirac_prod]
    exact (ae_map_iff (by fun_prop) (measurable_snd.norm (measurableSet_singleton r))).2 hρ
  have h := congrArg Measure.snd <| eq_fst_prod_map_smul_uniformSphereMeasure hr hν fun f ↦ by
    rw [← Measure.map_prod_map _ _ measurable_id f.continuous.measurable, hinv, Measure.map_id]
  rwa [Measure.snd, Measure.snd, Measure.map_snd_prod, Measure.map_snd_prod, measure_univ,
    one_smul, Measure.fst_univ, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at h

/-- The random variable `U ↦ U • x` on the rotation group with normalized Haar measure has the
uniform law on the sphere. -/
theorem hasLaw_smul_haarProb (x : sphere (0 : E) 1) :
    HasLaw (· • x) (uniformSphereMeasure E) (haarProb (unitary (E →L[ℝ] E))) where
  aemeasurable := (measurable_smul_const x).aemeasurable
  map_eq := map_smul_haarProb x

end TauCeti.Probability
