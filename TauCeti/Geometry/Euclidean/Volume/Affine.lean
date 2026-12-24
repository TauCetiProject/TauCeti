/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Affine transport of intrinsic volume

An affine change of variables scales the intrinsic volume of every subset
of a fixed flat by the same positive factor. In particular, equality of two moments
on a simplex can be transported without computing a surface Jacobian. The factor is
the Haar scalar factor of the linear map between the direction spaces.
-/

public section

open Affine Affine.Simplex MeasureTheory Module Set
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- An affine equivalence pushes forward intrinsic volume on an affine subspace to
a positive multiple of intrinsic volume on the image. The same factor works on all
subsets of the subspace. -/
theorem AffineEquiv.exists_map_restrict_euclideanHausdorffMeasure_eq_smul
    (e : E ≃ᵃ[ℝ] F) (T : AffineSubspace ℝ E) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ s : Set E, s ⊆ T →
      (μHE[finrank ℝ T.direction].restrict s).map e =
        c • μHE[finrank ℝ T.direction].restrict (e '' s) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · refine ⟨1, one_pos, fun s hs ↦ ?_⟩
    simp [eq_empty_of_forall_notMem fun x hx ↦ hT.false ⟨x, hs hx⟩]
  let q := Classical.choice hT
  let U := T.direction.map e.linear.toLinearMap
  let L : T.direction ≃L[ℝ] U := (e.linear.submoduleMap T.direction).toContinuousLinearEquiv
  let f := fun v : T.direction ↦ ((v +ᵥ q : T) : E)
  let g := fun w : U ↦ (w : F) + e q
  have hf : Isometry f := T.isometry_coe_vadd q
  have hg : Isometry g := by
    exact Isometry.of_dist_eq fun x y ↦ dist_add_right _ _ _
  have he : Continuous e := e.toAffineMap.continuous_of_finiteDimensional
  have hcomp : e ∘ f = g ∘ L := by
    funext v
    exact e.map_vadd q v
  let ν := (volume : Measure T.direction).map L
  refine ⟨ν.addHaarScalarFactor volume, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    fun s hs ↦ ?_⟩
  have him : f '' (f ⁻¹' s) = s := image_preimage_eq_of_subset (by
    simpa only [f, T.range_coe_vadd q] using hs)
  have ht := hf.map_euclideanHausdorffMeasure_restrict (d := finrank ℝ T.direction) (f ⁻¹' s)
  rw [him, InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at ht
  have hL : (volume.restrict (f ⁻¹' s)).map L =
      ν.addHaarScalarFactor volume • volume.restrict (L '' (f ⁻¹' s)) := by
    rw [← Measure.restrict_smul, ← Measure.isAddLeftInvariant_eq_smul ν volume]
    have hL : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
    unfold ν
    rw [hL.restrict_map, L.injective.preimage_image]
  have hU := hg.map_euclideanHausdorffMeasure_restrict (d := finrank ℝ U) (L '' (f ⁻¹' s))
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, ← image_comp, ← hcomp,
    image_comp, him, ← L.toLinearEquiv.finrank_eq] at hU
  rw [← ht, Measure.map_map he.measurable hf.continuous.measurable, hcomp,
    ← Measure.map_map hg.continuous.measurable L.continuous.measurable, hL,
    Measure.map_smul _ hg.continuous.aemeasurable, hU]

/-- Equality of integrals for intrinsic volume on a simplex is invariant under
affine change of variables, including for a simplex of positive codimension. -/
theorem Affine.Simplex.setIntegral_comp_affineEquiv_eq_iff {n : ℕ} (K : Simplex ℝ E n)
    (e : E ≃ᵃ[ℝ] F) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (u v : F → G) :
    (∫ x in K.closedInterior, u (e x) ∂μHE[n]) = (∫ x in K.closedInterior, v (e x) ∂μHE[n]) ↔
      (∫ y in e '' K.closedInterior, u y ∂μHE[n]) =
        ∫ y in e '' K.closedInterior, v y ∂μHE[n] := by
  obtain ⟨c, hc, h⟩ := e.exists_map_restrict_euclideanHausdorffMeasure_eq_smul
    (affineSpan ℝ (range K.points))
  have hm := h K.closedInterior closedInterior_subset_affineSpan
  rw [direction_affineSpan, K.independent.finrank_vectorSpan (Fintype.card_fin _)] at hm
  have he : MeasurableEmbedding e :=
    (Homeomorph.mk e.toEquiv e.toAffineMap.continuous_of_finiteDimensional
      e.symm.toAffineMap.continuous_of_finiteDimensional).measurableEmbedding
  rw [← he.integral_map u, ← he.integral_map v, hm, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
    smul_right_inj (NNReal.coe_ne_zero.mpr hc.ne')]
