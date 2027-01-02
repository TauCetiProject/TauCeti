/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Affine transport of intrinsic volume

On subsets of an affine subspace the volume factor of an affine map is the
norm determinant of its linear part restricted to the direction of the subspace.
For an affine equivalence this factor is nonzero, so it cancels when comparing
two integrals over the same simplex, even in positive codimension.
-/

public section

open Affine Affine.Simplex MeasureTheory Module Set

variable {E F P Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MetricSpace P] [NormedAddTorsor E P] [MeasurableSpace P] [BorelSpace P]
  [MetricSpace Q] [NormedAddTorsor F Q] [MeasurableSpace Q] [BorelSpace Q]

/-- The intrinsic volume of the affine image of a set in a finite-dimensional
affine subspace is scaled by the norm determinant along that subspace. -/
theorem AffineMap.euclideanHausdorffMeasure_image_of_subset (f : P →ᵃ[ℝ] Q)
    {T : AffineSubspace ℝ P} [FiniteDimensional ℝ T.direction] {s : Set P} (hs : s ⊆ T) :
    μHE[finrank ℝ T.direction] (f '' s) =
      ENNReal.ofReal (f.linear.domRestrict T.direction).normDet * μHE[finrank ℝ T.direction] s := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [eq_empty_of_forall_notMem fun x hx ↦ hT.false ⟨x, hs hx⟩]
  have him : (Subtype.val : T → P) '' (Subtype.val ⁻¹' s) = s :=
    image_preimage_eq_of_subset (by rwa [Subtype.range_coe])
  have h := (f.comp T.subtype).euclideanHausdorffMeasure_image (Subtype.val ⁻¹' s)
  rwa [coe_comp, T.coe_subtype, image_comp, him, comp_linear, T.subtype_linear,
    ← LinearMap.domRestrict, T.euclideanHausdorffMeasure_preimage_coe_of_subset _ hs] at h

variable [FiniteDimensional ℝ E]

/-- Intrinsic volume restricted to an affine image is the pushforward of the
restricted volume scaled by the norm determinant along the subspace. -/
theorem AffineMap.euclideanHausdorffMeasure_restrict_image (f : P →ᵃ[ℝ] Q)
    {T : AffineSubspace ℝ P} {s : Set P} (hs : s ⊆ T) :
    μHE[finrank ℝ T.direction].restrict (f '' s) =
      ENNReal.ofReal (f.linear.domRestrict T.direction).normDet •
        (μHE[finrank ℝ T.direction].restrict s).map f := by
  have hf := f.continuous_of_finiteDimensional.measurable
  ext A hA
  rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul, Measure.map_apply hf hA,
    Measure.restrict_apply (hf hA), ← image_preimage_inter,
    f.euclideanHausdorffMeasure_image_of_subset (inter_subset_right.trans hs)]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

open MeasureTheory.Measure in
/-- Integration over an affine image in the dimension of the source uses the constant
Jacobian of the linear part. The set and integrand are arbitrary, and a noninjective
map has null image in this dimension. -/
theorem AffineMap.setIntegral_euclideanHausdorffMeasure_image (f : P →ᵃ[ℝ] Q)
    (s : Set P) (g : Q → G) :
    ∫ y in f '' s, g y ∂μHE[finrank ℝ E] =
      f.linear.normDet • ∫ x in s, g (f x) ∂μHE[finrank ℝ E] := by
  by_cases hi : Function.Injective f.linear
  · let e := IsometryEquiv.vaddConst (Classical.arbitrary P)
    have : PolishSpace P := e.symm.toHomeomorph.isClosedEmbedding.polishSpace
    have hf := f.continuous_of_finiteDimensional.measurableEmbedding (f.linear_injective_iff.mp hi)
    have hm : (μHE[finrank ℝ E]).comap f = ENNReal.ofReal f.linear.normDet • μHE[finrank ℝ E] := by
      ext t _
      rw [hf.comap_apply, f.euclideanHausdorffMeasure_image, smul_apply, smul_eq_mul]
    rw [← restrict_restrict_of_subset (image_subset_range f s), ← hf.map_comap,
      hf.restrict_map, hf.integral_map, hf.injective.preimage_image]
    rw [hm, restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (LinearMap.normDet_nonneg _)]
  · have hz := LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr (mt LinearMap.ker_eq_bot.mp hi)
    rw [setIntegral_measure_zero _ (by rw [f.euclideanHausdorffMeasure_image, hz,
      ENNReal.ofReal_zero, zero_mul]), hz, zero_smul]

omit [FiniteDimensional ℝ E]

open MeasureTheory.Measure in
/-- Change of variables for intrinsic volume on a subset of a finite-dimensional
affine subspace. Only the restriction of the linear part to its direction matters. -/
theorem AffineMap.setIntegral_euclideanHausdorffMeasure_image_of_subset (f : P →ᵃ[ℝ] Q)
    {T : AffineSubspace ℝ P} [FiniteDimensional ℝ T.direction] {s : Set P} (hs : s ⊆ T)
    (g : Q → G) :
    (∫ y in f '' s, g y ∂μHE[finrank ℝ T.direction]) =
      (f.linear.domRestrict T.direction).normDet •
        ∫ x in s, g (f x) ∂μHE[finrank ℝ T.direction] := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [eq_empty_of_forall_notMem fun x hx ↦ hT.false ⟨x, hs hx⟩]
  have hs' : s ⊆ range (Subtype.val : T → P) := by rwa [Subtype.range_coe]
  have hv : MeasurableEmbedding (Subtype.val : T → P) :=
    MeasurableEmbedding.subtypeVal T.isClosed_of_finiteDimensional.measurableSet
  have h := (f.comp T.subtype).setIntegral_euclideanHausdorffMeasure_image (Subtype.val ⁻¹' s) g
  rw [coe_comp, T.coe_subtype, image_comp, image_preimage_eq_of_subset hs', comp_linear,
    T.subtype_linear, ← LinearMap.domRestrict] at h
  rw [← restrict_restrict_of_subset hs', ← isometry_subtypeVal.map_euclideanHausdorffMeasure,
    hv.restrict_map, hv.integral_map]
  simpa only [Function.comp_apply] using h

/-- Equality of integrals for intrinsic volume on a simplex is invariant under
affine change of variables, including for a simplex of positive codimension. -/
theorem Affine.Simplex.setIntegral_comp_affineEquiv_eq_iff {n : ℕ} (K : Simplex ℝ P n)
    (e : P ≃ᵃ[ℝ] Q) (u v : Q → G) :
    (∫ x in K.closedInterior, u (e x) ∂μHE[n]) = (∫ x in K.closedInterior, v (e x) ∂μHE[n]) ↔
      (∫ y in e '' K.closedInterior, u y ∂μHE[n]) =
        ∫ y in e '' K.closedInterior, v y ∂μHE[n] := by
  let T := affineSpan ℝ (range K.points)
  have hdim : finrank ℝ T.direction = n := by
    unfold T
    rw [direction_affineSpan, K.independent.finrank_vectorSpan (Fintype.card_fin _)]
  have hs : K.closedInterior ⊆ T := closedInterior_subset_affineSpan
  have hdet : (e.linear.toLinearMap.domRestrict T.direction).normDet ≠ 0 := by
    apply (LinearMap.normDet_ne_zero_tfae _ |>.out 1 5).mpr
    intro x y h
    rw [LinearMap.domRestrict_apply, LinearMap.domRestrict_apply, LinearEquiv.coe_toLinearMap] at h
    exact Subtype.ext (e.linear.injective h)
  have h := e.toAffineMap.setIntegral_euclideanHausdorffMeasure_image_of_subset (G := G) hs
  rw [AffineEquiv.coe_toAffineMap, AffineEquiv.linear_toAffineMap, hdim] at h
  rw [h u, h v, smul_right_inj hdet]
