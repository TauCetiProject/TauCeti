/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Affine
public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Volume.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.AlgebraicTopology.Singular.Subdivision.Geometry
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Integral.FiberCardinality

/-!
# Volume under affine subdivision of Lipschitz simplices

When finitely many embedded affine pieces cover a simplex and the images of their pairwise
overlaps are null for `n`-dimensional Hausdorff measure, the volumes of the pieces sum to the
original volume. The formula counts repeated values with their fiber multiplicities and does
not depend on the orientation signs of the pieces.

The pieces of the barycentric subdivision are of this kind, since distinct pieces meet only on
their own boundary faces: at a common point, one of the last `n` barycentric coordinates with
respect to the vertices of the piece vanishes. So the volume of a Lipschitz simplex is the sum of
the volumes of the pieces of its barycentric subdivision.
-/

public section

noncomputable section

open CategoryTheory Convexity MeasureTheory Set
open scoped ENNReal Simplicial

namespace TauCeti.TopCat

variable {Y ι : Type*} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {n : ℕ}

/-- A finite affine covering by embedded pieces preserves the total simplex volume whenever
pairwise overlaps have Hausdorff-null image. -/
theorem sum_lipschitzSimplexVolume_lipschitzSimplexCompAffine [Fintype ι]
    (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌))
    (v : ι → Fin (n + 1) → StdSimplex ℝ (Fin (n + 1)))
    (hinj : ∀ i, Function.Injective (StdSimplex.continuousAffineMapMk (v i)))
    (hcover : (⋃ i, range (StdSimplex.continuousAffineMapMk (v i))) = univ)
    (hnull : ∀ i j, i ≠ j →
      μHE[n] (((_root_.TopCat.of Y).toSSetObjEquiv _ σ.val) ''
        (range (StdSimplex.continuousAffineMapMk (v i)) ∩
          range (StdSimplex.continuousAffineMapMk (v j)))) = 0) :
    ∑ i, lipschitzSimplexVolume (lipschitzSimplexCompAffine σ (v i)) =
      lipschitzSimplexVolume σ := by
  let f := (_root_.TopCat.of Y).toSSetObjEquiv _ σ.val
  let g (i : ι) := StdSimplex.continuousAffineMapMk (v i)
  have hfiber (i : ι) (y : Y) :
      ((f ∘ g i) ⁻¹' {y}).encard = (range (g i) ∩ f ⁻¹' {y}).encard := by
    rw [preimage_comp, ← (hinj i).encard_image, image_preimage_eq_range_inter]
  have hc (i : ι) :
      ⇑((_root_.TopCat.of Y).toSSetObjEquiv _ (lipschitzSimplexCompAffine σ (v i)).val) =
        f ∘ g i := by
    rw [toSSetObjEquiv_lipschitzSimplexCompAffine, ContinuousMap.coe_comp]
  have hm (i : ι) :
      AEMeasurable (fun y ↦ ((range (g i) ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[n] := by
    have h := measurable_lipschitzSimplex_multiplicity (lipschitzSimplexCompAffine σ (v i))
    simpa only [hc, hfiber] using h.aemeasurable (μ := μHE[n])
  calc
    ∑ i, lipschitzSimplexVolume (lipschitzSimplexCompAffine σ (v i)) =
        ∑ i, ∫⁻ y, ((range (g i) ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[n] := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [lipschitzSimplexVolume_def, hc, hfiber]
    _ = lipschitzSimplexVolume σ := by
      rw [← Measure.lintegral_toENNReal_encard_fiber_iUnion μHE[n] f (fun i ↦ range (g i)) hm
        hnull, hcover]
      simp only [univ_inter, lipschitzSimplexVolume_def, f]

/-- The image under a Lipschitz `n`-simplex of the parameters where one of the last `n`
barycentric coordinates vanishes is null for `n`-dimensional Hausdorff measure. -/
private theorem euclideanHausdorffMeasure_image_exists_weights_succ_eq_zero
    (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌)) :
    μHE[n] (((_root_.TopCat.of Y).toSSetObjEquiv _ σ.val) ''
      {x | ∃ i : Fin n, x.weights i.succ = 0}) = 0 := by
  let s : Set (fullSimplex n) := {t | ∃ i, t.val i = 0}
  have hs : μHE[n] s = 0 := by
    rw [← isometry_subtypeVal.euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    refine measure_mono_null (t := ⋃ i, (LinearMap.ker
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap :
        Set (EuclideanSpace ℝ (Fin n)))) ?_ (measure_iUnion_null fun i ↦ ?_)
    · rintro _ ⟨t, ⟨i, hi⟩, rfl⟩
      exact mem_iUnion.2 ⟨i, by simpa using hi⟩
    · refine Measure.addHaar_submodule _ _ fun h ↦ ?_
      have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap :=
        h ▸ Submodule.mem_top
      simp at hmem
  obtain ⟨K, hK⟩ := exists_lipschitzWith_simplexOnFull σ
  have hle := hK.lipschitzOnWith.euclideanHausdorffMeasure_image_le (s := s) n
  rw [hs, mul_zero] at hle
  refine measure_mono_null ?_ (nonpos_iff_eq_zero.1 hle)
  rintro _ ⟨x, ⟨i, hi⟩, rfl⟩
  refine ⟨(fullSimplexEquivStdSimplex n).symm x, ⟨i, ?_⟩, ?_⟩
  · rw [fullSimplexEquivStdSimplex_symm_apply, hi]
  · rw [simplexOnFull_apply, Homeomorph.apply_symm_apply]

/-- **Volume is additive under barycentric subdivision**: the volumes with multiplicity of the
pieces of the barycentric subdivision of a Lipschitz simplex add up to its volume. -/
theorem sum_lipschitzSimplexVolume_lipschitzSimplexCompAffine_vertex
    (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌)) :
    ∑ π : Equiv.Perm (Fin (n + 1)), lipschitzSimplexVolume
      (lipschitzSimplexCompAffine σ (BarycentricSubdivision.vertex π)) =
        lipschitzSimplexVolume σ := by
  refine sum_lipschitzSimplexVolume_lipschitzSimplexCompAffine σ _
    BarycentricSubdivision.continuousAffineMapMk_vertex_injective
    BarycentricSubdivision.iUnion_range_continuousAffineMapMk_vertex fun π τ hπτ ↦ ?_
  refine measure_mono_null ?_ (euclideanHausdorffMeasure_image_exists_weights_succ_eq_zero
    (lipschitzSimplexCompAffine σ (BarycentricSubdivision.vertex π)))
  rintro _ ⟨_, ⟨⟨x, rfl⟩, hx⟩, rfl⟩
  exact ⟨x,
    BarycentricSubdivision.exists_weights_succ_eq_zero_of_mem_range_continuousAffineMapMk_vertex
      hπτ x hx, by rw [toSSetObjEquiv_lipschitzSimplexCompAffine, ContinuousMap.comp_apply]⟩

end TauCeti.TopCat
