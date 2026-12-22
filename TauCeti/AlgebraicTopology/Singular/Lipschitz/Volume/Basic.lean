/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Basic
public import TauCeti.MeasureTheory.Integral.Hausdorff.FiberCardinality
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.Geometry.Convex.EuclideanWeightSimplex

/-!
# Volumes of Lipschitz singular simplices

Volume is the integral of the extended fiber cardinality against Euclidean-normalized
Hausdorff measure.
The Lipschitz volume bound follows from the corresponding estimate for integrated fiber counts.

-/

public section

noncomputable section

open CategoryTheory Convexity MeasureTheory Set WithLp
open scoped Simplicial NNReal ENNReal

universe u

namespace TauCeti.TopCat

open _root_.TopCat TauCeti.Convexity TauCeti.Convexity.StdSimplex


variable {Y Z : Type u} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [EMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {n : ℕ}

/-- The (n)-dimensional volume of a Lipschitz singular simplex counted with multiplicity. -/
def lipschitzSimplexVolume (σ : LipschitzSingularSimplex Y n) : ℝ≥0∞ :=
  ∫⁻ y, ((((of Y).toSSetObjEquiv _ σ.val) ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[n]

/-- The volume formula integrates the number of preimages against normalized Hausdorff measure. -/
theorem lipschitzSimplexVolume_def (σ : LipschitzSingularSimplex Y n) :
    lipschitzSimplexVolume σ =
      ∫⁻ y, ((((of Y).toSSetObjEquiv _ σ.val) ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[n] := by
  unfold lipschitzSimplexVolume
  rfl

/-- The multiplicity in the definition of volume is measurable. -/
theorem measurable_lipschitzSimplex_multiplicity (σ : LipschitzSingularSimplex Y n) :
    Measurable (fun y ↦ ((((of Y).toSSetObjEquiv _ σ.val) ⁻¹' {y}).encard : ℝ≥0∞)) :=
  ((of Y).toSSetObjEquiv _ σ.val).continuous.measurable_toENNReal_encard_fiber

/-- A Lipschitz bound in Euclidean barycentric coordinates bounds the simplex volume
by the domain's normalized Hausdorff measure times the Lipschitz constant to degree `n`. -/
theorem lipschitzSimplexVolume_le {K : ℝ≥0} (σ : LipschitzSingularSimplex Y n)
    (hK : LipschitzWithWeights K ((of Y).toSSetObjEquiv _ σ.val)) :
    lipschitzSimplexVolume σ ≤
      (K : ℝ≥0∞) ^ n * μHE[n] (euclideanWeightSimplex n) := by
  let e := euclideanWeightHomeomorph n
  let f := (of Y).toSSetObjEquiv _ σ.val
  let g := f ∘ e.symm
  let : CompactSpace (euclideanWeightSimplex n) := e.compactSpace
  have hg : LipschitzWith K g := by
    intro x y
    have h (z : euclideanWeightSimplex n) :
        toLp 2 (⇑(e.symm z).weights) = z.val := by
      rw [← euclideanWeightHomeomorph_val, e.apply_symm_apply]
    -- The subtype distance is the ambient distance between the weight vectors.
    change edist (f (e.symm x)) (f (e.symm y)) ≤ K * edist x.val y.val
    simpa only [h] using TauCeti.edist_le_mul_of_lipschitzWithWeights hK (e.symm x) (e.symm y)
  have he (y : Y) : (((g ∘ id) ⁻¹' {y}).encard : ℝ≥0∞) = ((f ⁻¹' {y}).encard : ℝ≥0∞) := by
    -- The composite preimage is the transport of the original fiber along the weight equivalence.
    change ((e.symm ⁻¹' (f ⁻¹' {y})).encard : ℝ≥0∞) = _
    rw [encard_preimage_of_bijective e.symm.bijective]
  have h := hg.lintegral_toENNReal_encard_fiber_comp_le continuous_id n
  simp_rw [he] at h
  rw [lintegral_toENNReal_encard_fiber_id] at h
  have hd :
      (μHE[n] : Measure (euclideanWeightSimplex n)) univ =
        μHE[n] (euclideanWeightSimplex n) := by
    rw [← isometry_subtypeVal.euclideanHausdorffMeasure_image, image_univ, Subtype.range_coe]
  rwa [hd] at h

/-- The volume of every Lipschitz simplex is finite. -/
theorem lipschitzSimplexVolume_lt_top (σ : LipschitzSingularSimplex Y n) :
    lipschitzSimplexVolume σ < ⊤ := by
  obtain ⟨K, hK⟩ := lipschitzWeights_iff.1
    ((mem_lipschitzSingularSubcomplex_iff Y _).1 σ.property)
  exact (lipschitzSimplexVolume_le σ hK).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (euclideanHausdorffMeasure_euclideanWeightSimplex_lt_top n))

/-- Postcomposing a Lipschitz (n)-simplex by a (K)-Lipschitz map increases its volume
by at most (K^n). -/
theorem _root_.LipschitzWith.lipschitzSimplexVolume_map_le {K : ℝ≥0} {g : Y → Z}
    (hg : LipschitzWith K g)
    (σ : LipschitzSingularSimplex Y n) :
    lipschitzSimplexVolume ((hg.lipschitzSingularSubcomplexMap).app _ σ) ≤
      (K : ℝ≥0∞) ^ n * lipschitzSimplexVolume σ := by
  unfold lipschitzSimplexVolume
  have h := congrArg (fun η ↦ η.app _ σ) (LipschitzWith.lipschitzSingularSubcomplexMap_ι hg)
  -- Evaluating the two simplicial composites gives the same underlying ordinary simplex.
  change ((hg.lipschitzSingularSubcomplexMap).app _ σ).val =
    (toSSet.map (ofHom ⟨g, hg.continuous⟩)).app _ σ.val at h
  rw [h, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
  exact hg.lintegral_toENNReal_encard_fiber_comp_le ((of Y).toSSetObjEquiv _ σ.val).continuous n

/-- The extended number of preimages of a point under a Lipschitz simplex. -/
def lipschitzSimplexMultiplicity (σ : LipschitzSingularSimplex Y n) (y : Y) : ℝ≥0∞ :=
  ((_root_.TopCat.of Y).toSSetObjEquiv _ σ.val ⁻¹' {y}).encard

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Multiplicity is the extended cardinality of the fiber. -/
theorem lipschitzSimplexMultiplicity_def (σ : LipschitzSingularSimplex Y n) (y : Y) :
    lipschitzSimplexMultiplicity σ y =
      (((_root_.TopCat.of Y).toSSetObjEquiv _ σ.val ⁻¹' {y}).encard : ℝ≥0∞) := (rfl)

/-- Normalized Hausdorff measure counted with the multiplicity of a simplex. -/
def lipschitzSimplexVolumeMeasure (σ : LipschitzSingularSimplex Y n) : Measure Y :=
  μHE[n].withDensity (lipschitzSimplexMultiplicity σ)

/-- The volume measure weights Hausdorff measure by the simplex multiplicity. -/
theorem lipschitzSimplexVolumeMeasure_def (σ : LipschitzSingularSimplex Y n) :
    lipschitzSimplexVolumeMeasure σ =
      μHE[n].withDensity (lipschitzSimplexMultiplicity σ) := (rfl)

/-- On a Borel set, simplex volume measure integrates the multiplicity over the set. -/
theorem lipschitzSimplexVolumeMeasure_apply (σ : LipschitzSingularSimplex Y n)
    {s : Set Y} (hs : MeasurableSet s) :
    lipschitzSimplexVolumeMeasure σ s =
      ∫⁻ y in s, lipschitzSimplexMultiplicity σ y ∂μHE[n] := by
  rw [lipschitzSimplexVolumeMeasure_def, withDensity_apply _ hs]

/-- The total volume measure of a simplex is its normalized volume with multiplicity. -/
@[simp]
theorem lipschitzSimplexVolumeMeasure_univ (σ : LipschitzSingularSimplex Y n) :
    lipschitzSimplexVolumeMeasure σ univ = lipschitzSimplexVolume σ := by
  rw [lipschitzSimplexVolumeMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lipschitzSimplexVolume_def]
  rfl

instance (σ : LipschitzSingularSimplex Y n) : IsFiniteMeasure (lipschitzSimplexVolumeMeasure σ) :=
  ⟨(lipschitzSimplexVolumeMeasure_univ σ).trans_lt (lipschitzSimplexVolume_lt_top σ)⟩

/-- The multiplicity is finite almost everywhere for normalized Hausdorff measure. -/
theorem ae_lipschitzSimplexMultiplicity_lt_top (σ : LipschitzSingularSimplex Y n) :
    ∀ᵐ y ∂μHE[n], lipschitzSimplexMultiplicity σ y < ⊤ := by
  have hmeas : Measurable (lipschitzSimplexMultiplicity σ) :=
    measurable_lipschitzSimplex_multiplicity σ
  apply ae_lt_top hmeas
  have h : (∫⁻ y, lipschitzSimplexMultiplicity σ y ∂μHE[n]) = lipschitzSimplexVolume σ :=
    (lipschitzSimplexVolume_def σ).symm
  rw [h]
  exact (lipschitzSimplexVolume_lt_top σ).ne

end TauCeti.TopCat
