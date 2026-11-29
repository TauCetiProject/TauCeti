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

This is the multiplicity formulation of GeometricCurrents §G3a.
-/

public section

noncomputable section

open CategoryTheory Convexity MeasureTheory Set WithLp
open scoped Simplicial NNReal ENNReal

universe u

namespace TopCat

open TauCeti.TopCat TauCeti.Convexity.StdSimplex

/-- A native Lipschitz singular simplex of degree `n` in an extended metric space. -/
abbrev LipschitzSingularSimplex (Y : Type u) [PseudoEMetricSpace Y] (n : ℕ) :=
  (lipschitzSingularSubcomplex Y).toSSet _⦋n⦌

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
      (K : ℝ≥0∞) ^ n * μHE[n] (StdSimplex.euclideanWeightSimplex n) := by
  let e := StdSimplex.euclideanWeightHomeomorph n
  let f := (of Y).toSSetObjEquiv _ σ.val
  let g := f ∘ e.symm
  let : CompactSpace (StdSimplex.euclideanWeightSimplex n) := e.compactSpace
  have hg : LipschitzWith K g := by
    intro x y
    have h (z : StdSimplex.euclideanWeightSimplex n) :
        toLp 2 (⇑(e.symm z).weights) = z.val := by
      rw [← StdSimplex.euclideanWeightHomeomorph_val, e.apply_symm_apply]
    -- The subtype distance is the ambient distance between the weight vectors.
    change edist (f (e.symm x)) (f (e.symm y)) ≤ K * edist x.val y.val
    simpa only [h] using TauCeti.edist_le_mul_of_lipschitzWithWeights hK (e.symm x) (e.symm y)
  have he (y : Y) : (((g ∘ id) ⁻¹' {y}).encard : ℝ≥0∞) = ((f ⁻¹' {y}).encard : ℝ≥0∞) := by
    change ((e.symm ⁻¹' (f ⁻¹' {y})).encard : ℝ≥0∞) = _
    rw [encard_preimage_of_bijective e.symm.bijective]
  have h := hg.lintegral_toENNReal_encard_fiber_comp_le continuous_id n
  simp_rw [he] at h
  rw [lintegral_toENNReal_encard_fiber_id] at h
  have hd :
      (μHE[n] : Measure (StdSimplex.euclideanWeightSimplex n)) univ =
        μHE[n] (StdSimplex.euclideanWeightSimplex n) := by
    rw [← isometry_subtypeVal.euclideanHausdorffMeasure_image, image_univ, Subtype.range_coe]
  rwa [hd] at h

/-- The volume of every Lipschitz simplex is finite. -/
theorem lipschitzSimplexVolume_lt_top (σ : LipschitzSingularSimplex Y n) :
    lipschitzSimplexVolume σ < ⊤ := by
  obtain ⟨K, hK⟩ := lipschitzWeights_iff.1
    ((mem_lipschitzSingularSubcomplex_iff Y _).1 σ.property)
  exact (lipschitzSimplexVolume_le σ hK).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (StdSimplex.euclideanHausdorffMeasure_euclideanWeightSimplex_lt_top n))

/-- Postcomposing a Lipschitz (n)-simplex by a (K)-Lipschitz map increases its volume
by at most (K^n). -/
theorem lipschitzSimplexVolume_map_le {K : ℝ≥0} {g : Y → Z} (hg : LipschitzWith K g)
    (σ : LipschitzSingularSimplex Y n) :
    lipschitzSimplexVolume ((hg.lipschitzSingularSubcomplexMap).app _ σ) ≤
      (K : ℝ≥0∞) ^ n * lipschitzSimplexVolume σ := by
  unfold lipschitzSimplexVolume
  have h := congrArg (fun η ↦ η.app _ σ) (LipschitzWith.lipschitzSingularSubcomplexMap_ι hg)
  change ((hg.lipschitzSingularSubcomplexMap).app _ σ).val =
    (toSSet.map (ofHom ⟨g, hg.continuous⟩)).app _ σ.val at h
  rw [h, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
  exact hg.lintegral_toENNReal_encard_fiber_comp_le ((of Y).toSSetObjEquiv _ σ.val).continuous n

end TopCat
