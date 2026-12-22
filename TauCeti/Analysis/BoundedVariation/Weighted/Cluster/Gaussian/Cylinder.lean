/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian.Cylinder
import TauCeti.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Cylinders over Gaussian clusters

Let `ι : F → E` be a linear isometric embedding of finite-dimensional real inner product spaces.
The cylinder over a Gaussian cluster `Ω` of `F` is the Gaussian cluster of `E` with cells
`ι(Ω_i) ⊕ (range ι)ᗮ`, the preimages of the cells `Ω_i` under the adjoint `ι*`
(`TauCeti.Cluster.cylinder`). Its cells have the same Gaussian measures as those of `Ω`
(`TauCeti.Cluster.stdGaussian_cylinder_cell`, `TauCeti.Cluster.weightedMeasure_cylinder_cell`), and
it has the same total Gaussian perimeter (`TauCeti.Cluster.perimeter_cylinder`). So a Gaussian
cluster that depends on finitely many directions only has its measures and its perimeter computed
in the span of these directions; for the image of a cluster under an isometry onto `E` see
`TauCeti.Cluster.map`.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Cluster

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {q : ℕ}

/-- The adjoint of a linear isometric embedding pulls Lebesgue null sets back to null sets. -/
private theorem quasiMeasurePreserving_adjoint (ι : F →ₗᵢ[ℝ] E) :
    QuasiMeasurePreserving (LinearMap.adjoint ι.toLinearMap) volume volume :=
  LinearMap.quasiMeasurePreserving_of_surjective (LinearMap.adjoint ι.toLinearMap)
    (Function.LeftInverse.surjective (g := ι) (LinearMap.congr_fun ι.adjoint_comp_self')) _ _

/-- The **cylinder** over a Gaussian cluster `Ω` of `F` along a linear isometric embedding
`ι : F → E`: the Gaussian cluster of `E` whose cells are the preimages `ι(Ω_i) ⊕ (range ι)ᗮ` of the
cells of `Ω` under the adjoint of `ι`. -/
def cylinder (ι : F →ₗᵢ[ℝ] E) (Ω : Cluster (gaussianWeight F) q) :
    Cluster (gaussianWeight E) q where
  cell i := LinearMap.adjoint ι.toLinearMap ⁻¹' Ω.cell i
  nullMeasurableSet_cell i :=
    (Ω.nullMeasurableSet_cell i).preimage (quasiMeasurePreserving_adjoint ι)
  pairwise_disjoint _ _ h := (Ω.pairwise_disjoint h).preimage _
  volume_compl_iUnion := by
    rw [← preimage_iUnion, ← preimage_compl]
    exact (quasiMeasurePreserving_adjoint ι).preimage_null Ω.volume_compl_iUnion
  weightedPerimeter_lt_top i := by
    rw [← gaussianPerimeter_def, ι.gaussianPerimeter_preimage_adjoint (Ω.nullMeasurableSet_cell i),
      gaussianPerimeter_def]
    exact Ω.weightedPerimeter_lt_top i

/-- The cells of the cylinder over a cluster. -/
@[simp]
theorem cylinder_cell (ι : F →ₗᵢ[ℝ] E) (Ω : Cluster (gaussianWeight F) q) (i : Fin q) :
    (Ω.cylinder ι).cell i = LinearMap.adjoint ι.toLinearMap ⁻¹' Ω.cell i :=
  (rfl)

/-- **The cells of the cylinder have the same Gaussian measures**, for the standard Gaussian. -/
theorem stdGaussian_cylinder_cell (ι : F →ₗᵢ[ℝ] E) (Ω : Cluster (gaussianWeight F) q)
    (i : Fin q) :
    stdGaussian E ((Ω.cylinder ι).cell i) = stdGaussian F (Ω.cell i) := by
  have hm : AEMeasurable (LinearMap.adjoint ι.toLinearMap) (stdGaussian E) :=
    (LinearMap.continuous_of_finiteDimensional _).aemeasurable
  rw [cylinder_cell, ← ι.map_adjoint_stdGaussian, Measure.map_apply₀ hm]
  rw [ι.map_adjoint_stdGaussian]
  exact (Ω.nullMeasurableSet_cell i).mono_ac Probability.stdGaussian_absolutelyContinuous_volume

/-- **The cells of the cylinder have the same Gaussian measures**, in terms of the weighted
measures of clusters. -/
theorem weightedMeasure_cylinder_cell (ι : F →ₗᵢ[ℝ] E) (Ω : Cluster (gaussianWeight F) q)
    (i : Fin q) :
    weightedMeasure (gaussianWeight E) ((Ω.cylinder ι).cell i) =
      weightedMeasure (gaussianWeight F) (Ω.cell i) := by
  simp only [weightedMeasure_def, withDensity_exp_neg_gaussianWeight, stdGaussian_cylinder_cell]

/-- **The cylinder over a cluster has the same total Gaussian perimeter.** -/
@[simp]
theorem perimeter_cylinder (ι : F →ₗᵢ[ℝ] E) (Ω : Cluster (gaussianWeight F) q) :
    (Ω.cylinder ι).perimeter = Ω.perimeter := by
  simp only [perimeter_def, cylinder_cell, ← gaussianPerimeter_def,
    ι.gaussianPerimeter_preimage_adjoint (Ω.nullMeasurableSet_cell _)]

end TauCeti.Cluster
