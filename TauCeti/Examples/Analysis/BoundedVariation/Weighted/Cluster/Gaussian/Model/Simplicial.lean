/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Simplicial

/-!
# Checks: the standard basis as centres of a simplicial cluster

The standard basis vectors `e_0, …, e_{q−1}` of `EuclideanSpace ℝ (Fin q)` are at common distance
`√2` from each other. For them the embedding `ι(z) = (√2 / √2) Σ_k z_k e_k` of
`TauCeti.simplicialEmbedding` is the inclusion of the sum-zero hyperplane, and the apex
`TauCeti.simplicialApex` is `0`, because all the centres have norm `1`. So the strict Voronoi cell
of `e_i` is the set of points whose orthogonal projection onto the sum-zero hyperplane lies in the
canonical model cell `Ω^m_i`, the cone of points whose `i`-th coordinate is strictly largest.
-/

public section

noncomputable section

open Set TauCeti

namespace TauCeti.Examples.GaussianModelSimplicial

variable {q : ℕ}

/-- The standard basis vectors are at distance `√2` from each other. -/
theorem norm_single_sub_single {i j : Fin q} (hij : i ≠ j) :
    ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1‖ = √2 := by
  have h : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, EuclideanSpace.inner_single_left]
    simp [hij.symm]
    norm_num
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- For the standard basis the embedding `ι` is the inclusion of the sum-zero hyperplane. -/
theorem simplicialEmbedding_single (z : simplexTangent (Fin q)) :
    simplicialEmbedding (fun k => EuclideanSpace.single k (1 : ℝ)) √2 z = z := by
  rw [simplicialEmbedding_apply, div_self (Real.sqrt_ne_zero'.2 zero_lt_two), one_smul]
  ext k
  simp [Pi.single_apply]

/-- For the standard basis the apex is `0`: all the centres have norm `1`. -/
theorem simplicialApex_single :
    simplicialApex (fun k : Fin q => EuclideanSpace.single k (1 : ℝ)) √2 = 0 := by
  apply Subtype.ext
  ext k
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos k).ne'
  simp [simplicialApex_apply]
  field_simp
  ring

/-- The strict Voronoi cell of `e_i` is the preimage of the model cell `Ω^m_i` under the adjoint of
the inclusion of the sum-zero hyperplane. -/
example (i : Fin q) :
    strictVoronoiCell (fun k => EuclideanSpace.single k (1 : ℝ)) i =
      LinearMap.adjoint (simplicialEmbedding (fun k => EuclideanSpace.single k (1 : ℝ)) √2) ⁻¹'
        modelCell q i := by
  rw [strictVoronoiCell_eq_preimage_translatedModelCell (Real.sqrt_pos.2 zero_lt_two),
    simplicialApex_single, translatedModelCell_zero]

end TauCeti.Examples.GaussianModelSimplicial
