/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.CubeComplex.Metric
public import Mathlib.Topology.EMetricSpace.Diam

/-!
# Diameters of cubes in the string pseudometrics

Gluing may shorten distances. The image of a `k`-cube has diameter at most `k` for the
`ℓ¹` string pseudometric and at most `√k` for `ℓ²`. In a disjoint union of cubes both bounds
are attained by opposite vertices.
-/

public section

open Set
open scoped ENNReal

universe u

namespace TauCeti.CubeComplex

variable {k : ℕ}

/-- The `ℓ¹` distance on a unit cube is bounded by its dimension. -/
theorem cubeEll1Dist_le_dim (a b : unitCube k) : cubeEll1Dist a b ≤ k := by
  rw [cubeEll1Dist_eq_sum]
  calc
    _ ≤ ∑ _ : Fin k, (1 : ℝ≥0∞) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [edist_dist]
      simpa using ENNReal.ofReal_le_ofReal
        (Real.dist_le_of_mem_Icc_01 (coord_mem_Icc a i) (coord_mem_Icc b i))
    _ = k := by simp

/-- The Euclidean distance on a unit cube is bounded by the square root of its dimension. -/
theorem edist_unitCube_le_sqrt (a b : unitCube k) : edist a b ≤ ENNReal.ofReal √k := by
  rw [edist_dist, Subtype.dist_eq, EuclideanSpace.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin k, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ pow_le_one₀ dist_nonneg
        (Real.dist_le_of_mem_Icc_01 (coord_mem_Icc a i) (coord_mem_Icc b i))
    _ = k := by simp

variable {X : CubeComplex.{u}}

/-- Diameter bound for the image of a cube in the `ℓ¹` string pseudometric. -/
theorem ediam_range_toEll1Space_proj_le (i : X.Index) :
    Metric.ediam (range fun a : unitCube (X.dim i) ↦
      toEll1Space (X := X) (X.proj ⟨i, a⟩)) ≤ X.dim i := by
  apply Metric.ediam_le
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [edist_toEll1Space]
  exact (ell1Dist_proj_le i a b).trans (cubeEll1Dist_le_dim a b)

/-- Diameter bound for the image of a cube in the `ℓ²` string pseudometric. -/
theorem ediam_range_toEll2Space_proj_le (i : X.Index) :
    Metric.ediam (range fun a : unitCube (X.dim i) ↦
      toEll2Space (X := X) (X.proj ⟨i, a⟩)) ≤ ENNReal.ofReal √(X.dim i) := by
  apply Metric.ediam_le
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [edist_toEll2Space]
  exact (ell2Dist_proj_le i a b).trans (edist_unitCube_le_sqrt a b)

private theorem ediam_range_of_opposite_vertices {Y : Type u} [PseudoEMetricSpace Y]
    {f : unitCube k → Y} {d : ℝ≥0∞} (hle : Metric.ediam (range f) ≤ d)
    (v : Fin k → Bool) (h : d ≤ edist (f (cubeVertex v)) (f (cubeVertex fun i ↦ !v i))) :
    Metric.ediam (range f) = d :=
  le_antisymm hle (h.trans (Metric.edist_le_ediam_of_mem (mem_range_self _)
    (mem_range_self _)))

variable {ι : Type u} (dim : ι → ℕ)

/-- In a disjoint union the `ℓ¹` diameter of each cube is its dimension. -/
theorem ediam_range_toEll1Space_proj_disjointCubes (i : ι) :
    Metric.ediam (range fun a : unitCube (dim i) ↦
      toEll1Space (X := disjointCubes dim) ((disjointCubes dim).proj ⟨i, a⟩)) =
        dim i := by
  refine ediam_range_of_opposite_vertices (ediam_range_toEll1Space_proj_le
    (X := disjointCubes dim) i) (fun _ ↦ false) ?_
  rw [edist_toEll1Space, ell1Dist_disjointCubes, cubeEll1Dist_cubeVertex_not]

/-- In a disjoint union the `ℓ²` diameter of each cube is the square root of its dimension. -/
theorem ediam_range_toEll2Space_proj_disjointCubes (i : ι) :
    Metric.ediam (range fun a : unitCube (dim i) ↦
      toEll2Space (X := disjointCubes dim) ((disjointCubes dim).proj ⟨i, a⟩)) =
        ENNReal.ofReal √(dim i) := by
  refine ediam_range_of_opposite_vertices (ediam_range_toEll2Space_proj_le
    (X := disjointCubes dim) i) (fun _ ↦ false) ?_
  rw [edist_toEll2Space, ell2Dist_disjointCubes, edist_cubeVertex_not]

end TauCeti.CubeComplex
