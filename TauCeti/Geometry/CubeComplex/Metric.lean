/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.CubeComplex.Basic
public import TauCeti.Topology.MetricSpace.StringDist
import TauCeti.Algebra.BigOperators.Finset.WeightedCauchySchwarz

/-!
# The ℓ² and ℓ¹ string pseudometrics of a cube complex

The distance on the cubes of a cube complex induces a string pseudometric on its space: the
infimum of the lengths of the finite sequences of segments in cubes that join two points. The
Euclidean distance on the cubes gives the `ℓ²` pseudometric `d₂`, and the distance
`∑ i, |a i - b i|` gives the `ℓ¹` pseudometric `d₁`. Both take the value `∞` between points joined
by no string.

In a cube complex of dimension at most `n`, with `n ≥ 1`, they satisfy `d₂ ≤ d₁ ≤ √n * d₂`. The
factor `√n` is attained at opposite vertices of a cube. Both make the complex a length space, and
both topologies are coarser than the weak topology. To keep the weak topology on
`TauCeti.CubeComplex.Space`, the pseudometrics are instances on type synonyms.

## Main definitions

* `TauCeti.CubeComplex.cubeEll1Dist`: the `ℓ¹` distance on a unit cube.
* `TauCeti.CubeComplex.ell2Dist`, `TauCeti.CubeComplex.ell1Dist`: the string pseudometrics `d₂` and
  `d₁` of a cube complex.
* `TauCeti.CubeComplex.Ell2Space`, `TauCeti.CubeComplex.Ell1Space`: the space of a cube complex as
  an extended pseudometric space for `d₂` and for `d₁`.

## Main statements

* `TauCeti.CubeComplex.ell2Dist_le_ell1Dist` and
  `TauCeti.CubeComplex.ell1Dist_le_sqrt_mul_ell2Dist`: the inequalities `d₂ ≤ d₁ ≤ √n * d₂`.
* `TauCeti.CubeComplex.continuous_toEll2Space`, `TauCeti.CubeComplex.continuous_toEll1Space`: the
  identity from the weak topology to each metric topology is continuous.
* `TauCeti.CubeComplex.ell2Dist_disjointCubes`, `TauCeti.CubeComplex.ell1Dist_disjointCubes`: with
  no gluing, the string pseudometrics restrict to the distances of the cubes.

## References

* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer (1999),
  Chapter I.7.
* Z. Munro, *Random groups are not n-cubulated*, Duke Math. J. 174 (2025), Section 2.2.
-/

public section

noncomputable section

open Set
open scoped ENNReal unitInterval

universe u

namespace TauCeti.CubeComplex

variable {k : ℕ}

/-! ### The ℓ¹ distance on a cube -/

/-- The `ℓ¹` distance `∑ i, |a i - b i|` on the unit cube, as an extended nonnegative real. -/
def cubeEll1Dist (a b : unitCube k) : ℝ≥0∞ :=
  ∑ i, edist (a.val i) (b.val i)

theorem cubeEll1Dist_def (a b : unitCube k) :
    cubeEll1Dist a b = ∑ i, edist (a.val i) (b.val i) := (rfl)

theorem cubeEll1Dist_eq_ofReal (a b : unitCube k) :
    cubeEll1Dist a b = ENNReal.ofReal (∑ i, |a.val i - b.val i|) := by
  simp [cubeEll1Dist, edist_dist, Real.dist_eq, ENNReal.ofReal_sum_of_nonneg]

@[simp]
theorem cubeEll1Dist_self (a : unitCube k) : cubeEll1Dist a a = 0 := by simp [cubeEll1Dist]

theorem cubeEll1Dist_comm (a b : unitCube k) : cubeEll1Dist a b = cubeEll1Dist b a := by
  simp [cubeEll1Dist, edist_comm]

theorem cubeEll1Dist_triangle (a b c : unitCube k) :
    cubeEll1Dist a c ≤ cubeEll1Dist a b + cubeEll1Dist b c := by
  rw [cubeEll1Dist, cubeEll1Dist, cubeEll1Dist, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ edist_triangle _ _ _

theorem cubeEll1Dist_ne_top (a b : unitCube k) : cubeEll1Dist a b ≠ ∞ := by
  simp [cubeEll1Dist_eq_ofReal]

/-- The Euclidean distance on a cube is at most the `ℓ¹` distance. -/
theorem edist_le_cubeEll1Dist (a b : unitCube k) : edist a b ≤ cubeEll1Dist a b := by
  rw [cubeEll1Dist_eq_ofReal, edist_dist, Subtype.dist_eq, EuclideanSpace.dist_eq]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2
    ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩)
  simpa [Real.dist_eq] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ ↦ abs_nonneg (a.val i - b.val i)

/-- The `ℓ¹` distance on `[0,1]^k` is at most `√k` times the Euclidean distance. -/
theorem cubeEll1Dist_le_sqrt_mul_edist (a b : unitCube k) :
    cubeEll1Dist a b ≤ ENNReal.ofReal √k * edist a b := by
  rw [cubeEll1Dist_eq_ofReal, edist_dist, Subtype.dist_eq, EuclideanSpace.dist_eq,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa [Real.dist_eq] using
    Finset.univ.sum_abs_le_sqrt_card_mul_sqrt_sum_sq fun i ↦ a.val i - b.val i

/-- Opposite vertices of `[0,1]^k` are at `ℓ¹` distance `k`. -/
theorem cubeEll1Dist_cubeVertex_not (v : Fin k → Bool) :
    cubeEll1Dist (cubeVertex v) (cubeVertex fun i ↦ !v i) = k := by
  have h (i : Fin k) : edist ((cubeVertex v).val i) ((cubeVertex fun i ↦ !v i).val i) = 1 := by
    cases hv : v i <;> simp [hv, edist_dist]
  simp only [cubeEll1Dist, h]
  simp

/-- Opposite vertices of `[0,1]^k` are at Euclidean distance `√k`, so the factor `√k` in
`TauCeti.CubeComplex.cubeEll1Dist_le_sqrt_mul_edist` is optimal. -/
theorem edist_cubeVertex_not (v : Fin k → Bool) :
    edist (cubeVertex v) (cubeVertex fun i ↦ !v i) = ENNReal.ofReal √k := by
  have h (i : Fin k) : dist ((cubeVertex v).val i) ((cubeVertex fun i ↦ !v i).val i) = 1 := by
    cases hv : v i <;> simp [hv]
  rw [edist_dist, Subtype.dist_eq, EuclideanSpace.dist_eq]
  simp only [h]
  simp

/-- The segment from `a` to `b` in the unit cube, parametrised by `[0,1]`. -/
private def cubeSegment (a b : unitCube k) (t : I) : unitCube k :=
  ⟨AffineMap.lineMap a.val b.val (t : ℝ), (convex_unitCube k).lineMap_mem a.property b.property
    t.property⟩

private theorem cubeSegment_zero (a b : unitCube k) : cubeSegment a b 0 = a := by
  simp [cubeSegment]

private theorem cubeSegment_one (a b : unitCube k) : cubeSegment a b 1 = b := by
  simp [cubeSegment]

private theorem edist_cubeSegment_le (a b : unitCube k) (s t : I) :
    edist (cubeSegment a b s) (cubeSegment a b t) ≤ edist a b * edist s t := by
  simp only [cubeSegment, Subtype.edist_eq]
  rw [eDist_nnDist a.val]
  exact lipschitzWith_lineMap (𝕜 := ℝ) a.val b.val s t

private theorem cubeEll1Dist_cubeSegment_le (a b : unitCube k) (s t : I) :
    cubeEll1Dist (cubeSegment a b s) (cubeSegment a b t) ≤ cubeEll1Dist a b * edist s t := by
  rw [cubeEll1Dist, cubeEll1Dist, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi (r : I) : (cubeSegment a b r).val i = AffineMap.lineMap (a.val i) (b.val i) (r : ℝ) := by
    simp [cubeSegment, AffineMap.lineMap_apply]
  rw [hi, hi, Subtype.edist_eq, eDist_nnDist (a.val i)]
  exact lipschitzWith_lineMap (𝕜 := ℝ) (a.val i) (b.val i) s t

/-! ### The string pseudometrics -/

variable (X : CubeComplex.{u})

/-- The `ℓ²` string pseudometric of a cube complex: the string pseudometric of the Euclidean
distance on the cubes. -/
def ell2Dist : X.Space → X.Space → ℝ≥0∞ :=
  stringDist X.proj fun _ a b ↦ edist a b

/-- The `ℓ¹` string pseudometric of a cube complex: the string pseudometric of the `ℓ¹` distance on
the cubes. -/
def ell1Dist : X.Space → X.Space → ℝ≥0∞ :=
  stringDist X.proj fun _ ↦ cubeEll1Dist

variable {X}

theorem ell2Dist_def (x y : X.Space) :
    X.ell2Dist x y = stringDist X.proj (fun _ a b ↦ edist a b) x y := (rfl)

theorem ell1Dist_def (x y : X.Space) :
    X.ell1Dist x y = stringDist X.proj (fun _ ↦ cubeEll1Dist) x y := (rfl)

/-- The `ℓ²` string pseudometric is at most the `ℓ¹` string pseudometric. -/
theorem ell2Dist_le_ell1Dist (x y : X.Space) : X.ell2Dist x y ≤ X.ell1Dist x y :=
  stringDist_mono (fun _ ↦ edist_le_cubeEll1Dist) x y

/-- In a cube complex of dimension at most `n`, with `n ≥ 1`, the `ℓ¹` string pseudometric is at
most `√n` times the `ℓ²` string pseudometric. For `n = 0` this fails, by
`TauCeti.CubeComplex.ell1Dist_disjointCubes_of_ne`: distinct points of a complex of vertices are
at distance `∞`, while `√0 * ∞ = 0`. -/
theorem ell1Dist_le_sqrt_mul_ell2Dist {n : ℕ} (hn : n ≠ 0) (hX : X.dimension ≤ n)
    (x y : X.Space) : X.ell1Dist x y ≤ ENNReal.ofReal √n * X.ell2Dist x y := by
  refine stringDist_le_mul_stringDist (by simpa using hn.bot_lt) ENNReal.ofReal_ne_top
    (fun i a b ↦ (cubeEll1Dist_le_sqrt_mul_edist a b).trans ?_) x y
  gcongr
  exact_mod_cast dimension_le_iff.1 hX i

/-! ### The metric spaces -/

variable (X) in
/-- The space of a cube complex with its `ℓ²` string pseudometric, which induces a coarser topology
than the weak topology of `TauCeti.CubeComplex.Space` in general. -/
def Ell2Space : Type u := X.Space

variable (X) in
/-- The space of a cube complex with its `ℓ¹` string pseudometric, which induces a coarser topology
than the weak topology of `TauCeti.CubeComplex.Space` in general. -/
def Ell1Space : Type u := X.Space

/-- The identity from the space of a cube complex to the same space with its `ℓ²` string
pseudometric. -/
def toEll2Space : X.Space ≃ X.Ell2Space := Equiv.refl _

/-- The identity from the space of a cube complex to the same space with its `ℓ¹` string
pseudometric. -/
def toEll1Space : X.Space ≃ X.Ell1Space := Equiv.refl _

@[no_expose]
instance : PseudoEMetricSpace X.Ell2Space :=
  stringPseudoEMetricSpace X.proj _ fun _ ↦ edist_comm

@[no_expose]
instance : PseudoEMetricSpace X.Ell1Space :=
  stringPseudoEMetricSpace X.proj _ fun _ ↦ cubeEll1Dist_comm

@[simp]
theorem edist_toEll2Space (x y : X.Space) :
    edist (toEll2Space x) (toEll2Space y) = X.ell2Dist x y :=
  edist_stringPseudoEMetricSpace _ x y

@[simp]
theorem edist_toEll1Space (x y : X.Space) :
    edist (toEll1Space x) (toEll1Space y) = X.ell1Dist x y :=
  edist_stringPseudoEMetricSpace _ x y

/-- The map from a cube to a cube complex is `1`-Lipschitz for the `ℓ²` string pseudometric. -/
theorem lipschitzWith_toEll2Space_proj (i : X.Index) :
    LipschitzWith 1 fun a : unitCube (X.dim i) ↦ toEll2Space (X.proj ⟨i, a⟩) := fun a b ↦ by
  rw [edist_toEll2Space, ENNReal.coe_one, one_mul]
  exact stringDist_apply_le (C := fun i ↦ unitCube (X.dim i)) i a b

/-- The map from a cube of dimension `k` with its Euclidean distance to a cube complex with its
`ℓ¹` string pseudometric is `√k`-Lipschitz. -/
theorem lipschitzWith_toEll1Space_proj (i : X.Index) :
    LipschitzWith (√(X.dim i)).toNNReal
      fun a : unitCube (X.dim i) ↦ toEll1Space (X.proj ⟨i, a⟩) := fun a b ↦ by
  rw [edist_toEll1Space]
  exact (stringDist_apply_le (C := fun i ↦ unitCube (X.dim i)) i a b).trans
    (cubeEll1Dist_le_sqrt_mul_edist a b)

/-- The identity from the weak topology to the topology of the `ℓ²` string pseudometric is
continuous. -/
theorem continuous_toEll2Space : Continuous (toEll2Space (X := X)) :=
  X.isQuotientMap_proj.continuous_iff.2 <|
    continuous_sigma fun i ↦ (lipschitzWith_toEll2Space_proj i).continuous

/-- The identity from the weak topology to the topology of the `ℓ¹` string pseudometric is
continuous. -/
theorem continuous_toEll1Space : Continuous (toEll1Space (X := X)) :=
  X.isQuotientMap_proj.continuous_iff.2 <|
    continuous_sigma fun i ↦ (lipschitzWith_toEll1Space_proj i).continuous

/-- A cube complex with its `ℓ²` string pseudometric is a length space. -/
instance : IsLengthSpace X.Ell2Space :=
  isLengthSpace_of_edist_eq_stringDist (X := X.Ell2Space) (edist_stringPseudoEMetricSpace _)
    fun _ a b ↦
    ⟨cubeSegment a b, cubeSegment_zero a b, cubeSegment_one a b, edist_cubeSegment_le a b⟩

/-- A cube complex with its `ℓ¹` string pseudometric is a length space. -/
instance : IsLengthSpace X.Ell1Space :=
  isLengthSpace_of_edist_eq_stringDist (X := X.Ell1Space) (edist_stringPseudoEMetricSpace _)
    fun _ a b ↦
    ⟨cubeSegment a b, cubeSegment_zero a b, cubeSegment_one a b, cubeEll1Dist_cubeSegment_le a b⟩

/-! ### Disjoint unions of cubes -/

variable {ι : Type u} (dim : ι → ℕ)

/-- In a disjoint union of cubes the `ℓ²` string pseudometric is the Euclidean distance on each
cube. -/
@[simp]
theorem ell2Dist_disjointCubes (i : ι) (a b : unitCube (dim i)) :
    (disjointCubes dim).ell2Dist ((disjointCubes dim).proj ⟨i, a⟩)
      ((disjointCubes dim).proj ⟨i, b⟩) = edist a b :=
  stringDist_apply_of_injective (injective_proj_disjointCubes dim) edist_self edist_triangle a b

/-- In a disjoint union of cubes the `ℓ¹` string pseudometric is the `ℓ¹` distance on each cube. -/
@[simp]
theorem ell1Dist_disjointCubes (i : ι) (a b : unitCube (dim i)) :
    (disjointCubes dim).ell1Dist ((disjointCubes dim).proj ⟨i, a⟩)
      ((disjointCubes dim).proj ⟨i, b⟩) = cubeEll1Dist a b :=
  stringDist_apply_of_injective (injective_proj_disjointCubes dim) cubeEll1Dist_self
    cubeEll1Dist_triangle a b

/-- In a disjoint union of cubes, points of distinct cubes are at `ℓ²` string distance `∞`. -/
theorem ell2Dist_disjointCubes_of_ne {i j : ι} (hij : i ≠ j) (a : unitCube (dim i))
    (b : unitCube (dim j)) :
    (disjointCubes dim).ell2Dist ((disjointCubes dim).proj ⟨i, a⟩)
      ((disjointCubes dim).proj ⟨j, b⟩) = ∞ :=
  stringDist_eq_top_of_injective (injective_proj_disjointCubes dim) hij a b

/-- In a disjoint union of cubes, points of distinct cubes are at `ℓ¹` string distance `∞`. -/
theorem ell1Dist_disjointCubes_of_ne {i j : ι} (hij : i ≠ j) (a : unitCube (dim i))
    (b : unitCube (dim j)) :
    (disjointCubes dim).ell1Dist ((disjointCubes dim).proj ⟨i, a⟩)
      ((disjointCubes dim).proj ⟨j, b⟩) = ∞ :=
  stringDist_eq_top_of_injective (injective_proj_disjointCubes dim) hij a b

end TauCeti.CubeComplex
