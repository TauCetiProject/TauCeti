/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.CubeComplex.Basic
public import TauCeti.Topology.MetricSpace.Gluing.StringDist
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Geometry.CubeComplex.FaceIsometry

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
* `IsometryEquiv.cubeEll1Dist_eq`: isometric equivalences between faces of cubes for the Euclidean
  distance preserve the `ℓ¹` distance.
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

/-- The `ℓ¹` distance `∑ i, |a i - b i|` on the unit cube, as an extended nonnegative real: the
distance of the points in `PiLp 1`. -/
def cubeEll1Dist (a b : unitCube k) : ℝ≥0∞ :=
  edist (WithLp.toLp 1 (WithLp.ofLp a.val)) (WithLp.toLp 1 (WithLp.ofLp b.val))

theorem cubeEll1Dist_def (a b : unitCube k) :
    cubeEll1Dist a b =
      edist (WithLp.toLp 1 (WithLp.ofLp a.val)) (WithLp.toLp 1 (WithLp.ofLp b.val)) := (rfl)

theorem cubeEll1Dist_eq_sum (a b : unitCube k) :
    cubeEll1Dist a b = ∑ i, edist (a.val i) (b.val i) :=
  PiLp.edist_eq_of_L1 _ _

theorem cubeEll1Dist_eq_ofReal (a b : unitCube k) :
    cubeEll1Dist a b = ENNReal.ofReal (∑ i, |a.val i - b.val i|) := by
  simp [cubeEll1Dist, edist_dist, PiLp.dist_eq_of_L1, Real.dist_eq]

@[simp]
theorem cubeEll1Dist_self (a : unitCube k) : cubeEll1Dist a a = 0 := edist_self _

theorem cubeEll1Dist_comm (a b : unitCube k) : cubeEll1Dist a b = cubeEll1Dist b a :=
  edist_comm _ _

theorem cubeEll1Dist_triangle (a b c : unitCube k) :
    cubeEll1Dist a c ≤ cubeEll1Dist a b + cubeEll1Dist b c := edist_triangle _ _ _

/-- The `ℓ¹` distance on a cube separates points. -/
@[simp]
theorem cubeEll1Dist_eq_zero_iff {a b : unitCube k} : cubeEll1Dist a b = 0 ↔ a = b := by
  rw [cubeEll1Dist, edist_eq_zero, (WithLp.toLp_injective 1).eq_iff,
    (WithLp.ofLp_injective 2).eq_iff, Subtype.val_inj]

@[simp]
theorem cubeEll1Dist_ne_top (a b : unitCube k) : cubeEll1Dist a b ≠ ∞ := edist_ne_top _ _

/-- The Euclidean distance on a cube is at most the `ℓ¹` distance. -/
theorem edist_le_cubeEll1Dist (a b : unitCube k) : edist a b ≤ cubeEll1Dist a b := by
  rw [cubeEll1Dist_eq_ofReal, Subtype.edist_eq, edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_le_sum_norm (a.val - b.val)

/-- The `ℓ¹` distance on `[0,1]^k` is at most `√k` times the Euclidean distance. -/
theorem cubeEll1Dist_le_sqrt_mul_edist (a b : unitCube k) :
    cubeEll1Dist a b ≤ ENNReal.ofReal √k * edist a b := by
  rw [cubeEll1Dist_eq_ofReal, Subtype.edist_eq, edist_dist, dist_eq_norm,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, Fintype.card_fin] using
    PiLp.sum_norm_le_sqrt_card_mul_norm (a.val - b.val)

/-- The `ℓ¹` distance of two vertices of a cube is the number of coordinates in which they
differ. -/
@[simp]
theorem cubeEll1Dist_cubeVertex (v w : Fin k → Bool) :
    cubeEll1Dist (cubeVertex v) (cubeVertex w) = hammingDist v w := by
  have h (i : Fin k) : edist ((cubeVertex v).val i) ((cubeVertex w).val i) =
      if v i ≠ w i then 1 else 0 := by
    cases hv : v i <;> cases hw : w i <;> simp [hv, hw, edist_dist]
  rw [cubeEll1Dist_eq_sum, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_boole, hammingDist]

/-- The projection of a vertex `v` of the cube onto a face, which replaces the fixed coordinates of
the face in `v`, lies on an `ℓ¹`-shortest route from `v` to any point `a` of the face. In particular
no point of the face is nearer to `v` than the projection for the `ℓ¹` distance. -/
theorem hammingDist_getD_add_cubeEll1Dist {f : Fin k → Option Bool} {a : unitCube k}
    (ha : a ∈ cubeFace f) (v : Fin k → Bool) :
    hammingDist v (fun l ↦ (f l).getD (v l)) +
      cubeEll1Dist (cubeVertex fun l ↦ (f l).getD (v l)) a = cubeEll1Dist (cubeVertex v) a := by
  rw [← cubeEll1Dist_cubeVertex]
  simp only [cubeEll1Dist_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases hl : f l with - | c
  · simp [hl]
  · simp [hl, mem_cubeFace.1 ha l c hl]

/-- Opposite vertices of `[0,1]^k` are at `ℓ¹` distance `k`. -/
theorem cubeEll1Dist_cubeVertex_not (v : Fin k → Bool) :
    cubeEll1Dist (cubeVertex v) (cubeVertex fun i ↦ !v i) = k := by
  simp [hammingDist]

/-- Opposite vertices of `[0,1]^k` are at Euclidean distance `√k`, so the factor `√k` in
`TauCeti.CubeComplex.cubeEll1Dist_le_sqrt_mul_edist` is optimal. -/
theorem edist_cubeVertex_not (v : Fin k → Bool) :
    edist (cubeVertex v) (cubeVertex fun i ↦ !v i) = ENNReal.ofReal √k := by
  rw [edist_dist, ← Real.sqrt_sq dist_nonneg, dist_sq_cubeVertex]
  simp [hammingDist]

/-- An isometric equivalence between faces of cubes for the Euclidean distance preserves the `ℓ¹`
distance. -/
theorem _root_.IsometryEquiv.cubeEll1Dist_eq {m : ℕ} {f : Fin k → Option Bool}
    {g : Fin m → Option Bool} (h : cubeFace f ≃ᵢ cubeFace g) (a b : cubeFace f) :
    cubeEll1Dist (h a).val (h b).val = cubeEll1Dist a.val b.val := by
  -- Only the free coordinates contribute to the `ℓ¹` distance of two points of a face.
  have key {n : ℕ} {e : Fin n → Option Bool} (x y : cubeFace e) : cubeEll1Dist x.val y.val =
      ∑ i : {i // e i = none}, edist (x.val.val i) (y.val.val i) := by
    rw [cubeEll1Dist_eq_sum]
    refine (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun i hi ↦ ?_)
      fun _ ↦ rfl).symm
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
    rw [mem_cubeFace.1 x.property i c hc, mem_cubeFace.1 y.property i c hc, edist_self]
  obtain ⟨e, s, he⟩ := h.exists_freeCoords_equiv
  rw [key, key, ← e.sum_comp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [he, he]
  cases s l <;> simp

private theorem cubeEll1Dist_convexSegment_le (a b : unitCube k) (s t : I) :
    cubeEll1Dist ((unitCube k).convexSegment (convex_unitCube k) a b s)
      ((unitCube k).convexSegment (convex_unitCube k) a b t) ≤ cubeEll1Dist a b * edist s t := by
  have h (r : I) : WithLp.toLp 1
      (WithLp.ofLp ((unitCube k).convexSegment (convex_unitCube k) a b r).val) =
      AffineMap.lineMap (WithLp.toLp 1 (WithLp.ofLp a.val)) (WithLp.toLp 1 (WithLp.ofLp b.val))
        (r : ℝ) := by
    simp [AffineMap.lineMap_apply]
  rw [cubeEll1Dist, cubeEll1Dist, h, h, eDist_nnDist (WithLp.toLp 1 (WithLp.ofLp a.val))]
  exact lipschitzWith_lineMap (𝕜 := ℝ) _ _ s t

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

@[simp]
theorem ell2Dist_self (x : X.Space) : X.ell2Dist x x = 0 := stringDist_self x

@[simp]
theorem ell1Dist_self (x : X.Space) : X.ell1Dist x x = 0 := stringDist_self x

theorem ell2Dist_comm (x y : X.Space) : X.ell2Dist x y = X.ell2Dist y x :=
  stringDist_comm (fun _ ↦ edist_comm) x y

theorem ell1Dist_comm (x y : X.Space) : X.ell1Dist x y = X.ell1Dist y x :=
  stringDist_comm (fun _ ↦ cubeEll1Dist_comm) x y

theorem ell2Dist_triangle (x y z : X.Space) :
    X.ell2Dist x z ≤ X.ell2Dist x y + X.ell2Dist y z := stringDist_triangle x y z

theorem ell1Dist_triangle (x y z : X.Space) :
    X.ell1Dist x z ≤ X.ell1Dist x y + X.ell1Dist y z := stringDist_triangle x y z

/-- The `ℓ²` string pseudometric is at most the Euclidean distance on each cube. -/
theorem ell2Dist_proj_le (i : X.Index) (a b : unitCube (X.dim i)) :
    X.ell2Dist (X.proj ⟨i, a⟩) (X.proj ⟨i, b⟩) ≤ edist a b :=
  stringDist_apply_le (C := fun i ↦ unitCube (X.dim i)) i a b

/-- The `ℓ¹` string pseudometric is at most the `ℓ¹` distance on each cube. -/
theorem ell1Dist_proj_le (i : X.Index) (a b : unitCube (X.dim i)) :
    X.ell1Dist (X.proj ⟨i, a⟩) (X.proj ⟨i, b⟩) ≤ cubeEll1Dist a b :=
  stringDist_apply_le (C := fun i ↦ unitCube (X.dim i)) i a b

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
  exact ell2Dist_proj_le i a b

/-- The map from a cube of dimension `k` with its Euclidean distance to a cube complex with its
`ℓ¹` string pseudometric is `√k`-Lipschitz. -/
theorem lipschitzWith_toEll1Space_proj (i : X.Index) :
    LipschitzWith (√(X.dim i)).toNNReal
      fun a : unitCube (X.dim i) ↦ toEll1Space (X.proj ⟨i, a⟩) := fun a b ↦ by
  rw [edist_toEll1Space, ENNReal.ofNNReal_toNNReal]
  exact (ell1Dist_proj_le i a b).trans (cubeEll1Dist_le_sqrt_mul_edist a b)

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
    fun _ a b _ ↦
    ⟨fun t ↦ convexSegment _ (convex_unitCube _) a b t, by simp, by simp, fun s t ↦ by
      rw [eDist_nnDist a, Subtype.edist_eq s]
      exact lipschitzWith_convexSegment _ (convex_unitCube _) a b s t⟩

/-- A cube complex with its `ℓ¹` string pseudometric is a length space. -/
instance : IsLengthSpace X.Ell1Space :=
  isLengthSpace_of_edist_eq_stringDist (X := X.Ell1Space) (edist_stringPseudoEMetricSpace _)
    fun _ a b _ ↦
    ⟨fun t ↦ convexSegment _ (convex_unitCube _) a b t, by simp, by simp,
      cubeEll1Dist_convexSegment_le a b⟩

/-! ### Disjoint unions of cubes -/

variable {ι : Type u} (dim : ι → ℕ)

/-- In a disjoint union of cubes the `ℓ²` string pseudometric is the Euclidean distance on each
cube. -/
@[simp]
theorem ell2Dist_disjointCubes (i : ι) (a b : unitCube (dim i)) :
    (disjointCubes dim).ell2Dist ((disjointCubes dim).proj ⟨i, a⟩)
      ((disjointCubes dim).proj ⟨i, b⟩) = edist a b :=
  stringDist_apply_eq (fun _ _ h ↦ injective_proj_disjointCubes dim h) edist_self edist_triangle a b

/-- In a disjoint union of cubes the `ℓ¹` string pseudometric is the `ℓ¹` distance on each cube. -/
@[simp]
theorem ell1Dist_disjointCubes (i : ι) (a b : unitCube (dim i)) :
    (disjointCubes dim).ell1Dist ((disjointCubes dim).proj ⟨i, a⟩)
      ((disjointCubes dim).proj ⟨i, b⟩) = cubeEll1Dist a b :=
  stringDist_apply_eq (fun _ _ h ↦ injective_proj_disjointCubes dim h) cubeEll1Dist_self
    cubeEll1Dist_triangle a b

/-- In a disjoint union of cubes, points of distinct cubes are at `ℓ²` string distance `∞`. -/
theorem ell2Dist_disjointCubes_of_ne {i j : ι} (hij : i ≠ j) (a : unitCube (dim i))
    (b : unitCube (dim j)) :
    (disjointCubes dim).ell2Dist ((disjointCubes dim).proj ⟨i, a⟩)
      ((disjointCubes dim).proj ⟨j, b⟩) = ∞ :=
  stringDist_eq_top_of_ne (fun _ _ h ↦ congrArg Sigma.fst (injective_proj_disjointCubes dim h)) hij
    a b

/-- In a disjoint union of cubes, points of distinct cubes are at `ℓ¹` string distance `∞`. -/
theorem ell1Dist_disjointCubes_of_ne {i j : ι} (hij : i ≠ j) (a : unitCube (dim i))
    (b : unitCube (dim j)) :
    (disjointCubes dim).ell1Dist ((disjointCubes dim).proj ⟨i, a⟩)
      ((disjointCubes dim).proj ⟨j, b⟩) = ∞ :=
  stringDist_eq_top_of_ne (fun _ _ h ↦ congrArg Sigma.fst (injective_proj_disjointCubes dim h)) hij
    a b

end TauCeti.CubeComplex
