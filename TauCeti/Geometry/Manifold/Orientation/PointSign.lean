/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Euclidean.Prod
public import TauCeti.Geometry.Manifold.Orientation.Interval

/-!
# The point sign of an orientation of a zero-dimensional manifold

A zero-dimensional vector space has exactly two orientations, the positive orientation
`positiveOrientation` (the orientation of its empty basis) and its negative. So an orientation `o`
of a manifold `M` modelled on a zero-dimensional space assigns to each point `x` a sign
`pointSign o x : ℤˣ`, which is `1` where the tangent orientation of `o` at `x` is positive and `-1`
where it is negative. Since `M` is discrete, every function `M → ℤˣ` is the point sign of exactly
one orientation (`TauCeti.Manifold.Orientation.pointSignEquiv`). In particular the two orientations
of a point have signs `1` and `-1`, although they have the same empty basis.

Point signs are the signs with which the points of an oriented `0`-manifold are counted. Reversing
an orientation negates them, the product orientation multiplies them and pullback along a map
composes them with the map. On the boundary of an oriented one-manifold, the point sign of the
boundary orientation is `1` where an outward vector is positively oriented and `-1` where it is
negatively oriented; the endpoints of an increasing interval have signs `-1` and `1`.

## Main definitions

* `TauCeti.Manifold.Orientation.pointSign o x`: the sign of the orientation `o` at the point `x` of
  a zero-dimensional manifold.
* `TauCeti.Manifold.Orientation.ofPointSign I σ`: the orientation of a zero-dimensional manifold
  with point signs `σ : M → ℤˣ`.
* `TauCeti.Manifold.Orientation.pointSignEquiv`: orientations of a zero-dimensional manifold are
  the functions `M → ℤˣ`.
* `TauCeti.Manifold.Orientation.signedCount o`: the sum of the point signs of a finite oriented
  zero-dimensional manifold.

## Main results

* `TauCeti.Manifold.Orientation.pointSign_eq_signBasis`: the point sign is the sign of the tangent
  orientation against any basis of the tangent space.
* `TauCeti.Manifold.Orientation.pointSign_injective`: an orientation is determined by its point
  signs.
* `TauCeti.Manifold.Orientation.pointSign_neg`: reversing an orientation negates its point signs.
* `TauCeti.Manifold.Orientation.pointSign_prod`,
  `TauCeti.Manifold.Orientation.pointSign_prodEuclidean`: the point sign of a product orientation
  is the product of the point signs.
* `TauCeti.Manifold.Orientation.IsOrientationPreservingAt.pointSign_eq`: a map preserving
  orientations at `x` carries the point sign at `x` to the point sign at `f x`.
* `TauCeti.Manifold.Orientation.pointSign_pullback`: the point sign of a pullback orientation at
  `x` is the point sign of the original orientation at `f x`.
* `TauCeti.Manifold.Orientation.signedCount_neg`, `TauCeti.Manifold.Orientation.signedCount_prod`,
  `TauCeti.Manifold.Orientation.signedCount_prodEuclidean`,
  `TauCeti.Manifold.Orientation.signedCount_reindex`,
  `TauCeti.Manifold.Orientation.signedCount_pullback`: the signed count changes sign under
  reversal, is multiplicative in products and is invariant under reindexing and under pullback
  along bijections.
* `TauCeti.pointSign_boundaryOrientation_eq_one_iff`,
  `TauCeti.pointSign_boundaryOrientation_eq_neg_one_iff`: the point sign of the boundary
  orientation of a one-manifold is `1` exactly where an outward vector is positively oriented, and
  `-1` exactly where it is negatively oriented.
* `TauCeti.pointSign_boundaryOrientation_interval_left`,
  `TauCeti.pointSign_boundaryOrientation_interval_right`: the endpoints of an increasingly oriented
  closed interval have point signs `-1` and `1`.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the orientation of a point and the signed count of a `0`-manifold).
-/

public section

noncomputable section

open Filter Topology Module
open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {ι : Type*} [Fintype ι] [IsEmpty ι]

/-- The sum `0 + 0`, which indexes product orientations of two zero-dimensional manifolds, is
zero. -/
local instance instIsEmptyFinZeroAddZeroPointSign : IsEmpty (Fin (0 + 0)) :=
  inferInstanceAs (IsEmpty (Fin 0))

/-- The **point sign** of an orientation `o` of a zero-dimensional manifold at `x`: `1` if the
tangent orientation of `o` at `x` is the positive orientation, that of the empty basis, and `-1`
otherwise. -/
def pointSign (o : Orientation I M ι) (x : M) : ℤˣ := by
  classical
  exact if o.orientationAt x = positiveOrientation then 1 else -1

open scoped Classical in
/-- The point sign of `o` at `x` is `1` if the tangent orientation of `o` at `x` is the positive
orientation, and `-1` otherwise. -/
theorem pointSign_def (o : Orientation I M ι) (x : M) :
    pointSign o x = if o.orientationAt x = positiveOrientation then 1 else -1 := (rfl)

/-- The point sign is `1` exactly where the tangent orientation is positive. -/
theorem pointSign_eq_one_iff (o : Orientation I M ι) (x : M) :
    pointSign o x = 1 ↔ o.orientationAt x = positiveOrientation := by
  unfold pointSign
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- The point sign is `-1` exactly where the tangent orientation is negative. -/
theorem pointSign_eq_neg_one_iff (o : Orientation I M ι) (x : M) :
    pointSign o x = -1 ↔ o.orientationAt x = -positiveOrientation := by
  rcases _root_.Orientation.eq_or_eq_neg_of_isEmpty (o.orientationAt x) with h | h
  · have h1 : pointSign o x = 1 := (pointSign_eq_one_iff o x).2 h
    rw [h1, h]
    exact iff_of_false (by decide) (Module.Ray.ne_neg_self _)
  · have h1 : pointSign o x ≠ 1 := fun h1 ↦
      absurd (((pointSign_eq_one_iff o x).1 h1).symm.trans h) (Module.Ray.ne_neg_self _)
    rw [h]
    exact iff_of_true ((Int.units_eq_one_or _).resolve_left h1) rfl

/-- The tangent orientation of `o` at `x` is the positive one twisted by the point sign. -/
theorem orientationAt_eq_ite (o : Orientation I M ι) (x : M) :
    o.orientationAt x =
      if pointSign o x = 1 then positiveOrientation else -positiveOrientation := by
  split_ifs with h
  · exact (pointSign_eq_one_iff o x).1 h
  · exact (pointSign_eq_neg_one_iff o x).1 ((Int.units_eq_one_or _).resolve_left h)

/-- The point sign is the sign of the tangent orientation against any basis of the tangent space,
all of whose orientations agree in dimension zero. -/
theorem pointSign_eq_signBasis [DecidableEq ι] (o : Orientation I M ι) (x : M)
    (b : Basis ι ℝ (TangentSpace I x)) :
    pointSign o x = _root_.Orientation.signBasis (o.orientationAt x) b := by
  rcases Int.units_eq_one_or (pointSign o x) with h | h
  · rw [h, (pointSign_eq_one_iff o x).1 h, ← b.orientation_isEmpty,
      _root_.Orientation.signBasis_orientation]
  · rw [h, (pointSign_eq_neg_one_iff o x).1 h, ← b.orientation_isEmpty,
      _root_.Orientation.signBasis_neg, _root_.Orientation.signBasis_orientation]

/-- An orientation of a zero-dimensional manifold is determined by its point signs. -/
theorem pointSign_injective : Function.Injective (pointSign (I := I) (M := M) (ι := ι)) := by
  intro o o' h
  ext x
  rw [orientationAt_eq_ite, orientationAt_eq_ite, congrFun h x]

/-- Reversing an orientation negates its point signs. -/
@[simp]
theorem pointSign_neg (o : Orientation I M ι) (x : M) : pointSign (-o) x = -pointSign o x := by
  rcases Int.units_eq_one_or (pointSign o x) with h | h
  · rw [h, pointSign_eq_neg_one_iff, orientationAt_neg, (pointSign_eq_one_iff o x).1 h]
  · rw [h, neg_neg, pointSign_eq_one_iff, orientationAt_neg, (pointSign_eq_neg_one_iff o x).1 h]
    exact neg_neg (positiveOrientation : _root_.Orientation ℝ (TangentSpace I x) ι)

/-- Reindexing an orientation along an equivalence of empty index types keeps its point signs. -/
@[simp]
theorem pointSign_reindex {ι' : Type*} [Fintype ι'] [IsEmpty ι'] (e : ι ≃ ι')
    (o : Orientation I M ι) (x : M) : pointSign (o.reindex e) x = pointSign o x := by
  classical
  let b : Basis ι ℝ (TangentSpace I x) :=
    (finBasisOfFinrankEq ℝ _ (o.finrank_tangentSpace_eq x)).reindex (Fintype.equivFin ι).symm
  rw [pointSign_eq_signBasis _ x (b.reindex e), orientationAt_reindex,
    _root_.Orientation.signBasis_reindex, ← pointSign_eq_signBasis]

section OfPointSign

variable [Subsingleton E]

variable (I) in
/-- The orientation of a zero-dimensional manifold with point signs `σ`: its tangent orientation at
`x` is positive where `σ x = 1` and negative otherwise. Every family of tangent orientations is
locally constant, because the manifold is discrete. -/
def ofPointSign (σ : M → ℤˣ) : Orientation I M ι :=
  have hι : Fintype.card ι = finrank ℝ E := by
    rw [Fintype.card_eq_zero, finrank_zero_of_subsingleton]
  ofVectorBundleOrientation positiveOrientation hι
    ⟨fun x ↦ if σ x = 1 then positiveOrientation else -positiveOrientation, fun b ↦ by
      have : DiscreteTopology M := I.discreteTopology M
      rw [nhds_discrete, eventually_pure]
      exact fun _ ↦ rfl⟩

/-- The tangent orientation of `ofPointSign I σ` at `x` is positive where `σ x = 1` and negative
otherwise. -/
@[simp]
theorem orientationAt_ofPointSign (σ : M → ℤˣ) (x : M) :
    (ofPointSign (ι := ι) I σ).orientationAt x =
      if σ x = 1 then positiveOrientation else -positiveOrientation := by
  rw [ofPointSign, orientationAt_ofVectorBundleOrientation, VectorBundleOrientation.coe_mk]

/-- The point signs of `ofPointSign I σ` are `σ`. -/
@[simp]
theorem pointSign_ofPointSign (σ : M → ℤˣ) (x : M) :
    pointSign (ofPointSign (ι := ι) I σ) x = σ x := by
  rcases Int.units_eq_one_or (σ x) with h | h
  · rw [h, pointSign_eq_one_iff]
    simp [h]
  · rw [h, pointSign_eq_neg_one_iff]
    simp [h]

/-- An orientation is the orientation with its own point signs. -/
@[simp]
theorem ofPointSign_pointSign (o : Orientation I M ι) : ofPointSign I (pointSign o) = o :=
  pointSign_injective (funext (pointSign_ofPointSign (pointSign o)))

variable (M I ι) in
/-- **Orientations of a zero-dimensional manifold are sign functions.** An orientation corresponds
to its point signs. -/
def pointSignEquiv : Orientation I M ι ≃ (M → ℤˣ) where
  toFun := pointSign
  invFun := ofPointSign I
  left_inv := ofPointSign_pointSign
  right_inv σ := funext (pointSign_ofPointSign σ)

@[simp]
theorem coe_pointSignEquiv : ⇑(pointSignEquiv M I ι) = pointSign := (rfl)

@[simp]
theorem coe_pointSignEquiv_symm : ⇑(pointSignEquiv M I ι).symm = ofPointSign I := (rfl)

end OfPointSign

section Preserving

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']

/-- A map that preserves orientations at `x` carries the point sign at `x` to the point sign at
`f x`. -/
theorem IsOrientationPreservingAt.pointSign_eq
    {o : Orientation I M ι} {o' : Orientation I' M' ι} {f : M → M'} {x : M}
    (h : IsOrientationPreservingAt o o' f x) : pointSign o x = pointSign o' (f x) := by
  classical
  unfold pointSign
  exact if_congr h.orientationAt_eq_positiveOrientation_iff rfl rfl

/-- The point sign of a pullback orientation at `x` is the point sign of the original orientation at
`f x`. -/
@[simp]
theorem pointSign_pullback (o' : Orientation I' M' ι) {f : M → M'} (hf : ContMDiff I I' 1 f)
    (hdf : ∀ x, (mfderiv I I' f x).IsInvertible) (hι : Fintype.card ι = finrank ℝ E) (x : M) :
    pointSign (o'.pullback hf hdf hι) x = pointSign o' (f x) :=
  (isOrientationPreservingAt_pullback o' hf hdf hι x).pointSign_eq

end Preserving

section Prod

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']

/-- **Point signs multiply in products.** The point sign of the product orientation of two
zero-dimensional manifolds at `(x, y)` is the product of the point signs at `x` and `y`. -/
@[simp]
theorem pointSign_prod (o : Orientation I M (Fin 0)) (o' : Orientation I' M' (Fin 0))
    (x : M × M') : pointSign (o.prod o') x = pointSign o x.1 * pointSign o' x.2 := by
  have hE : finrank ℝ (TangentSpace I x.1) = 0 := by simpa using o.finrank_tangentSpace_eq x.1
  have hE' : finrank ℝ (TangentSpace I' x.2) = 0 := by simpa using o'.finrank_tangentSpace_eq x.2
  let b := finBasisOfFinrankEq ℝ (TangentSpace I x.1) hE
  let c := finBasisOfFinrankEq ℝ (TangentSpace I' x.2) hE'
  rw [pointSign_eq_signBasis o x.1 b, pointSign_eq_signBasis o' x.2 c,
    pointSign_eq_signBasis (o.prod o') x ((b.prod c).reindex finSumFinEquiv), orientationAt_prod]
  exact _root_.Orientation.signBasis_prod _ _ _ _ b c

/-- The point sign of the product orientation of two zero-dimensional manifolds in the Euclidean
product charts is the product of the point signs. -/
@[simp]
theorem pointSign_prodEuclidean {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
    [IsManifold (𝓡 0) 1 N] {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) P] [IsManifold (𝓡 0) 1 P]
    (o : Orientation (𝓡 0) N (Fin 0)) (o' : Orientation (𝓡 0) P (Fin 0)) (x : N × P) :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := 0) (m := 0) (M := N) (N := P)
    letI : IsManifold (𝓡 (0 + 0)) 1 (N × P) := isManifold_prodEuclideanChartedSpace 1
    pointSign (prodEuclidean o o') x = pointSign o x.1 * pointSign o' x.2 := by
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := 0) (m := 0) (M := N) (N := P)
  let : IsManifold (𝓡 (0 + 0)) 1 (N × P) := isManifold_prodEuclideanChartedSpace 1
  rw [(isOrientationPreservingAt_prodEuclideanDiffeomorph o o' x).pointSign_eq,
    coe_prodEuclideanDiffeomorph, id, pointSign_prod]

end Prod

section SignedCount

variable [Fintype M]

/-- The **signed count** of a finite oriented zero-dimensional manifold: the sum of its point
signs. -/
def signedCount (o : Orientation I M ι) : ℤ :=
  ∑ x, (pointSign o x : ℤ)

/-- The signed count of `o` is the sum of its point signs. -/
theorem signedCount_def (o : Orientation I M ι) : signedCount o = ∑ x, (pointSign o x : ℤ) :=
  (rfl)

/-- Reversing an orientation negates the signed count. -/
@[simp]
theorem signedCount_neg (o : Orientation I M ι) : signedCount (-o) = -signedCount o := by
  simp [signedCount, Finset.sum_neg_distrib]

/-- Reindexing an orientation along an equivalence of empty index types keeps its signed count. -/
@[simp]
theorem signedCount_reindex {ι' : Type*} [Fintype ι'] [IsEmpty ι'] (e : ι ≃ ι')
    (o : Orientation I M ι) : signedCount (o.reindex e) = signedCount o := by
  simp [signedCount]

/-- The signed count of a finite zero-dimensional manifold with point signs `σ` is the sum of
`σ`. -/
@[simp]
theorem signedCount_ofPointSign [Subsingleton E] (σ : M → ℤˣ) :
    signedCount (ofPointSign (ι := ι) I σ) = ∑ x, (σ x : ℤ) := by
  simp [signedCount]

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] [Fintype M']

/-- **Signed counts multiply in products.** -/
@[simp]
theorem signedCount_prod (o : Orientation I M (Fin 0)) (o' : Orientation I' M' (Fin 0)) :
    signedCount (o.prod o') = signedCount o * signedCount o' := by
  simp only [signedCount, pointSign_prod, Units.val_mul, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

/-- **Signed counts multiply in Euclidean product charts.** The signed count of the product
orientation of two finite zero-dimensional manifolds in the Euclidean product charts is the product
of the signed counts. -/
@[simp]
theorem signedCount_prodEuclidean {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
    [IsManifold (𝓡 0) 1 N] [Fintype N] {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) P] [IsManifold (𝓡 0) 1 P] [Fintype P]
    (o : Orientation (𝓡 0) N (Fin 0)) (o' : Orientation (𝓡 0) P (Fin 0)) :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := 0) (m := 0) (M := N) (N := P)
    letI : IsManifold (𝓡 (0 + 0)) 1 (N × P) := isManifold_prodEuclideanChartedSpace 1
    signedCount (prodEuclidean o o') = signedCount o * signedCount o' := by
  simp only [signedCount, pointSign_prodEuclidean, Units.val_mul, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

/-- The signed count of the pullback of an orientation along a bijection is the signed count of
the original orientation. -/
theorem signedCount_pullback (o' : Orientation I' M' ι) {f : M → M'} (hf : ContMDiff I I' 1 f)
    (hdf : ∀ x, (mfderiv I I' f x).IsInvertible) (hι : Fintype.card ι = finrank ℝ E)
    (hbij : Function.Bijective f) : signedCount (o'.pullback hf hdf hι) = signedCount o' := by
  simp only [signedCount, pointSign_pullback]
  exact Fintype.sum_bijective f hbij _ _ fun _ ↦ rfl

end SignedCount

end TauCeti.Manifold.Orientation

namespace TauCeti

open Manifold.Orientation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) 1 M]

local instance instIsManifoldBoundaryPointSign :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 1 ((𝓡∂ (0 + 1)).boundary M) :=
  isManifold_boundary M

/-- **Boundary point signs of a one-manifold.** The point sign of the boundary orientation at `x`
is `1` exactly when an outward tangent vector at `x`, taken as a basis of the tangent line, is
positively oriented. -/
theorem pointSign_boundaryOrientation_eq_one_iff
    (o : Manifold.Orientation (𝓡∂ (0 + 1)) M (Fin 1)) (x : (𝓡∂ (0 + 1)).boundary M)
    {v : TangentSpace (𝓡∂ (0 + 1)) (x : M)} (hv : IsOutwardPointing (x : M) v)
    (b : Module.Basis (Fin 1) ℝ (TangentSpace (𝓡∂ (0 + 1)) (x : M))) (hb : b 0 = v) :
    pointSign (boundaryOrientation o) x = 1 ↔ b.orientation = o.orientationAt (x : M) := by
  rw [pointSign_eq_signBasis _ x (finBasisOfFinrankEq ℝ _
    ((boundaryOrientation o).fact_finrank_tangentSpace x).out)]
  exact signBasis_orientationAt_boundaryOrientation_eq_one_iff o x hv b hb _

/-- The point sign of the boundary orientation of a one-manifold at `x` is `-1` exactly when an
outward tangent vector at `x`, taken as a basis of the tangent line, is negatively oriented. -/
theorem pointSign_boundaryOrientation_eq_neg_one_iff
    (o : Manifold.Orientation (𝓡∂ (0 + 1)) M (Fin 1)) (x : (𝓡∂ (0 + 1)).boundary M)
    {v : TangentSpace (𝓡∂ (0 + 1)) (x : M)} (hv : IsOutwardPointing (x : M) v)
    (b : Module.Basis (Fin 1) ℝ (TangentSpace (𝓡∂ (0 + 1)) (x : M))) (hb : b 0 = v) :
    pointSign (boundaryOrientation o) x = -1 ↔ b.orientation = -o.orientationAt (x : M) := by
  rw [pointSign_eq_signBasis _ x (finBasisOfFinrankEq ℝ _
    ((boundaryOrientation o).fact_finrank_tangentSpace x).out)]
  exact signBasis_orientationAt_boundaryOrientation_eq_neg_one_iff o x hv b hb _

section Interval

open Set Fact.Manifold

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] intervalBoundaryChartedSpace

local instance instIsManifoldIntervalBoundaryPointSign : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 1
    ((𝓡∂ (0 + 1)).boundary (Icc a b)) := isManifold_boundary (n := 0) (Icc a b)

/-- The left endpoint of an increasingly oriented closed interval has point sign `-1`. -/
theorem pointSign_boundaryOrientation_interval_left :
    pointSign (boundaryOrientation (n := 0) (Manifold.Orientation.interval a b))
      ⟨⊥, Icc_isBoundaryPoint_bot⟩ = -1 := by
  rw [pointSign_eq_neg_one_iff, orientationAt_boundaryOrientation_interval_left,
    Module.Basis.orientation_isEmpty]
  -- `rfl` unfolds `TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) _` to `EuclideanSpace ℝ (Fin 0)`,
  -- the carrier of the other positive orientation.
  rfl

/-- The right endpoint of an increasingly oriented closed interval has point sign `1`. -/
theorem pointSign_boundaryOrientation_interval_right :
    pointSign (boundaryOrientation (n := 0) (Manifold.Orientation.interval a b))
      ⟨⊤, Icc_isBoundaryPoint_top⟩ = 1 := by
  rw [pointSign_eq_one_iff, orientationAt_boundaryOrientation_interval_right,
    Module.Basis.orientation_isEmpty]
  -- `rfl` unfolds `TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) _` to `EuclideanSpace ℝ (Fin 0)`,
  -- the carrier of the other positive orientation.
  rfl

end Interval

end TauCeti
