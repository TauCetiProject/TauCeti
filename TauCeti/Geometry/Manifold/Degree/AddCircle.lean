/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Continuous.RegularValue
public import TauCeti.Geometry.Manifold.Degree.Global
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Cover
public import TauCeti.Geometry.Manifold.Instances.AddCircle.DoubleCover
public import TauCeti.Geometry.Manifold.Orientation.AddCircle

/-!
# The degree of the covering maps of circles

For positive periods `p = k q` with `k` a natural number, the covering map
`AddCircle.coverMap : ℝ / pℤ → ℝ / qℤ`, `[t]_p ↦ [t]_q`, is a smooth local diffeomorphism with
derivative `1`, so it preserves the positive orientations of the two circles
(`AddCircle.isOrientationPreservingAt_coverMap`), and each of its fibres has `k` points
(`AddCircle.ncard_preimage_coverMap_singleton`). Hence its mapping degree, for these orientations,
is `k` (`AddCircle.degree_coverMap`). The same holds for its product `id × coverMap` with the
identity of any connected oriented boundaryless manifold `X`, for the product orientations
(`AddCircle.degree_prodMap_id_coverMap`).

This is the degree with which the closed orbit, or the orbit torus `(s, θ) ↦ (s, [θ, x])`, of a
point of period `k d` covers that of the same point with period `d`: the former is the latter
precomposed with the covering map of the period circles
(`TauCeti.SmoothMappingTorus.orbitTorus_comp_prodMap_coverMap`). Its homological counterpart,
that `coverMap` carries the fundamental class of `ℝ / pℤ` to `k` times that of `ℝ / qℤ`, is
`AddCircle.singularHomologyMap_coverMap_fundamentalClass`.

The rotated double cover `x ↦ 2 • x + c` of one circle (`AddCircle.doubleCover c`) preserves every
orientation used on both sides (`AddCircle.orientationSign_doubleCover`), and has mapping degree
`2` (`AddCircle.continuousDegree_doubleCover`).

## Main results

* `AddCircle.orientationSign_doubleCover`, `AddCircle.continuousDegree_doubleCover`: the double
  cover `x ↦ 2 • x + c` preserves orientations and has mapping degree `2`.
* `AddCircle.degree_coverMap`: the covering map `ℝ / (k q)ℤ → ℝ / qℤ` has degree `k`.
* `AddCircle.degree_prodMap_id_coverMap`: so does its product with the identity of a connected
  oriented manifold.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the degree as a signed count of preimages).
-/

public section

noncomputable section

open Set TauCeti TauCeti.Manifold.Orientation
open scoped Manifold ContDiff

namespace AddCircle

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)] (h : p ∈ AddSubgroup.zmultiples q) {k : ℕ}

/-- For positive `p = k q` with `k` a natural number, the covering map `ℝ / pℤ → ℝ / qℤ` has degree
`k` for the positive orientations of the two circles. -/
theorem degree_coverMap (hp : p = k * q) :
    degree (AddCircle.orientation p) (AddCircle.orientation q) (coverMap h) = k := by
  rw [degree_eq_ncard_of_isOrientationPreservingAt _ _ (contMDiff_coverMap h ∞)
    (continuous_coverMap h).isProperMap (y := 0) fun z _ ↦ isOrientationPreservingAt_coverMap h z,
    ncard_preimage_coverMap_singleton h hp]

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [BoundarylessManifold I X] [T2Space X] [SigmaCompactSpace X]
  [ConnectedSpace X] {m : ℕ}

/-- For positive `p = k q` with `k` a natural number and a connected oriented boundaryless
manifold `X`, the map `id × coverMap : X × ℝ / pℤ → X × ℝ / qℤ` has degree `k` for the product
orientations. -/
theorem degree_prodMap_id_coverMap (o : Manifold.Orientation I X (Fin m))
    (hp : p = k * q) :
    degree (o.prod (AddCircle.orientation p)) (o.prod (AddCircle.orientation q))
      (Prod.map id (coverMap h)) = k := by
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  rw [degree_eq_ncard_of_isOrientationPreservingAt _ _
    (contMDiff_id.prodMap (contMDiff_coverMap h ∞))
    (isProperMap_id.prodMap (continuous_coverMap h).isProperMap) (y := (x, 0))
    fun z _ ↦ (isOrientationPreservingAt_id o z.1).prodMap
      (isOrientationPreservingAt_coverMap h z.2),
    ← singleton_prod_singleton, preimage_prod_map_prod, preimage_id, ncard_prod,
    ncard_singleton, one_mul, ncard_preimage_coverMap_singleton h hp]

/-! ### The rotated double covers -/

section DoubleCover

variable {p : ℝ} [Fact (0 < p)] {n : ℕ}

/-- The double cover preserves every orientation of the circle, used on both sides, at every
point. -/
@[simp]
theorem orientationSign_doubleCover
    (o : Manifold.Orientation 𝓘(ℝ) (AddCircle p) (Fin n)) (c x : AddCircle p) :
    Manifold.Orientation.orientationSign o o (doubleCover c) x = 1 := by
  obtain rfl : n = 1 := by simpa using o.card_eq
  have h : Manifold.Orientation.orientationSign (AddCircle.orientation p)
      (AddCircle.orientation p) (doubleCover c) x = 1 :=
    Manifold.Orientation.orientationSign_of_isOrientationPreservingAt
      (isOrientationPreservingAt_of_mfderiv_eq_smul two_pos (mfderiv_doubleCover c x))
  exact (Manifold.Orientation.orientationSign_self_eq o (AddCircle.orientation p)).trans h

/-- **The double cover of the circle has mapping degree `2`**, for every orientation `o` of the
circle used on both sides. The point `c` is a regular value with the two preimages `0` and `p / 2`,
at both of which the double cover preserves `o`. -/
@[simp]
theorem continuousDegree_doubleCover
    (o : Manifold.Orientation 𝓘(ℝ) (AddCircle p) (Fin n)) (c : AddCircle p) :
    continuousDegree o o (doubleCover c) = 2 := by
  classical
  obtain rfl : n = 1 := by simpa using o.card_eq
  rw [continuousDegree_eq_degreeAtRegularValue_of_isRegularValue o o (y := c)
      (isRegularValue_iff.2 fun x _ ↦
        isRegularPoint_iff.2 (surjective_mfderiv_doubleCover c x)),
    degreeAtRegularValue_eq_sum (s := {0, ((p / 2 : ℝ) : AddCircle p)})
      fun x ↦ by simp [doubleCover_eq_iff, -doubleCover_apply]]
  rw [Finset.sum_eq_card_nsmul fun x _ ↦ orientationSign_doubleCover o c x]
  have h0 : (0 : AddCircle p) ≠ ((p / 2 : ℝ) : AddCircle p) := fun h ↦ by
    have h2 := addOrderOf_period_div (p := p) (n := 2) two_pos
    rw [Nat.cast_ofNat, ← h, addOrderOf_zero] at h2
    omega
  simp [Finset.card_insert_of_notMem, h0]

end DoubleCover

end AddCircle
