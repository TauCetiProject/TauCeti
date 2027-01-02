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

The map `x ↦ k • x + c` of one circle (`AddCircle.zsmulAdd k c`) preserves, for `k > 0`, every
orientation used on both sides (`AddCircle.orientationSign_zsmulAdd_of_pos`), reverses it for
`k < 0` (`AddCircle.orientationSign_zsmulAdd_of_neg`), and has mapping degree `k`
(`AddCircle.continuousDegree_zsmulAdd`).

## Main results

* `AddCircle.orientationSign_zsmulAdd_of_pos`, `AddCircle.orientationSign_zsmulAdd_of_neg`: the
  orientation sign of `x ↦ k • x + c` is the sign of `k`.
* `AddCircle.continuousDegree_zsmulAdd`: the map `x ↦ k • x + c` has mapping degree `k`.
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

/-! ### The maps `x ↦ k • x + c` -/

section ZSMulAdd

variable {p : ℝ} [Fact (0 < p)] {n : ℕ} {k : ℤ}

/-- For `k > 0`, the map `x ↦ k • x + c` preserves every orientation of the circle, used on both
sides, at every point. -/
theorem orientationSign_zsmulAdd_of_pos
    (o : Manifold.Orientation 𝓘(ℝ) (AddCircle p) (Fin n)) (hk : 0 < k) (c x : AddCircle p) :
    Manifold.Orientation.orientationSign o o (zsmulAdd k c) x = 1 := by
  obtain rfl : n = 1 := by simpa using o.card_eq
  have h : Manifold.Orientation.orientationSign (AddCircle.orientation p)
      (AddCircle.orientation p) (zsmulAdd k c) x = 1 :=
    Manifold.Orientation.orientationSign_of_isOrientationPreservingAt
      (isOrientationPreservingAt_of_mfderiv_eq_smul (Int.cast_pos.mpr hk) (mfderiv_zsmulAdd k c x))
  exact (Manifold.Orientation.orientationSign_self_eq o (AddCircle.orientation p)).trans h

/-- For `k < 0`, the map `x ↦ k • x + c` reverses every orientation of the circle, used on both
sides, at every point. -/
theorem orientationSign_zsmulAdd_of_neg
    (o : Manifold.Orientation 𝓘(ℝ) (AddCircle p) (Fin n)) (hk : k < 0) (c x : AddCircle p) :
    Manifold.Orientation.orientationSign o o (zsmulAdd k c) x = -1 := by
  obtain rfl : n = 1 := by simpa using o.card_eq
  have h : Manifold.Orientation.orientationSign (AddCircle.orientation p)
      (AddCircle.orientation p) (zsmulAdd k c) x = -1 :=
    Manifold.Orientation.orientationSign_of_isOrientationReversingAt
      (isOrientationReversingAt_of_mfderiv_eq_smul (Int.cast_lt_zero.mpr hk)
        (mfderiv_zsmulAdd k c x))
  exact (Manifold.Orientation.orientationSign_self_eq o (AddCircle.orientation p)).trans h

/-- **The map `x ↦ k • x + c` of the circle has mapping degree `k`**, for every orientation `o` of
the circle used on both sides. For `k ≠ 0` the point `c` is a regular value with `|k|` preimages,
at each of which the orientation sign is the sign of `k`. -/
@[simp]
theorem continuousDegree_zsmulAdd
    (o : Manifold.Orientation 𝓘(ℝ) (AddCircle p) (Fin n)) (k : ℤ) (c : AddCircle p) :
    continuousDegree o o (zsmulAdd k c) = k := by
  obtain rfl : n = 1 := by simpa using o.card_eq
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show zsmulAdd 0 c = ContinuousMap.const (AddCircle p) c from
      ContinuousMap.ext fun x ↦ by simp, continuousDegree_const]
  have hcard := ncard_preimage_zsmulAdd_singleton k c
  have hfin : (zsmulAdd k c ⁻¹' {c}).Finite :=
    finite_of_ncard_ne_zero (hcard.trans_ne (Int.natAbs_ne_zero.mpr hk))
  rw [continuousDegree_eq_degreeAtRegularValue_of_isRegularValue o o (y := c)
      (isRegularValue_iff.2 fun x _ ↦
        isRegularPoint_iff.2 (mfderiv_zsmulAdd_surjective hk c x)),
    degreeAtRegularValue_eq_sum (s := hfin.toFinset) fun x ↦ hfin.mem_toFinset]
  rcases lt_or_gt_of_ne hk with h | h
  · rw [Finset.sum_eq_card_nsmul fun x _ ↦ orientationSign_zsmulAdd_of_neg o h c x,
      ← ncard_eq_toFinset_card _ hfin, hcard, nsmul_eq_mul]
    omega
  · rw [Finset.sum_eq_card_nsmul fun x _ ↦ orientationSign_zsmulAdd_of_pos o h c x,
      ← ncard_eq_toFinset_card _ hfin, hcard, nsmul_eq_mul]
    omega

end ZSMulAdd

end AddCircle
