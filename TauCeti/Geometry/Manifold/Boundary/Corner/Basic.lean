/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Local
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.InnerProductSpace.Euclidean.Prod

/-!
# The corner of a product of half-spaces, topologically

The closed quadrant `[0, ∞)²` is homeomorphic to the closed half-plane `[0, ∞) × ℝ` by
`(a, b) ↦ (2ab, a² - b²)`, which is complex squaring `z ↦ z²` for `z = a + bi`, with the two
coordinates of `z²` exchanged (`TauCeti.quadrantHomeomorphHalfPlane`). It carries the two edges
`a = 0` and `b = 0` of the quadrant onto the boundary line `{0} × ℝ` of the half-plane. Its inverse
is given by square roots: `(u, w) ↦ (√((r + w) / 2), √((r - w) / 2))` with `r = √(u² + w²)`.

In real coordinates, the squaring and its inverse are the plain maps `TauCeti.quadrantSq` and
`TauCeti.halfPlaneSqrt` on `ℝ × ℝ`, inverse to each other on the quadrant and on the half-plane
(`TauCeti.halfPlaneSqrt_quadrantSq`, `TauCeti.quadrantSq_halfPlaneSqrt`); the squaring vanishes
only at the origin (`TauCeti.quadrantSq_eq_zero_iff`).

Splitting off the normal coordinate of a half-space by the collar identification,
`EuclideanHalfSpace (n + 1) ≃ₜ ℝⁿ × ℝ≥0` (`TauCeti.euclideanHalfSpaceHomeomorphProd`), a product of
two Euclidean half-spaces is consequently homeomorphic to a Euclidean half-space, by a
homeomorphism that carries the union of the two boundary faces onto the boundary hyperplane:

* `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q`:
  `EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1) ≃ₜ EuclideanHalfSpace (p + q + 1 + 1)`,
  whose zeroth coordinate is `2 x₀ y₀`
  (`TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero`); it vanishes exactly
  when `x₀ = 0` or `y₀ = 0`.

In ambient coordinates this homeomorphism and its inverse are the explicit maps
`TauCeti.prodHalfSpaceAmbient` and `TauCeti.prodHalfSpaceAmbientInv`, the latter reading the two
normal coordinates through `TauCeti.halfPlaneSqrt`
(`TauCeti.coe_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply`,
`TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm_apply`).

The products of a Euclidean space with a half-space, on either side, are half-spaces through a
linear rearrangement of coordinates which keeps the normal coordinate of the half-space factor:

* `TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph p q`:
  `EuclideanSpace ℝ (Fin p) × EuclideanHalfSpace (q + 1) ≃ₜ EuclideanHalfSpace (p + q + 1)`;
* `TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph p q`:
  `EuclideanHalfSpace (p + 1) × EuclideanSpace ℝ (Fin q) ≃ₜ EuclideanHalfSpace (p + q + 1)`.

Each of them is described by its normal coordinate (`_apply_zero`) and by its boundary
coordinates (`euclideanHalfSpaceBoundaryProj_..._apply`).

These are the local models of a product of topological manifolds with boundary, whose boundary is
the union `∂M₁ × M₂ ∪ M₁ × ∂M₂`: the product is again a topological manifold with boundary. The
homeomorphism of the quadrant is not a diffeomorphism, since its derivative vanishes at the corner,
so for smooth manifolds the product is a manifold with corners, and the corner structure is extra
data, recorded for instance by a stratification by faces.

For two half-lines, the image of the square `[0, 1)²` of collar depths under the rounding is the
rounded square `TauCeti.roundedSquare`, an open subset of the half-plane, and
`TauCeti.roundedSquareHomeomorph : [0, 1)² ≃ₜ TauCeti.roundedSquare` is the rounding; a point of
the plane is in the rounded square exactly when both of its square roots are less than one
(`TauCeti.mem_roundedSquare_iff`).

Smoothness of these maps away from the corner is proved in
`TauCeti.Geometry.Manifold.Boundary.Corner.Smooth`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 16, the section on manifolds with corners (a closed quadrant is
  homeomorphic to a closed half-space, so a manifold with corners is a topological manifold with
  boundary).
-/

public section

open scoped NNReal

namespace TauCeti

/-! ### The quadrant and the half-plane -/

/-- The inverse of `(a, b) ↦ (2ab, a² - b²)` on the quadrant, in real coordinates. -/
private theorem sqrt_corner_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √((√((2 * a * b) ^ 2 + (a ^ 2 - b ^ 2) ^ 2) + (a ^ 2 - b ^ 2)) / 2) = a ∧
      √((√((2 * a * b) ^ 2 + (a ^ 2 - b ^ 2) ^ 2) - (a ^ 2 - b ^ 2)) / 2) = b := by
  have hr : √((2 * a * b) ^ 2 + (a ^ 2 - b ^ 2) ^ 2) = a ^ 2 + b ^ 2 := by
    rw [show (2 * a * b) ^ 2 + (a ^ 2 - b ^ 2) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hr, show (a ^ 2 + b ^ 2 + (a ^ 2 - b ^ 2)) / 2 = a ^ 2 by ring,
    show (a ^ 2 + b ^ 2 - (a ^ 2 - b ^ 2)) / 2 = b ^ 2 by ring]
  exact ⟨Real.sqrt_sq ha, Real.sqrt_sq hb⟩

/-- `(a, b) ↦ (2ab, a² - b²)` is a left inverse of the square root map on the half-plane, in real
coordinates: with `r = √(u² + w²) ≥ |w|`, `A = √((r + w) / 2)` and `B = √((r - w) / 2)`, the
squares `A² = (r + w) / 2` and `B² = (r - w) / 2` give `A² - B² = w` and `(2AB)² = r² - w² = u²`. -/
private theorem corner_sqrt_eq {u : ℝ} (w : ℝ) (hu : 0 ≤ u) :
    2 * √((√(u ^ 2 + w ^ 2) + w) / 2) * √((√(u ^ 2 + w ^ 2) - w) / 2) = u ∧
      √((√(u ^ 2 + w ^ 2) + w) / 2) ^ 2 - √((√(u ^ 2 + w ^ 2) - w) / 2) ^ 2 = w := by
  set r := √(u ^ 2 + w ^ 2)
  have hr : r ^ 2 = u ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hw : |w| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg u])
  have hA := Real.sq_sqrt (show 0 ≤ (r + w) / 2 by linarith [neg_abs_le w])
  have hB := Real.sq_sqrt (show 0 ≤ (r - w) / 2 by linarith [le_abs_self w])
  refine ⟨(pow_left_inj₀ (by positivity) hu two_ne_zero).1 ?_, by rw [hA, hB]; ring⟩
  rw [mul_pow, mul_pow, hA, hB]
  nlinarith

/-- Complex squaring `a + bi ↦ (a + bi)²` on `ℝ²`, with the imaginary part of the square first:
`(a, b) ↦ (2ab, a² - b²)`. On the closed quadrant it is
`TauCeti.quadrantHomeomorphHalfPlane`. -/
def quadrantSq (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.1 * p.2, p.1 ^ 2 - p.2 ^ 2)

/-- The inverse of complex squaring on the closed half-plane `0 ≤ u`, in real coordinates:
`(u, w) ↦ (√((r + w) / 2), √((r - w) / 2))` with `r = √(u² + w²)`. On the half-plane it is the
inverse of `TauCeti.quadrantHomeomorphHalfPlane`. -/
noncomputable def halfPlaneSqrt (q : ℝ × ℝ) : ℝ × ℝ :=
  (√((√(q.1 ^ 2 + q.2 ^ 2) + q.2) / 2), √((√(q.1 ^ 2 + q.2 ^ 2) - q.2) / 2))

/-- `TauCeti.quadrantSq` sends `(a, b)` to `(2ab, a² - b²)`. -/
theorem quadrantSq_apply (p : ℝ × ℝ) : quadrantSq p = (2 * p.1 * p.2, p.1 ^ 2 - p.2 ^ 2) :=
  (rfl)

/-- `TauCeti.halfPlaneSqrt` sends `(u, w)` to `(√((r + w) / 2), √((r - w) / 2))`, with
`r = √(u² + w²)`. -/
theorem halfPlaneSqrt_apply (q : ℝ × ℝ) :
    halfPlaneSqrt q =
      (√((√(q.1 ^ 2 + q.2 ^ 2) + q.2) / 2), √((√(q.1 ^ 2 + q.2 ^ 2) - q.2) / 2)) :=
  (rfl)

/-- The first coordinate of `TauCeti.quadrantSq p` is `2 p₁ p₂`. -/
@[simp]
theorem quadrantSq_fst (p : ℝ × ℝ) : (quadrantSq p).1 = 2 * p.1 * p.2 :=
  (rfl)

/-- The second coordinate of `TauCeti.quadrantSq p` is `p₁² - p₂²`. -/
@[simp]
theorem quadrantSq_snd (p : ℝ × ℝ) : (quadrantSq p).2 = p.1 ^ 2 - p.2 ^ 2 :=
  (rfl)

/-- The first coordinate of `TauCeti.halfPlaneSqrt` is nonnegative. -/
@[simp]
theorem halfPlaneSqrt_fst_nonneg (q : ℝ × ℝ) : 0 ≤ (halfPlaneSqrt q).1 :=
  Real.sqrt_nonneg _

/-- The second coordinate of `TauCeti.halfPlaneSqrt` is nonnegative. -/
@[simp]
theorem halfPlaneSqrt_snd_nonneg (q : ℝ × ℝ) : 0 ≤ (halfPlaneSqrt q).2 :=
  Real.sqrt_nonneg _

/-- The inverse of complex squaring is continuous. -/
theorem continuous_halfPlaneSqrt : Continuous halfPlaneSqrt := by
  unfold halfPlaneSqrt
  fun_prop

/-- **The closed quadrant is homeomorphic to the closed half-plane**, by `(a, b) ↦ (2ab, a² - b²)`:
complex squaring `z ↦ z²` for `z = a + bi`, with the imaginary part of `z²` in the first
coordinate. Its inverse is `(u, w) ↦ (√((r + w) / 2), √((r - w) / 2))` with `r = √(u² + w²)`. -/
noncomputable def quadrantHomeomorphHalfPlane : ℝ≥0 × ℝ≥0 ≃ₜ ℝ≥0 × ℝ where
  toFun p := (2 * p.1 * p.2, (p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2)
  invFun q := (⟨(halfPlaneSqrt (q.1, q.2)).1, halfPlaneSqrt_fst_nonneg _⟩,
    ⟨(halfPlaneSqrt (q.1, q.2)).2, halfPlaneSqrt_snd_nonneg _⟩)
  left_inv p := by
    have h := sqrt_corner_eq p.1.coe_nonneg p.2.coe_nonneg
    refine Prod.ext (NNReal.eq ?_) (NNReal.eq ?_)
    · exact h.1
    · exact h.2
  right_inv q := by
    have h := corner_sqrt_eq q.2 q.1.coe_nonneg
    refine Prod.ext (NNReal.eq ?_) ?_
    · rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat]
      exact h.1
    · exact h.2
  continuous_toFun := by fun_prop
  continuous_invFun :=
    (Continuous.nonnegMk ((continuous_halfPlaneSqrt.comp (by fun_prop)).fst) _).prodMk
      (Continuous.nonnegMk ((continuous_halfPlaneSqrt.comp (by fun_prop)).snd) _)

/-- `TauCeti.quadrantHomeomorphHalfPlane` sends `(a, b)` to `(2ab, a² - b²)`. -/
@[simp]
theorem quadrantHomeomorphHalfPlane_apply (p : ℝ≥0 × ℝ≥0) :
    quadrantHomeomorphHalfPlane p = (2 * p.1 * p.2, (p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) :=
  (rfl)

/-- The first factor of the inverse of `TauCeti.quadrantHomeomorphHalfPlane` is the first factor
of `TauCeti.halfPlaneSqrt`, namely `√((r + w) / 2)` with `r = √(u² + w²)`. -/
@[simp]
theorem coe_quadrantHomeomorphHalfPlane_symm_apply_fst (q : ℝ≥0 × ℝ) :
    ((quadrantHomeomorphHalfPlane.symm q).1 : ℝ) = (halfPlaneSqrt (q.1, q.2)).1 :=
  (rfl)

/-- The second factor of the inverse of `TauCeti.quadrantHomeomorphHalfPlane` is the second factor
of `TauCeti.halfPlaneSqrt`, namely `√((r - w) / 2)` with `r = √(u² + w²)`. -/
@[simp]
theorem coe_quadrantHomeomorphHalfPlane_symm_apply_snd (q : ℝ≥0 × ℝ) :
    ((quadrantHomeomorphHalfPlane.symm q).2 : ℝ) = (halfPlaneSqrt (q.1, q.2)).2 :=
  (rfl)

/-- `TauCeti.halfPlaneSqrt` is a right inverse of complex squaring on the half-plane. -/
@[simp]
theorem quadrantSq_halfPlaneSqrt {q : ℝ × ℝ} (hq : 0 ≤ q.1) : quadrantSq (halfPlaneSqrt q) = q := by
  have h := corner_sqrt_eq q.2 hq
  rw [quadrantSq_apply, halfPlaneSqrt_apply]
  exact Prod.ext h.1 h.2

/-- Complex squaring vanishes only at the origin. -/
@[simp]
theorem quadrantSq_eq_zero_iff {p : ℝ × ℝ} : quadrantSq p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, quadrantSq_apply]⟩
  rw [Prod.ext_iff, quadrantSq_fst, quadrantSq_snd] at h
  have ha : 2 * p.1 * p.2 = 0 := h.1
  have hb : p.1 ^ 2 - p.2 ^ 2 = 0 := h.2
  rcases mul_eq_zero.1 ha with h' | h'
  · have ha₀ : p.1 = 0 := by simpa using h'
    refine Prod.ext ha₀ (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [ha₀] at hb
    linarith
  · refine Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 ?_) h'
    rw [h'] at hb
    linarith

/-- `TauCeti.halfPlaneSqrt` is a left inverse of complex squaring on the quadrant. -/
@[simp]
theorem halfPlaneSqrt_quadrantSq {p : ℝ × ℝ} (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2) :
    halfPlaneSqrt (quadrantSq p) = p := by
  have h := sqrt_corner_eq h₁ h₂
  rw [quadrantSq_apply, halfPlaneSqrt_apply]
  exact Prod.ext h.1 h.2

/-! ### Products of half-spaces -/

/-- **The product of a Euclidean space and a half-space is a half-space**: `ℝᵖ × H^(q + 1)` is
homeomorphic to `H^(p + q + 1)` by a linear rearrangement of the coordinates which keeps the
normal coordinate of the half-space factor in coordinate zero
(`TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero`). -/
noncomputable def euclideanSpaceProdEuclideanHalfSpaceHomeomorph (p q : ℕ) :
    EuclideanSpace ℝ (Fin p) × EuclideanHalfSpace (q + 1) ≃ₜ EuclideanHalfSpace (p + q + 1) :=
  ((Homeomorph.refl _).prodCongr (euclideanHalfSpaceHomeomorphProd q)).trans <|
    (Homeomorph.prodAssoc _ _ _).symm.trans <|
      (EuclideanSpace.finAddEquivProd.symm.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
        (euclideanHalfSpaceHomeomorphProd (p + q)).symm

/-- The normal coordinate of `TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph` is that of
the half-space factor. -/
@[simp]
theorem euclideanSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero {p q : ℕ}
    (z : EuclideanSpace ℝ (Fin p) × EuclideanHalfSpace (q + 1)) :
    (euclideanSpaceProdEuclideanHalfSpaceHomeomorph p q z).val 0 = z.2.val 0 := by
  simp [euclideanSpaceProdEuclideanHalfSpaceHomeomorph, Homeomorph.prodAssoc]

/-- The boundary coordinates of `TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph` are those
of the Euclidean factor followed by the boundary coordinates of the half-space factor. -/
@[simp]
theorem euclideanHalfSpaceBoundaryProj_euclideanSpaceProdEuclideanHalfSpaceHomeomorph_apply
    {p q : ℕ} (z : EuclideanSpace ℝ (Fin p) × EuclideanHalfSpace (q + 1)) :
    euclideanHalfSpaceBoundaryProj (p + q)
        (euclideanSpaceProdEuclideanHalfSpaceHomeomorph p q z).val =
      EuclideanSpace.finAddEquivProd.symm (z.1, euclideanHalfSpaceBoundaryProj q z.2.val) := by
  simp [euclideanSpaceProdEuclideanHalfSpaceHomeomorph, Homeomorph.prodAssoc]

/-- For a half-line factor, `TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph` puts the
normal coordinate of `H¹` first and the coordinates of `ℝⁿ` after it, as the boundary-normal
identification `TauCeti.euclideanHalfSpaceBoundaryNormalEquiv` does. -/
theorem coe_euclideanSpaceProdEuclideanHalfSpaceHomeomorph_zero {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) :
    (euclideanSpaceProdEuclideanHalfSpaceHomeomorph n 0 z).val =
      euclideanHalfSpaceBoundaryNormalEquiv n (z.1, z.2.val 0) := by
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · rw [euclideanHalfSpaceBoundaryNormalEquiv_apply_zero,
      euclideanSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero]
  · have h := congrArg (· i)
      (euclideanHalfSpaceBoundaryProj_euclideanSpaceProdEuclideanHalfSpaceHomeomorph_apply z)
    rw [euclideanHalfSpaceBoundaryProj_apply] at h
    rw [euclideanHalfSpaceBoundaryNormalEquiv_apply_succ, h]
    -- `Fin.castAdd 0 i` is `i` by definition (`Fin.castAdd_zero` is proved by `rfl`).
    exact EuclideanSpace.finAddEquivProd_symm_apply_castAdd z.1 _ i

/-- **The product of a half-space and a Euclidean space is a half-space**: `H^(p + 1) × ℝ^q` is
homeomorphic to `H^(p + q + 1)` by a linear rearrangement of the coordinates which keeps the
normal coordinate of the half-space factor in coordinate zero
(`TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph_apply_zero`). -/
noncomputable def euclideanHalfSpaceProdEuclideanSpaceHomeomorph (p q : ℕ) :
    EuclideanHalfSpace (p + 1) × EuclideanSpace ℝ (Fin q) ≃ₜ EuclideanHalfSpace (p + q + 1) :=
  ((euclideanHalfSpaceHomeomorphProd p).prodCongr (Homeomorph.refl _)).trans <|
    (Homeomorph.prodAssoc _ _ _).trans <|
      ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _)).trans <|
        (Homeomorph.prodAssoc _ _ _).symm.trans <|
          (EuclideanSpace.finAddEquivProd.symm.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
            (euclideanHalfSpaceHomeomorphProd (p + q)).symm

/-- The normal coordinate of `TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph` is that of
the half-space factor. -/
@[simp]
theorem euclideanHalfSpaceProdEuclideanSpaceHomeomorph_apply_zero {p q : ℕ}
    (z : EuclideanHalfSpace (p + 1) × EuclideanSpace ℝ (Fin q)) :
    (euclideanHalfSpaceProdEuclideanSpaceHomeomorph p q z).val 0 = z.1.val 0 := by
  simp [euclideanHalfSpaceProdEuclideanSpaceHomeomorph, Homeomorph.prodAssoc]

/-- The boundary coordinates of `TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph` are the
boundary coordinates of the half-space factor followed by those of the Euclidean factor. -/
@[simp]
theorem euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceProdEuclideanSpaceHomeomorph_apply
    {p q : ℕ} (z : EuclideanHalfSpace (p + 1) × EuclideanSpace ℝ (Fin q)) :
    euclideanHalfSpaceBoundaryProj (p + q)
        (euclideanHalfSpaceProdEuclideanSpaceHomeomorph p q z).val =
      EuclideanSpace.finAddEquivProd.symm (euclideanHalfSpaceBoundaryProj p z.1.val, z.2) := by
  simp [euclideanHalfSpaceProdEuclideanSpaceHomeomorph, Homeomorph.prodAssoc]

/-- **The product of two half-spaces is a half-space**: `H^(p + 1) × H^(q + 1)` is homeomorphic to
`H^(p + q + 2)`. The two normal coordinates `x₀`, `y₀` are mapped by
`TauCeti.quadrantHomeomorphHalfPlane` to `(2 x₀ y₀, x₀² - y₀²)`, placed in the coordinates zero and
one, and the tangential coordinates of the factors fill the remaining ones. The union of the two
boundary faces `x₀ = 0` and `y₀ = 0` is carried onto the boundary hyperplane
(`TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero_eq_zero_iff`). -/
noncomputable def euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph (p q : ℕ) :
    EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1) ≃ₜ
      EuclideanHalfSpace (p + q + 1 + 1) :=
  ((euclideanHalfSpaceHomeomorphProd p).prodCongr (euclideanHalfSpaceHomeomorphProd q)).trans <|
    (Homeomorph.prodProdProdComm _ _ _ _).trans <|
      (EuclideanSpace.finAddEquivProd.symm.toHomeomorph.prodCongr
        quadrantHomeomorphHalfPlane).trans <|
        ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _)).trans <|
          (Homeomorph.prodAssoc _ _ _).symm.trans <|
            ((euclideanHalfSpaceBoundaryNormalEquiv (p + q)).toHomeomorph.prodCongr
              (Homeomorph.refl _)).trans
              (euclideanHalfSpaceHomeomorphProd (p + q + 1)).symm

/-- The normal coordinate of `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` is
`2 x₀ y₀`, for the normal coordinates `x₀`, `y₀` of the two factors. -/
@[simp]
theorem euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero {p q : ℕ}
    (z : EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1)) :
    (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z).val 0 =
      2 * z.1.val 0 * z.2.val 0 := by
  simp [euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph, Homeomorph.prodAssoc,
    Homeomorph.prodProdProdComm]

/-- The boundary coordinates of `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` are
`x₀² - y₀²`, for the normal coordinates `x₀`, `y₀` of the two factors, followed by the boundary
coordinates of the first factor and then those of the second. -/
@[simp]
theorem euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply
    {p q : ℕ} (z : EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1)) :
    euclideanHalfSpaceBoundaryProj (p + q + 1)
        (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z).val =
      euclideanHalfSpaceBoundaryNormalEquiv (p + q)
        (EuclideanSpace.finAddEquivProd.symm
          (euclideanHalfSpaceBoundaryProj p z.1.val, euclideanHalfSpaceBoundaryProj q z.2.val),
          z.1.val 0 ^ 2 - z.2.val 0 ^ 2) := by
  simp [euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph, Homeomorph.prodAssoc,
    Homeomorph.prodProdProdComm]

/-- `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` carries the union of the boundary
faces of the two factors onto the boundary hyperplane of the half-space. -/
theorem euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero_eq_zero_iff {p q : ℕ}
    (z : EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1)) :
    (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z).val 0 = 0 ↔
      z.1.val 0 = 0 ∨ z.2.val 0 = 0 := by
  rw [euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero, mul_eq_zero, mul_eq_zero]
  simp

/-! ### The corner model in ambient coordinates -/

section Ambient

variable {p q : ℕ}

/-- `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` in ambient coordinates: the
normal coordinate is `2 x₀ y₀`, followed by `x₀² - y₀²` and the boundary coordinates of the two
factors. -/
noncomputable def prodHalfSpaceAmbient (p q : ℕ)
    (x : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) :
    EuclideanSpace ℝ (Fin (p + q + 1 + 1)) :=
  euclideanHalfSpaceBoundaryNormalEquiv (p + q + 1)
    (euclideanHalfSpaceBoundaryNormalEquiv (p + q)
      (EuclideanSpace.finAddEquivProd.symm
        (euclideanHalfSpaceBoundaryProj p x.1, euclideanHalfSpaceBoundaryProj q x.2),
        x.1 0 ^ 2 - x.2 0 ^ 2),
      2 * x.1 0 * x.2 0)

/-- The inverse of `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` in ambient
coordinates: `TauCeti.halfPlaneSqrt` recovers the two normal coordinates from the first two
coordinates. -/
noncomputable def prodHalfSpaceAmbientInv (p q : ℕ) (v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))) :
    EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)) :=
  (euclideanHalfSpaceBoundaryNormalEquiv p
      ((EuclideanSpace.finAddEquivProd (euclideanHalfSpaceBoundaryProj (p + q)
        (euclideanHalfSpaceBoundaryProj (p + q + 1) v))).1,
        (halfPlaneSqrt (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)).1),
    euclideanHalfSpaceBoundaryNormalEquiv q
      ((EuclideanSpace.finAddEquivProd (euclideanHalfSpaceBoundaryProj (p + q)
        (euclideanHalfSpaceBoundaryProj (p + q + 1) v))).2,
        (halfPlaneSqrt (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)).2))

/-- The formula for `TauCeti.prodHalfSpaceAmbient`. -/
theorem prodHalfSpaceAmbient_apply
    (x : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) :
    prodHalfSpaceAmbient p q x =
      euclideanHalfSpaceBoundaryNormalEquiv (p + q + 1)
        (euclideanHalfSpaceBoundaryNormalEquiv (p + q)
          (EuclideanSpace.finAddEquivProd.symm
            (euclideanHalfSpaceBoundaryProj p x.1, euclideanHalfSpaceBoundaryProj q x.2),
            x.1 0 ^ 2 - x.2 0 ^ 2),
          2 * x.1 0 * x.2 0) :=
  (rfl)

/-- The formula for `TauCeti.prodHalfSpaceAmbientInv`. -/
theorem prodHalfSpaceAmbientInv_apply (v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))) :
    prodHalfSpaceAmbientInv p q v =
      (euclideanHalfSpaceBoundaryNormalEquiv p
          ((EuclideanSpace.finAddEquivProd (euclideanHalfSpaceBoundaryProj (p + q)
            (euclideanHalfSpaceBoundaryProj (p + q + 1) v))).1,
            (halfPlaneSqrt (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)).1),
        euclideanHalfSpaceBoundaryNormalEquiv q
          ((EuclideanSpace.finAddEquivProd (euclideanHalfSpaceBoundaryProj (p + q)
            (euclideanHalfSpaceBoundaryProj (p + q + 1) v))).2,
            (halfPlaneSqrt (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)).2)) :=
  (rfl)

/-- The normal coordinate of `TauCeti.prodHalfSpaceAmbient` is `2 x₀ y₀`. -/
@[simp]
theorem prodHalfSpaceAmbient_apply_zero
    (x : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) :
    prodHalfSpaceAmbient p q x 0 = 2 * x.1 0 * x.2 0 := by
  rw [prodHalfSpaceAmbient_apply, euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]

/-- The normal coordinate of the first component of `TauCeti.prodHalfSpaceAmbientInv` is the first
coordinate of `TauCeti.halfPlaneSqrt`. -/
@[simp]
theorem prodHalfSpaceAmbientInv_fst_apply_zero (v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))) :
    (prodHalfSpaceAmbientInv p q v).1 0 =
      (halfPlaneSqrt (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)).1 := by
  rw [prodHalfSpaceAmbientInv_apply, euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]

/-- The normal coordinate of the second component of `TauCeti.prodHalfSpaceAmbientInv` is the
second coordinate of `TauCeti.halfPlaneSqrt`. -/
@[simp]
theorem prodHalfSpaceAmbientInv_snd_apply_zero (v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))) :
    (prodHalfSpaceAmbientInv p q v).2 0 =
      (halfPlaneSqrt (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)).2 := by
  rw [prodHalfSpaceAmbientInv_apply, euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]

/-- The first normal coordinate of `TauCeti.prodHalfSpaceAmbientInv` is nonnegative. -/
theorem prodHalfSpaceAmbientInv_fst_apply_zero_nonneg (v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))) :
    0 ≤ (prodHalfSpaceAmbientInv p q v).1 0 := by
  rw [prodHalfSpaceAmbientInv_fst_apply_zero]
  exact halfPlaneSqrt_fst_nonneg _

/-- The second normal coordinate of `TauCeti.prodHalfSpaceAmbientInv` is nonnegative. -/
theorem prodHalfSpaceAmbientInv_snd_apply_zero_nonneg (v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))) :
    0 ≤ (prodHalfSpaceAmbientInv p q v).2 0 := by
  rw [prodHalfSpaceAmbientInv_snd_apply_zero]
  exact halfPlaneSqrt_snd_nonneg _

/-- `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` is `TauCeti.prodHalfSpaceAmbient`
in ambient coordinates. -/
theorem coe_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply
    (z : EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1)) :
    (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z).val =
      prodHalfSpaceAmbient p q (z.1.val, z.2.val) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [prodHalfSpaceAmbient]
  · rw [← euclideanHalfSpaceBoundaryProj_apply, ← euclideanHalfSpaceBoundaryProj_apply,
      euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply]
    simp [prodHalfSpaceAmbient]

/-- `TauCeti.prodHalfSpaceAmbientInv` is a right inverse of `TauCeti.prodHalfSpaceAmbient` on the
half-space. -/
@[simp]
theorem prodHalfSpaceAmbient_prodHalfSpaceAmbientInv {v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))}
    (hv : 0 ≤ v 0) : prodHalfSpaceAmbient p q (prodHalfSpaceAmbientInv p q v) = v := by
  have h := quadrantSq_halfPlaneSqrt (q := (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)) hv
  rw [Prod.ext_iff, quadrantSq_fst, quadrantSq_snd] at h
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa [prodHalfSpaceAmbient, prodHalfSpaceAmbientInv] using h.1
  rw [← euclideanHalfSpaceBoundaryProj_apply, ← euclideanHalfSpaceBoundaryProj_apply]
  simp only [prodHalfSpaceAmbient, prodHalfSpaceAmbientInv,
    euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceBoundaryNormalEquiv,
    euclideanHalfSpaceBoundaryNormalEquiv_apply_zero, Prod.mk.eta,
    ContinuousLinearEquiv.symm_apply_apply]
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]
    exact h.2
  · rw [euclideanHalfSpaceBoundaryNormalEquiv_apply_succ, euclideanHalfSpaceBoundaryProj_apply]

/-- `TauCeti.prodHalfSpaceAmbientInv` is a left inverse of `TauCeti.prodHalfSpaceAmbient` on the
product of the two half-spaces. -/
@[simp]
theorem prodHalfSpaceAmbientInv_prodHalfSpaceAmbient
    {x : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))}
    (h₁ : 0 ≤ x.1 0) (h₂ : 0 ≤ x.2 0) :
    prodHalfSpaceAmbientInv p q (prodHalfSpaceAmbient p q x) = x := by
  have h := halfPlaneSqrt_quadrantSq (p := (x.1 0, x.2 0)) h₁ h₂
  rw [quadrantSq_apply] at h
  simp only [prodHalfSpaceAmbientInv, prodHalfSpaceAmbient,
    euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceBoundaryNormalEquiv,
    euclideanHalfSpaceBoundaryNormalEquiv_apply_zero, ContinuousLinearEquiv.apply_symm_apply, h,
    euclideanHalfSpaceBoundaryNormalEquiv_euclideanHalfSpaceBoundaryProj]

/-- The inverse of `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` is
`TauCeti.prodHalfSpaceAmbientInv` in ambient coordinates: its two components are the two
components of `prodHalfSpaceAmbientInv`, whose normal coordinates are nonnegative. -/
theorem euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm_apply
    (y : EuclideanHalfSpace (p + q + 1 + 1)) :
    (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q).symm y =
      (⟨(prodHalfSpaceAmbientInv p q y.val).1, prodHalfSpaceAmbientInv_fst_apply_zero_nonneg _⟩,
        ⟨(prodHalfSpaceAmbientInv p q y.val).2,
          prodHalfSpaceAmbientInv_snd_apply_zero_nonneg _⟩) := by
  rw [Homeomorph.symm_apply_eq]
  apply Subtype.ext
  rw [coe_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply]
  exact (prodHalfSpaceAmbient_prodHalfSpaceAmbientInv y.property).symm

/-- Off the corner, the image of a point under
`TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` has coordinates
`(2 x₀ y₀, x₀² - y₀²) ≠ 0`. -/
theorem euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply_ne_zero
    {z : EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1)}
    (hz : z.1.val 0 ≠ 0 ∨ z.2.val 0 ≠ 0) :
    ((euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z).val 0,
      euclideanHalfSpaceBoundaryProj (p + q + 1)
        (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z).val 0) ≠ 0 := by
  rw [euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero,
    euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply,
    euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]
  intro h
  have h₀ := (quadrantSq_eq_zero_iff (p := (z.1.val 0, z.2.val 0))).1 (by rwa [quadrantSq_apply])
  rw [Prod.ext_iff] at h₀
  rcases hz with hz | hz
  exacts [hz h₀.1, hz h₀.2]

end Ambient

/-! ### The rounded square of collar depths -/

section RoundedSquare

open _root_.TauCeti.EuclideanHalfSpace

/-- Rounding the corner of the product of two half-lines. -/
local notation "ρ₀" => euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph 0 0

/-- The image of the square `[0, 1)²` of pairs of collar depths in the half-plane, after rounding
its corner. -/
noncomputable def roundedSquare : TopologicalSpace.Opens (EuclideanHalfSpace (1 + 1)) :=
  ⟨ρ₀ '' ((normalIioOpens 1 : Set _) ×ˢ (normalIioOpens 1 : Set _)),
    (ρ₀).isOpenMap _ ((normalIioOpens 1).isOpen.prod (normalIioOpens 1).isOpen)⟩

/-- A point of the half-plane is in the rounded square exactly when both coordinates of its
preimage in the quadrant are less than one. -/
@[simp]
theorem mem_roundedSquare_iff {w : EuclideanHalfSpace (1 + 1)} :
    w ∈ roundedSquare ↔ ((ρ₀).symm w).1.val 0 < 1 ∧ ((ρ₀).symm w).2.val 0 < 1 := by
  -- Membership in the open set `roundedSquare` is membership in its carrier, the image under `ρ₀`.
  change w ∈ ρ₀ '' _ ↔ _
  rw [← (ρ₀).preimage_symm, Set.mem_preimage, Set.mem_prod, SetLike.mem_coe, SetLike.mem_coe,
    mem_normalIioOpens, mem_normalIioOpens]

/-- The square of collar depths is homeomorphic to its rounded image. -/
noncomputable def roundedSquareHomeomorph : normalIioOpens 1 × normalIioOpens 1 ≃ₜ roundedSquare :=
  (Homeomorph.Set.prod _ _).symm.trans ((ρ₀).image _)

/-- Near `(x, 0)`, the two collar depths read from a point of the rounded square are less than
`δ > 0`. -/
theorem eventually_normalCoord_lt_roundedSquareHomeomorph_symm {X : Type*} [TopologicalSpace X]
    {δ : ℝ} (hδ : 0 < δ) (x : X) :
    ∀ᶠ v in nhds (x, roundedSquareHomeomorph (normalIioOpensZero one_pos,
        normalIioOpensZero one_pos)),
      ((roundedSquareHomeomorph.symm v.2).1 : EuclideanHalfSpace 1).val 0 < δ ∧
        ((roundedSquareHomeomorph.symm v.2).2 : EuclideanHalfSpace 1).val 0 < δ := by
  have hopen : IsOpen {r : normalIioOpens 1 × normalIioOpens 1 |
      (r.1 : EuclideanHalfSpace 1).val 0 < δ ∧ (r.2 : EuclideanHalfSpace 1).val 0 < δ} :=
    have h₁ : Continuous fun r : normalIioOpens 1 × normalIioOpens 1 ↦
        (r.1 : EuclideanHalfSpace 1).val 0 := by fun_prop
    have h₂ : Continuous fun r : normalIioOpens 1 × normalIioOpens 1 ↦
        (r.2 : EuclideanHalfSpace 1).val 0 := by fun_prop
    (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)
  refine (hopen.preimage (roundedSquareHomeomorph.symm.continuous.comp continuous_snd)).mem_nhds ?_
  simpa [coe_normalIioOpensZero] using hδ

/-- The rounding of the square of collar depths is complex squaring. -/
@[simp]
theorem coe_roundedSquareHomeomorph_apply (z : normalIioOpens 1 × normalIioOpens 1) :
    (roundedSquareHomeomorph z : EuclideanHalfSpace (1 + 1)) =
      ρ₀ ((z.1 : EuclideanHalfSpace 1), (z.2 : EuclideanHalfSpace 1)) :=
  (rfl)

/-- The collar depths of a point of the rounded square are its preimage in the quadrant. -/
theorem coe_roundedSquareHomeomorph_symm_apply (w : roundedSquare) :
    Prod.map Subtype.val Subtype.val (roundedSquareHomeomorph.symm w) =
      (ρ₀).symm (w : EuclideanHalfSpace (1 + 1)) := by
  obtain ⟨z, rfl⟩ := roundedSquareHomeomorph.surjective w
  rw [Homeomorph.symm_apply_apply, coe_roundedSquareHomeomorph_apply, Homeomorph.symm_apply_apply,
    Prod.map_apply]

/-- The first collar depth of a point of the rounded square. -/
@[simp]
theorem coe_roundedSquareHomeomorph_symm_apply_fst (w : roundedSquare) :
    ((roundedSquareHomeomorph.symm w).1 : EuclideanHalfSpace 1) =
      ((ρ₀).symm (w : EuclideanHalfSpace (1 + 1))).1 :=
  congrArg Prod.fst (coe_roundedSquareHomeomorph_symm_apply w)

/-- The second collar depth of a point of the rounded square. -/
@[simp]
theorem coe_roundedSquareHomeomorph_symm_apply_snd (w : roundedSquare) :
    ((roundedSquareHomeomorph.symm w).2 : EuclideanHalfSpace 1) =
      ((ρ₀).symm (w : EuclideanHalfSpace (1 + 1))).2 :=
  congrArg Prod.snd (coe_roundedSquareHomeomorph_symm_apply w)

end RoundedSquare

end TauCeti
