/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Model
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Real.Sqrt

/-!
# Smoothing the corner of a product of half-spaces

The closed quadrant `[0, ∞)²` is homeomorphic to the closed half-plane `[0, ∞) × ℝ` by
`(a, b) ↦ (2ab, a² - b²)`, which is complex squaring `z ↦ z²` for `z = a + bi`, with the two
coordinates of `z²` exchanged (`TauCeti.cornerHomeomorph`). It carries the two edges `a = 0` and
`b = 0` of the quadrant onto the boundary line `{0} × ℝ` of the half-plane. Its inverse is given by
square roots: `(u, w) ↦ (√((r + w) / 2), √((r - w) / 2))` with `r = √(u² + w²)`.

Splitting off the normal coordinate of a half-space,
`EuclideanHalfSpace (n + 1) ≃ₜ ℝⁿ × ℝ≥0` (`TauCeti.euclideanHalfSpaceHomeomorphProd`), a product of
two Euclidean half-spaces is consequently homeomorphic to a Euclidean half-space, by a
homeomorphism that carries the union of the two boundary faces onto the boundary hyperplane:

* `TauCeti.halfSpaceProdHalfSpaceHomeomorph p q`:
  `EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1) ≃ₜ EuclideanHalfSpace (p + q + 1 + 1)`,
  whose zeroth coordinate is `2 x₀ y₀` (`TauCeti.halfSpaceProdHalfSpaceHomeomorph_apply_zero`);
  it vanishes exactly when `x₀ = 0` or `y₀ = 0`.

The products of a Euclidean space with a half-space, on either side, are half-spaces through a
linear rearrangement of coordinates which keeps the normal coordinate of the half-space factor:

* `TauCeti.euclideanSpaceProdHalfSpaceHomeomorph p q`:
  `EuclideanSpace ℝ (Fin p) × EuclideanHalfSpace (q + 1) ≃ₜ EuclideanHalfSpace (p + q + 1)`;
* `TauCeti.halfSpaceProdEuclideanSpaceHomeomorph p q`:
  `EuclideanHalfSpace (p + 1) × EuclideanSpace ℝ (Fin q) ≃ₜ EuclideanHalfSpace (p + q + 1)`.

These are the local models of a product of topological manifolds with boundary, whose boundary is
the union `∂M₁ × M₂ ∪ M₁ × ∂M₂`: the product is again a topological manifold with boundary. The
homeomorphism of the quadrant is not a diffeomorphism, since its derivative vanishes at the corner,
so for smooth manifolds the product is a manifold with corners, and the corner structure is extra
data, recorded for instance by a stratification by faces.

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

/-- **The closed quadrant is homeomorphic to the closed half-plane**, by `(a, b) ↦ (2ab, a² - b²)`:
complex squaring `z ↦ z²` for `z = a + bi`, with the imaginary part of `z²` in the first
coordinate. Its inverse is `(u, w) ↦ (√((r + w) / 2), √((r - w) / 2))` with `r = √(u² + w²)`. -/
noncomputable def cornerHomeomorph : ℝ≥0 × ℝ≥0 ≃ₜ ℝ≥0 × ℝ where
  toFun p := (2 * p.1 * p.2, (p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2)
  invFun q := (⟨√((√((q.1 : ℝ) ^ 2 + q.2 ^ 2) + q.2) / 2), Real.sqrt_nonneg _⟩,
    ⟨√((√((q.1 : ℝ) ^ 2 + q.2 ^ 2) - q.2) / 2), Real.sqrt_nonneg _⟩)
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
    (Continuous.subtype_mk (by fun_prop) _).prodMk (Continuous.subtype_mk (by fun_prop) _)

/-- `TauCeti.cornerHomeomorph` sends `(a, b)` to `(2ab, a² - b²)`. -/
@[simp]
theorem cornerHomeomorph_apply (p : ℝ≥0 × ℝ≥0) :
    cornerHomeomorph p = (2 * p.1 * p.2, (p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) :=
  (rfl)

/-! ### Splitting off the normal coordinate of a half-space -/

/-- The Euclidean half-space `EuclideanHalfSpace (n + 1)` as the product of the boundary hyperplane
`ℝⁿ` and the nonnegative normal coordinate, through the coordinates of
`TauCeti.euclideanHalfSpaceBoundaryNormalEquiv`. -/
noncomputable def euclideanHalfSpaceHomeomorphProd (n : ℕ) :
    EuclideanHalfSpace (n + 1) ≃ₜ EuclideanSpace ℝ (Fin n) × ℝ≥0 where
  toFun x := (((euclideanHalfSpaceBoundaryNormalEquiv n).symm x.val).1, ⟨x.val 0, x.property⟩)
  invFun p := ⟨euclideanHalfSpaceBoundaryNormalEquiv n (p.1, p.2), by simp⟩
  left_inv x := by
    refine EuclideanHalfSpace.ext _ _ ?_
    have h := (euclideanHalfSpaceBoundaryNormalEquiv n).apply_symm_apply x.val
    rwa [← Prod.mk.eta (p := (euclideanHalfSpaceBoundaryNormalEquiv n).symm x.val),
      euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_snd] at h
  right_inv p := by
    refine Prod.ext ?_ (NNReal.eq ?_)
    · simp
    · exact euclideanHalfSpaceBoundaryNormalEquiv_apply_zero n p.1 p.2
  continuous_toFun :=
    (continuous_fst.comp ((euclideanHalfSpaceBoundaryNormalEquiv n).symm.continuous.comp
      continuous_subtypeVal)).prodMk
      (Continuous.subtype_mk ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal) _)
  continuous_invFun := Continuous.subtype_mk
    ((euclideanHalfSpaceBoundaryNormalEquiv n).continuous.comp
      (continuous_fst.prodMk (NNReal.continuous_coe.comp continuous_snd))) _

/-- The first factor of `TauCeti.euclideanHalfSpaceHomeomorphProd` deletes the normal
coordinate. -/
@[simp]
theorem euclideanHalfSpaceHomeomorphProd_fst {n : ℕ} (x : EuclideanHalfSpace (n + 1)) :
    (euclideanHalfSpaceHomeomorphProd n x).1 = euclideanHalfSpaceBoundaryProj n x.val :=
  euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_fst n x.val

/-- The `ℝ≥0` factor of `TauCeti.euclideanHalfSpaceHomeomorphProd` is the normal coordinate. -/
@[simp]
theorem coe_euclideanHalfSpaceHomeomorphProd_snd {n : ℕ} (x : EuclideanHalfSpace (n + 1)) :
    ((euclideanHalfSpaceHomeomorphProd n x).2 : ℝ) = x.val 0 :=
  (rfl)

/-- The normal coordinate of the inverse of `TauCeti.euclideanHalfSpaceHomeomorphProd` is the
`ℝ≥0` factor. -/
@[simp]
theorem euclideanHalfSpaceHomeomorphProd_symm_apply_zero {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × ℝ≥0) :
    ((euclideanHalfSpaceHomeomorphProd n).symm p).val 0 = p.2 :=
  euclideanHalfSpaceBoundaryNormalEquiv_apply_zero n p.1 p.2

/-! ### Products of half-spaces -/

/-- **The product of a Euclidean space and a half-space is a half-space**: `ℝᵖ × H^(q + 1)` is
homeomorphic to `H^(p + q + 1)` by a linear rearrangement of the coordinates which keeps the
normal coordinate of the half-space factor in coordinate zero
(`TauCeti.euclideanSpaceProdHalfSpaceHomeomorph_apply_zero`). -/
noncomputable def euclideanSpaceProdHalfSpaceHomeomorph (p q : ℕ) :
    EuclideanSpace ℝ (Fin p) × EuclideanHalfSpace (q + 1) ≃ₜ EuclideanHalfSpace (p + q + 1) :=
  ((Homeomorph.refl _).prodCongr (euclideanHalfSpaceHomeomorphProd q)).trans <|
    (Homeomorph.prodAssoc _ _ _).symm.trans <|
      (EuclideanSpace.finAddEquivProd.symm.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
        (euclideanHalfSpaceHomeomorphProd (p + q)).symm

/-- The normal coordinate of `TauCeti.euclideanSpaceProdHalfSpaceHomeomorph` is that of the
half-space factor. -/
@[simp]
theorem euclideanSpaceProdHalfSpaceHomeomorph_apply_zero {p q : ℕ}
    (z : EuclideanSpace ℝ (Fin p) × EuclideanHalfSpace (q + 1)) :
    (euclideanSpaceProdHalfSpaceHomeomorph p q z).val 0 = z.2.val 0 :=
  -- `euclideanSpaceProdHalfSpaceHomeomorph p q z` unfolds to the inverse of
  -- `euclideanHalfSpaceHomeomorphProd (p + q)` at a pair whose `ℝ≥0` factor is that of
  -- `euclideanHalfSpaceHomeomorphProd q z.2`.
  euclideanHalfSpaceHomeomorphProd_symm_apply_zero
    (EuclideanSpace.finAddEquivProd.symm (z.1, (euclideanHalfSpaceHomeomorphProd q z.2).1),
      (euclideanHalfSpaceHomeomorphProd q z.2).2)

/-- **The product of a half-space and a Euclidean space is a half-space**: `H^(p + 1) × ℝ^q` is
homeomorphic to `H^(p + q + 1)` by a linear rearrangement of the coordinates which keeps the
normal coordinate of the half-space factor in coordinate zero
(`TauCeti.halfSpaceProdEuclideanSpaceHomeomorph_apply_zero`). -/
noncomputable def halfSpaceProdEuclideanSpaceHomeomorph (p q : ℕ) :
    EuclideanHalfSpace (p + 1) × EuclideanSpace ℝ (Fin q) ≃ₜ EuclideanHalfSpace (p + q + 1) :=
  ((euclideanHalfSpaceHomeomorphProd p).prodCongr (Homeomorph.refl _)).trans <|
    (Homeomorph.prodAssoc _ _ _).trans <|
      ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _)).trans <|
        (Homeomorph.prodAssoc _ _ _).symm.trans <|
          (EuclideanSpace.finAddEquivProd.symm.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
            (euclideanHalfSpaceHomeomorphProd (p + q)).symm

/-- The normal coordinate of `TauCeti.halfSpaceProdEuclideanSpaceHomeomorph` is that of the
half-space factor. -/
@[simp]
theorem halfSpaceProdEuclideanSpaceHomeomorph_apply_zero {p q : ℕ}
    (z : EuclideanHalfSpace (p + 1) × EuclideanSpace ℝ (Fin q)) :
    (halfSpaceProdEuclideanSpaceHomeomorph p q z).val 0 = z.1.val 0 :=
  -- `halfSpaceProdEuclideanSpaceHomeomorph p q z` unfolds to the inverse of
  -- `euclideanHalfSpaceHomeomorphProd (p + q)` at a pair whose `ℝ≥0` factor is that of
  -- `euclideanHalfSpaceHomeomorphProd p z.1`.
  euclideanHalfSpaceHomeomorphProd_symm_apply_zero
    (EuclideanSpace.finAddEquivProd.symm ((euclideanHalfSpaceHomeomorphProd p z.1).1, z.2),
      (euclideanHalfSpaceHomeomorphProd p z.1).2)

/-- **The product of two half-spaces is a half-space**: `H^(p + 1) × H^(q + 1)` is homeomorphic to
`H^(p + q + 2)`. The two normal coordinates `x₀`, `y₀` are mapped by `TauCeti.cornerHomeomorph` to
`(2 x₀ y₀, x₀² - y₀²)`, placed in the coordinates zero and one, and the tangential coordinates of
the factors fill the remaining ones. The union of the two boundary faces `x₀ = 0` and `y₀ = 0` is
carried onto the boundary hyperplane
(`TauCeti.halfSpaceProdHalfSpaceHomeomorph_apply_zero_eq_zero_iff`). -/
noncomputable def halfSpaceProdHalfSpaceHomeomorph (p q : ℕ) :
    EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1) ≃ₜ
      EuclideanHalfSpace (p + q + 1 + 1) :=
  ((euclideanHalfSpaceHomeomorphProd p).prodCongr (euclideanHalfSpaceHomeomorphProd q)).trans <|
    (Homeomorph.prodProdProdComm _ _ _ _).trans <|
      (EuclideanSpace.finAddEquivProd.symm.toHomeomorph.prodCongr cornerHomeomorph).trans <|
        ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _)).trans <|
          (Homeomorph.prodAssoc _ _ _).symm.trans <|
            ((euclideanHalfSpaceBoundaryNormalEquiv (p + q)).toHomeomorph.prodCongr
              (Homeomorph.refl _)).trans
              (euclideanHalfSpaceHomeomorphProd (p + q + 1)).symm

/-- The normal coordinate of `TauCeti.halfSpaceProdHalfSpaceHomeomorph` is `2 x₀ y₀`, for the
normal coordinates `x₀`, `y₀` of the two factors. -/
@[simp]
theorem halfSpaceProdHalfSpaceHomeomorph_apply_zero {p q : ℕ}
    (z : EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1)) :
    (halfSpaceProdHalfSpaceHomeomorph p q z).val 0 = 2 * z.1.val 0 * z.2.val 0 := by
  -- `halfSpaceProdHalfSpaceHomeomorph p q z` unfolds to the inverse of
  -- `euclideanHalfSpaceHomeomorphProd (p + q + 1)` at a pair whose `ℝ≥0` factor is the first
  -- coordinate of `cornerHomeomorph` at the normal coordinates `a`, `b` of the two factors.
  set x := euclideanHalfSpaceHomeomorphProd p z.1
  set y := euclideanHalfSpaceHomeomorphProd q z.2
  have h := euclideanHalfSpaceHomeomorphProd_symm_apply_zero
    (euclideanHalfSpaceBoundaryNormalEquiv (p + q)
      (EuclideanSpace.finAddEquivProd.symm (x.1, y.1), (cornerHomeomorph (x.2, y.2)).2),
      (cornerHomeomorph (x.2, y.2)).1)
  rw [cornerHomeomorph_apply, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat,
    coe_euclideanHalfSpaceHomeomorphProd_snd, coe_euclideanHalfSpaceHomeomorphProd_snd] at h
  exact h

/-- `TauCeti.halfSpaceProdHalfSpaceHomeomorph` carries the union of the boundary faces of the two
factors onto the boundary hyperplane of the half-space. -/
theorem halfSpaceProdHalfSpaceHomeomorph_apply_zero_eq_zero_iff {p q : ℕ}
    (z : EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1)) :
    (halfSpaceProdHalfSpaceHomeomorph p q z).val 0 = 0 ↔ z.1.val 0 = 0 ∨ z.2.val 0 = 0 := by
  rw [halfSpaceProdHalfSpaceHomeomorph_apply_zero, mul_eq_zero, mul_eq_zero]
  simp

end TauCeti
