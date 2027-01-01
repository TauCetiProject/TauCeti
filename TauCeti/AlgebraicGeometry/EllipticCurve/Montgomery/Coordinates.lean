/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Pair
public import TauCeti.GroupTheory.GroupAction.Orbit.IntUnits
import TauCeti.Data.Int.Round

/-!
# The coordinate pair and the projective `x`-coordinate of a Montgomery point

A native point of the monic Montgomery model `TauCeti.Montgomery.model A B`, the Weierstrass
curve `y'² = x'³ + A B x'² + B² x'`, comes from the point `(x, y) = (x' / B, y' / B²)` of the
Montgomery curve `B y² = x³ + A x² + x`. Montgomery's `x`-only arithmetic tracks the Montgomery
coordinate `x = x' / B` as a raw pair, so the **coordinate pair** of a native point is `(1, 0)`
at infinity and `(x', B)` at an affine point `(x', y')`. It is Mathlib's
`WeierstrassCurve.Affine.Point.xRep`, which represents the Weierstrass coordinate `x'`, with its
second entry scaled by `B`.

For `B ≠ 0` the coordinate pair is never `(0, 0)`; its second field vanishes exactly at infinity
and its first field exactly at the distinguished point of order two `(0, 0)`. It is invariant
under negation. Over a field, the coordinate pair defines the **projective `x`-coordinate**, a
point of `ℙ K (Fin 2 → K)`, and two native points have the same projective `x`-coordinate, or
equivalently coordinate pairs with vanishing cross difference, exactly when they are equal or
negatives of each other. This is what makes `x`-only arithmetic well defined on the native
point group up to sign.

Applied to scalar multiples of one point `Q`, this gives the cross-difference criterion behind
the second stage of the elliptic-curve factorization method: the coordinate pairs of `[m] Q` and
`[n] Q` have vanishing cross difference exactly when `[m - n] Q = 0` or `[m + n] Q = 0`. So if
`[q] Q = 0`, writing `q = i w ± j` with `0 ≤ j` and `2 j ≤ w` for a fixed step `w > 0` (see
`Int.exists_two_mul_abs_sub_mul_le`) makes the cross difference of the coordinate pairs of
`[i w] Q` and `[j] Q` vanish.

Since negation is the only identification it makes, the projective `x`-coordinate identifies
the quotient of the native point group by negation, the orbit quotient of the sign action of
`ℤˣ`, with its image. That image need not be the whole projective line: `(r : 1)` comes from a
`K`-rational point exactly when `(r³ + A r² + r) / B` is a square in `K` and `r` is not the
Montgomery coordinate of a singular point. The condition on the singular point is vacuous when
`model A B` is elliptic (`2 ≠ 0`, `B ≠ 0` and `A² ≠ 4`), but it cannot be dropped in general:
`(-1 : 1)` does not lift to `y² = x³ + 2 x² + x`, although `(-1)³ + 2 (-1)² - 1 = 0` is a square.

## Main definitions

* `TauCeti.Montgomery.coordinates A B P`: the coordinate pair of a native point `P` of
  `model A B`.
* `TauCeti.Montgomery.projectiveX A hB P`: the projective `x`-coordinate of `P` over a field,
  for `hB : B ≠ 0`.
* `TauCeti.Montgomery.orbitRelQuotientEquivRangeProjectiveX`: the identification of the
  quotient of the native point group by negation with the image of the projective
  `x`-coordinate.

## Main results

* `TauCeti.Montgomery.coordinates_ne_zero` and
  `TauCeti.Montgomery.coordinates_ne_zero_of_nontrivial`: the coordinate pair is nonzero, for
  `B ≠ 0`, respectively over a nontrivial domain for any `B`.
* `TauCeti.Montgomery.coordinates_z_eq_zero_iff` and
  `TauCeti.Montgomery.coordinates_x_eq_zero_iff`: its fields vanish exactly at infinity and at
  the distinguished point of order two, respectively;
  `TauCeti.Montgomery.z_eq_zero_iff_of_cross_coordinates_eq_zero` and
  `TauCeti.Montgomery.x_eq_zero_iff_of_cross_coordinates_eq_zero` extend this to arbitrary nonzero
  representatives over a domain.
* `TauCeti.Montgomery.coordinates_neg`: the coordinate pair of `-P` is that of `P`.
* `TauCeti.Montgomery.cross_coordinates_eq_zero_iff` and
  `TauCeti.Montgomery.cross_eq_zero_iff_of_cross_coordinates_eq_zero`: over a domain, the
  coordinate pairs of `P` and `Q` (or arbitrary nonzero representatives of them) have vanishing
  cross difference exactly when `P = Q` or `P = -Q`.
* `TauCeti.Montgomery.projectiveX_eq_projectiveX_iff`: the fibres of the projective
  `x`-coordinate are the sets `{P, -P}`;
  `TauCeti.Montgomery.projectiveX_eq_projectiveX_iff_orbitRel` says the same with the orbits of
  `ℤˣ`.
* `TauCeti.Montgomery.toProj_mem_range_projectiveX_iff`: `(r : 1)` lies in the image of the
  projective `x`-coordinate exactly when `(r³ + A r² + r) / B` is a square and `r² ≠ 1` or
  `2 (A + 2 r) ≠ 0`; for an elliptic model,
  `TauCeti.Montgomery.toProj_mem_range_projectiveX_iff_isSquare` drops the second condition, and
  `TauCeti.Montgomery.isElliptic_model_of_forall_toProj_mem_range_projectiveX` shows that, when
  `2 ≠ 0`, it can be dropped for every `r` only if the model is elliptic.
* `TauCeti.Montgomery.cross_coordinates_zsmul_eq_zero_iff` and
  `TauCeti.Montgomery.cross_eq_zero_iff_zsmul_eq_zero_of_cross_coordinates_eq_zero`: the coordinate
  pairs of `[m] Q` and `[n] Q` (or arbitrary nonzero representatives of them) have vanishing cross
  difference exactly when `[m - n] Q = 0` or `[m + n] Q = 0`.
* `TauCeti.Montgomery.exists_two_mul_abs_sub_mul_le_and_cross_coordinates_eq_zero`: the stage-2
  criterion, for `[q] Q = 0` and a step `w > 0`.

## References

* P. L. Montgomery, *Speeding the Pollard and elliptic curve methods of factorization*,
  Math. Comp. 48 (1987), 243–264, §10.3.1.
* P. Zimmermann, *20 years of ECM*, ANTS VII, Lecture Notes in Computer Science 4076 (2006),
  §1 (stage 2 of the method).
-/

public section

namespace TauCeti.Montgomery

open WeierstrassCurve
open scoped LinearAlgebra.Projectivization

section CommRing

variable {R : Type*} [CommRing R]

/-- The **coordinate pair** of a native point of the monic Montgomery model `model A B`: `(1, 0)`
at infinity and `(x', B)` at the affine point `(x', y')`, which stands for the Montgomery
coordinate `x = x' / B`. It is Mathlib's `xRep` with its second entry scaled by `B`. -/
noncomputable def coordinates (A B : R) (P : (model A B).toAffine.Point) : Pair R :=
  ⟨P.xRep 0, B * P.xRep 1⟩

variable (A B : R)

/-- The coordinate pair of the point at infinity is `(1, 0)`. -/
@[simp]
theorem coordinates_zero : coordinates A B 0 = ⟨1, 0⟩ := by
  simp [coordinates]

/-- The coordinate pair of the affine point `(x', y')` is `(x', B)`. -/
@[simp]
theorem coordinates_some {x y : R} (h : (model A B).toAffine.Nonsingular x y) :
    coordinates A B (.some x y h) = ⟨x, B⟩ := by
  simp [coordinates]

/-- The coordinate pair is invariant under negation. -/
@[simp]
theorem coordinates_neg (P : (model A B).toAffine.Point) :
    coordinates A B (-P) = coordinates A B P := by
  simp [coordinates]

variable {A B}

/-- For `B ≠ 0`, the coordinate pair of a native point is nonzero. -/
@[simp]
theorem coordinates_ne_zero (hB : B ≠ 0) (P : (model A B).toAffine.Point) :
    coordinates A B P ≠ 0 := by
  have : Nontrivial R := nontrivial_of_ne B 0 hB
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def, Pair.eq_zero_iff]
  · simp [Pair.eq_zero_iff, hB]

/-- For `B ≠ 0`, the second field of the coordinate pair vanishes exactly at infinity. -/
@[simp]
theorem coordinates_z_eq_zero_iff (hB : B ≠ 0) {P : (model A B).toAffine.Point} :
    (coordinates A B P).z = 0 ↔ P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · simp [hB, Affine.Point.some_ne_zero]

end CommRing

section Domain

variable {R : Type*} [CommRing R] [NoZeroDivisors R] {A B : R}

/-- Over a nontrivial domain, the coordinate pair of a native point is nonzero, also for `B = 0`,
where the model `y² = x³` is singular at `(0, 0)`; see `coordinates_ne_zero` for the version over
an arbitrary commutative ring with `B ≠ 0`. -/
@[simp]
theorem coordinates_ne_zero_of_nontrivial [Nontrivial R] (P : (model A B).toAffine.Point) :
    coordinates A B P ≠ 0 := by
  rcases P with _ | ⟨x, y, hns⟩
  · simp [← Affine.Point.zero_def, Pair.eq_zero_iff]
  · rw [coordinates_some, Ne, Pair.eq_zero_iff]
    rintro ⟨rfl, rfl⟩
    rw [Affine.nonsingular_iff, Affine.equation_iff] at hns
    obtain ⟨he, hy⟩ := hns
    obtain rfl : y = 0 := by simpa using he
    simp at hy

/-- The coordinate pair of the distinguished point of order two is `(0, B)`. -/
@[simp]
theorem coordinates_twoTorsionPoint (hB : B ≠ 0) :
    coordinates A B (twoTorsionPoint A hB) = ⟨0, B⟩ := by
  simp [twoTorsionPoint_def]

/-- For `B ≠ 0`, the first field of the coordinate pair vanishes exactly at the distinguished
point of order two `(0, 0)`. -/
@[simp]
theorem coordinates_x_eq_zero_iff (hB : B ≠ 0) {P : (model A B).toAffine.Point} :
    (coordinates A B P).x = 0 ↔ P = twoTorsionPoint A hB := by
  have : Nontrivial R := nontrivial_of_ne B 0 hB
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, coordinates_zero, one_ne_zero, false_iff]
    exact (twoTorsionPoint_ne_zero A hB).symm
  · rw [coordinates_some, some_eq_twoTorsionPoint_iff hB]

/-- **The coordinate pairs of two native points have vanishing cross difference exactly when the
points are equal or negatives of each other**, for `B ≠ 0` over a domain. This includes the case
where one of them is the point at infinity. -/
theorem cross_coordinates_eq_zero_iff (hB : B ≠ 0) {P Q : (model A B).toAffine.Point} :
    (coordinates A B P).cross (coordinates A B Q) = 0 ↔ P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · simp [← Affine.Point.zero_def]
  · simp [← Affine.Point.zero_def, Pair.cross_def, hB, (Affine.Point.some_ne_zero _).symm]
  · simp [← Affine.Point.zero_def, Pair.cross_def, hB, Affine.Point.some_ne_zero]
  · rw [coordinates_some, coordinates_some, Pair.cross_def, ← sub_mul, mul_eq_zero, sub_eq_zero,
      or_iff_left hB]
    refine ⟨fun hx ↦ ?_, by rintro (h | h) <;> simp_all [Affine.Point.neg_some]⟩
    subst hx
    have e₁ := (Affine.equation_iff ..).mp h₁.1
    have e₂ := (Affine.equation_iff ..).mp h₂.1
    simp_rw [Affine.Point.neg_some, Affine.Point.some.injEq, true_and, ← sub_eq_zero (a := y₁),
      ← mul_eq_zero, Affine.negY]
    linear_combination e₁ - e₂

/-- For `B ≠ 0` over a domain, a nonzero representative of the coordinate pair of `P` has vanishing
second field exactly when `P` is the point at infinity. -/
theorem z_eq_zero_iff_of_cross_coordinates_eq_zero (hB : B ≠ 0)
    {P : (model A B).toAffine.Point} {S : Pair R} (hS : S ≠ 0)
    (hSP : S.cross (coordinates A B P) = 0) : S.z = 0 ↔ P = 0 := by
  rw [Pair.z_eq_zero_iff_of_cross_eq_zero hS (coordinates_ne_zero hB P) hSP,
    coordinates_z_eq_zero_iff hB]

/-- For `B ≠ 0` over a domain, a nonzero representative of the coordinate pair of `P` has vanishing
first field exactly when `P` is the distinguished point of order two `(0, 0)`. -/
theorem x_eq_zero_iff_of_cross_coordinates_eq_zero (hB : B ≠ 0)
    {P : (model A B).toAffine.Point} {S : Pair R} (hS : S ≠ 0)
    (hSP : S.cross (coordinates A B P) = 0) : S.x = 0 ↔ P = twoTorsionPoint A hB := by
  rw [Pair.x_eq_zero_iff_of_cross_eq_zero hS (coordinates_ne_zero hB P) hSP,
    coordinates_x_eq_zero_iff hB]

/-- **Representative-independent equality up to sign.** For `B ≠ 0` over a domain, nonzero
representatives of the coordinate pairs of two native points have vanishing cross difference
exactly when the points are equal or negatives of each other. -/
theorem cross_eq_zero_iff_of_cross_coordinates_eq_zero (hB : B ≠ 0)
    {P Q : (model A B).toAffine.Point} {S₁ S₂ : Pair R} (hS₁ : S₁ ≠ 0) (hS₂ : S₂ ≠ 0)
    (h₁ : S₁.cross (coordinates A B P) = 0) (h₂ : S₂.cross (coordinates A B Q) = 0) :
    S₁.cross S₂ = 0 ↔ P = Q ∨ P = -Q := by
  rw [Pair.cross_eq_zero_congr hS₁ (coordinates_ne_zero hB P) hS₂ (coordinates_ne_zero hB Q)
    h₁ h₂, cross_coordinates_eq_zero_iff hB]

end Domain

section Field

variable {K : Type*} [Field K] {A B : K}

/-- The coordinate pairs of multiples of the distinguished point of order two alternate
between infinity and that point. This includes characteristic two. -/
theorem coordinates_nsmul_twoTorsionPoint [DecidableEq K] (hB : B ≠ 0) (k : ℕ) :
    coordinates A B (k • twoTorsionPoint A hB) =
      if k % 2 = 0 then ⟨1, 0⟩ else ⟨0, B⟩ := by
  rw [← mod_addOrderOf_nsmul, addOrderOf_twoTorsionPoint]
  by_cases hk : k % 2 = 0
  · simp [hk]
  · have hk' : k % 2 = 1 := by omega
    simp [hk']

/-- The **projective `x`-coordinate** of a native point of `model A B` over a field, for
`B ≠ 0`: the point of the projective line `ℙ K (Fin 2 → K)` defined by its coordinate pair. It is
`(1 : 0)` at infinity and `(x' : B)` at the affine point `(x', y')`. -/
noncomputable def projectiveX (A : K) (hB : B ≠ 0) (P : (model A B).toAffine.Point) :
    ℙ K (Fin 2 → K) :=
  (coordinates A B P).toProj (coordinates_ne_zero hB P)

theorem projectiveX_def (hB : B ≠ 0) (P : (model A B).toAffine.Point) :
    projectiveX A hB P = (coordinates A B P).toProj (coordinates_ne_zero hB P) := (rfl)

/-- **The fibres of the projective `x`-coordinate.** Two native points have the same projective
`x`-coordinate exactly when they are equal or negatives of each other. -/
theorem projectiveX_eq_projectiveX_iff (hB : B ≠ 0) {P Q : (model A B).toAffine.Point} :
    projectiveX A hB P = projectiveX A hB Q ↔ P = Q ∨ P = -Q := by
  rw [projectiveX_def, projectiveX_def, Pair.toProj_eq_toProj_iff,
    cross_coordinates_eq_zero_iff hB]

/-- The projective `x`-coordinate is invariant under negation. -/
@[simp]
theorem projectiveX_neg (hB : B ≠ 0) (P : (model A B).toAffine.Point) :
    projectiveX A hB (-P) = projectiveX A hB P :=
  (projectiveX_eq_projectiveX_iff hB).mpr (.inr rfl)

/-- **The rational points of the projective line that lift to the curve.** For `B ≠ 0`, the point
`(r : 1)` is the projective `x`-coordinate of a native point exactly when `(r³ + A r² + r) / B` is
a square in `K` and `r` is not the coordinate of a singular point, that is, `r² ≠ 1` or
`2 (A + 2 r) ≠ 0`; the point `(1 : 0)` is always that of infinity. The second condition is
automatic when the model is elliptic: see `toProj_mem_range_projectiveX_iff_isSquare`. -/
theorem toProj_mem_range_projectiveX_iff (hB : B ≠ 0) (r : K) :
    Pair.toProj ⟨r, 1⟩ (Pair.ne_zero_iff.mpr (.inr one_ne_zero)) ∈ Set.range (projectiveX A hB) ↔
      IsSquare ((r ^ 3 + A * r ^ 2 + r) / B) ∧ (r ^ 2 ≠ 1 ∨ 2 * (A + 2 * r) ≠ 0) := by
  constructor
  · rintro ⟨_ | ⟨x, y, h⟩, hP⟩
    · rw [projectiveX_def, Pair.toProj_eq_toProj_iff] at hP
      simp [← Affine.Point.zero_def, Pair.cross_def] at hP
    · rw [projectiveX_def, Pair.toProj_eq_toProj_iff, coordinates_some, Pair.cross_def] at hP
      obtain rfl : x = B * r := by linear_combination hP
      obtain ⟨t, rfl⟩ : ∃ t, y = B ^ 2 * t := ⟨y / B ^ 2, by field_simp⟩
      obtain ⟨he, hr⟩ := (nonsingular_model_iff_sq_ne_one_or hB r t).mp h
      refine ⟨⟨t, ?_⟩, hr⟩
      rw [← he]
      field_simp
  · rintro ⟨⟨t, ht⟩, hr⟩
    refine ⟨.some _ _ ((nonsingular_model_iff_sq_ne_one_or hB r t).mpr ⟨?_, hr⟩), ?_⟩
    · rw [div_eq_iff hB] at ht
      linear_combination -ht
    · rw [projectiveX_def, Pair.toProj_eq_toProj_iff, coordinates_some, Pair.cross_def]
      ring

/-- **The rational points of the projective line that lift to an elliptic curve.** For an elliptic
model, the point `(r : 1)` is the projective `x`-coordinate of a native point exactly when
`(r³ + A r² + r) / B` is a square in `K`. -/
theorem toProj_mem_range_projectiveX_iff_isSquare [(model A B).IsElliptic] (hB : B ≠ 0) (r : K) :
    Pair.toProj ⟨r, 1⟩ (Pair.ne_zero_iff.mpr (.inr one_ne_zero)) ∈ Set.range (projectiveX A hB) ↔
      IsSquare ((r ^ 3 + A * r ^ 2 + r) / B) := by
  obtain ⟨h₂, -, hA⟩ := isElliptic_model_iff_ne_zero.mp ‹(model A B).IsElliptic›
  rw [toProj_mem_range_projectiveX_iff, and_iff_left]
  by_contra! h
  refine hA ?_
  linear_combination (A - 2 * r) * (mul_eq_zero.mp h.2).resolve_left h₂ + 4 * h.1

/-- **The square condition alone forces ellipticity.** Over a field with `2 ≠ 0`, let `B ≠ 0`. If
`(r : 1)` is the projective `x`-coordinate of a native point whenever `(r³ + A r² + r) / B` is a
square in `K`, then the model is elliptic: otherwise this fails at the coordinate `r = -A / 2` of
the singular point. This is the converse of `toProj_mem_range_projectiveX_iff_isSquare`. -/
theorem isElliptic_model_of_forall_toProj_mem_range_projectiveX (h₂ : (2 : K) ≠ 0) (hB : B ≠ 0)
    (h : ∀ r : K, IsSquare ((r ^ 3 + A * r ^ 2 + r) / B) →
      Pair.toProj ⟨r, 1⟩ (Pair.ne_zero_iff.mpr (.inr one_ne_zero)) ∈
        Set.range (projectiveX A hB)) :
    (model A B).IsElliptic := by
  refine isElliptic_model_iff_ne_zero.mpr ⟨h₂, hB, fun hA ↦ ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, A = -2 * r := ⟨-A / 2, by field_simp⟩
  have hr : r ^ 2 = 1 := by
    refine mul_left_cancel₀ (mul_ne_zero h₂ h₂) ?_
    linear_combination hA
  have hr₀ : r ^ 3 + -2 * r * r ^ 2 + r = 0 := by linear_combination -r * hr
  have hs := h r (by rw [hr₀, zero_div]; exact .zero)
  rw [toProj_mem_range_projectiveX_iff] at hs
  exact hs.2.elim (· hr) (· (by ring))

variable [DecidableEq K]

/-- **The cross-difference criterion for scalar multiples.** For `B ≠ 0`, the coordinate pairs of
`[m] Q` and `[n] Q` have vanishing cross difference exactly when `[m - n] Q = 0` or
`[m + n] Q = 0`. -/
theorem cross_coordinates_zsmul_eq_zero_iff (hB : B ≠ 0) {Q : (model A B).toAffine.Point}
    {m n : ℤ} :
    (coordinates A B (m • Q)).cross (coordinates A B (n • Q)) = 0 ↔
      (m - n) • Q = 0 ∨ (m + n) • Q = 0 := by
  rw [cross_coordinates_eq_zero_iff hB, sub_zsmul, add_zsmul, add_neg_eq_zero,
    add_eq_zero_iff_eq_neg]

/-- **The cross-difference criterion for arbitrary nonzero representatives of scalar multiples.**
For `B ≠ 0`, nonzero representatives of the coordinate pairs of `[m] Q` and `[n] Q` have vanishing
cross difference exactly when `[m - n] Q = 0` or `[m + n] Q = 0`. -/
theorem cross_eq_zero_iff_zsmul_eq_zero_of_cross_coordinates_eq_zero (hB : B ≠ 0)
    {Q : (model A B).toAffine.Point} {m n : ℤ} {S₁ S₂ : Pair K}
    (hS₁ : S₁ ≠ 0) (hS₂ : S₂ ≠ 0)
    (h₁ : S₁.cross (coordinates A B (m • Q)) = 0)
    (h₂ : S₂.cross (coordinates A B (n • Q)) = 0) :
    S₁.cross S₂ = 0 ↔ (m - n) • Q = 0 ∨ (m + n) • Q = 0 := by
  rw [Pair.cross_eq_zero_congr hS₁ (coordinates_ne_zero hB (m • Q)) hS₂
    (coordinates_ne_zero hB (n • Q)) h₁ h₂, cross_coordinates_zsmul_eq_zero_iff hB]

/-- If `[q] Q = 0` and `q = m + n` or `q = m - n`, then the coordinate pairs of `[m] Q` and
`[n] Q` have vanishing cross difference. -/
theorem cross_coordinates_zsmul_eq_zero_of_zsmul_eq_zero
    {Q : (model A B).toAffine.Point} {q : ℤ} (hq : q • Q = 0) {m n : ℤ}
    (h : q = m + n ∨ q = m - n) :
    (coordinates A B (m • Q)).cross (coordinates A B (n • Q)) = 0 := by
  rcases h with rfl | rfl
  · rw [add_zsmul] at hq
    rw [eq_neg_of_add_eq_zero_left hq, coordinates_neg, Pair.cross_self]
  · rw [sub_zsmul, add_neg_eq_zero] at hq
    rw [hq, Pair.cross_self]

/-- **The stage-2 cross-difference criterion.** Let `w > 0` and `[q] Q = 0`. Then there is an
integer `i` such that `j = |q - i w|` satisfies `2 j ≤ w`, so that `q = i w + j` or
`q = i w - j`, and the coordinate pairs of `[i w] Q` and `[j] Q` have vanishing cross
difference. -/
theorem exists_two_mul_abs_sub_mul_le_and_cross_coordinates_eq_zero
    {Q : (model A B).toAffine.Point} {q : ℤ} (hq : q • Q = 0) {w : ℤ} (hw : 0 < w) :
    ∃ i : ℤ, 2 * |q - i * w| ≤ w ∧
      (coordinates A B ((i * w) • Q)).cross (coordinates A B (|q - i * w| • Q)) = 0 := by
  obtain ⟨i, hi⟩ := Int.exists_two_mul_abs_sub_mul_le q hw.ne'
  rw [abs_of_pos hw] at hi
  refine ⟨i, hi, cross_coordinates_zsmul_eq_zero_of_zsmul_eq_zero hq ?_⟩
  rcases abs_choice (q - i * w) with h | h <;> rw [h]
  exacts [.inl (by ring), .inr (by ring)]

/-- **The fibres of the projective `x`-coordinate are the orbits of `ℤˣ`**, the sign action of
`±1` on the native point group. -/
theorem projectiveX_eq_projectiveX_iff_orbitRel (hB : B ≠ 0)
    {P Q : (model A B).toAffine.Point} :
    projectiveX A hB P = projectiveX A hB Q ↔ MulAction.orbitRel ℤˣ _ P Q := by
  rw [projectiveX_eq_projectiveX_iff hB, MulAction.orbitRel_intUnits_iff]

/-- **The quotient of the native point group by negation is the image of the projective
`x`-coordinate**: `projectiveX` induces a bijection from the orbit quotient of the sign action of
`ℤˣ` onto its range. -/
noncomputable def orbitRelQuotientEquivRangeProjectiveX (hB : B ≠ 0) :
    MulAction.orbitRel.Quotient ℤˣ (model A B).toAffine.Point ≃ Set.range (projectiveX A hB) :=
  (Quotient.congrRight fun _ _ ↦ (projectiveX_eq_projectiveX_iff_orbitRel hB).symm).trans
    (Setoid.quotientKerEquivRange _)

/-- The identification of the quotient by negation with the image of the projective
`x`-coordinate sends the class of `P` to the projective `x`-coordinate of `P`. -/
@[simp]
theorem coe_orbitRelQuotientEquivRangeProjectiveX_mk (hB : B ≠ 0)
    (P : (model A B).toAffine.Point) :
    (orbitRelQuotientEquivRangeProjectiveX hB (Quotient.mk _ P) : ℙ K (Fin 2 → K)) =
      projectiveX A hB P :=
  (rfl)

end Field

end TauCeti.Montgomery
