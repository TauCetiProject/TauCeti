/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.GaussianElimination
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound
import TauCeti.LinearAlgebra.QuadraticForm.IntegerPoints

/-!
# The integer points of an ellipsoid

For a square matrix `G`, a centre `t` and a bound `R` over a ring `K` with an order, the set
`G.ellipsoidPoints t R` consists of the integer vectors `x` with `(x - t)ᵀ G (x - t) ≤ R`. If the
quadratic form of `G` over an Archimedean linearly ordered field, such as `ℚ` or `ℝ`, is positive,
`0 < yᵀ G y` for `y ≠ 0`, then this set is finite; this covers positive definite `G`. If the
quadratic form is nonnegative, `0 ≤ yᵀ G y` for all `y`, then the set is empty when `R < 0`; this
covers positive semidefinite `G` when the star of `K` is trivial. The matrix `G` need not be
symmetric. The set grows with `R`, and `x ↦ -x` maps it onto the set with centre `-t`; for the
centre `0` it is symmetric.

The enumeration of Fincke and Pohst describes the same set by a sequence of one-variable
conditions. If `G` is symmetric and Gaussian elimination without pivoting leaves an upper
triangular matrix `gaussReduced G n`, as it does when the first `n - 1` pivots are nonzero, then
completing the square writes the quadratic form as `xᵀ G x = ∑ᵢ pᵢ (xᵢ + ∑_{j > i} lⱼᵢ xⱼ)²`,
with the pivots `pᵢ = gaussPivot G i` and the multipliers `lⱼᵢ = gaussLower G j i`
(`Matrix.dotProduct_mulVec_eq_sum_gaussPivot_mul_sq`). A symmetric `G` over `ℚ` or `ℝ` is
positive definite exactly when all its pivots are positive
(`Matrix.posDef_iff_forall_gaussPivot_pos`). With `wⱼ = xⱼ - tⱼ + ∑_{i > j} lᵢⱼ (xᵢ - tᵢ)`, the
tail remainders are `Tₖ = R - ∑_{j ≥ k} pⱼ wⱼ²`, so that `Tₙ = R` and `Tₖ = Tₖ₊₁ - pₖ wₖ²`. When
the pivots are moreover nonnegative, `x` lies in the set exactly when every `Tₖ` with `k ≤ n` is
nonnegative. The condition `Tₖ ≥ 0` involves only the coordinates `xₖ, …, xₙ₋₁`, which lets the
set be searched coordinate by coordinate, from the last to the first.

The ellipsoid describes the lattice vectors close to a target. Let `B` be a matrix, possibly
rectangular, and `Γ` the lattice of the vectors `B x` with `x` an integer vector. If `B t = y`,
then `(x - t)ᵀ Bᵀ B (x - t)` is the squared Euclidean distance `‖B x - y‖²`, so the vectors of
`Γ` within squared distance `R` of `y` are the `B x` with `x` an integer point of the ellipsoid of
`Bᵀ B` with centre `t` and bound `R`. There are finitely many when `x ↦ B x` is injective. Every
other vector of `Γ` has squared distance greater than `R` from `y`. So if the set is empty, every
vector of `Γ` is farther than `R` from `y`; if `t = 0`, `y = 0` and the set is `{0}`, every nonzero
vector of `Γ` has squared length greater than `R`; and in general every vector of `Γ` has squared
distance from `y` at least the least of `R` and the values of the quadratic form at the integer
points of the ellipsoid.

## Main definitions

* `Matrix.ellipsoidPoints G t R`: the integer vectors `x` with `(x - t)ᵀ G (x - t) ≤ R`.

## Main results

* `Matrix.finite_ellipsoidPoints`: if the quadratic form of `G` over an Archimedean linearly
  ordered field is positive, the set is finite.
* `Matrix.PosDef.finite_ellipsoidPoints`: in particular, the set is finite for positive definite
  `G` over an Archimedean linearly ordered field.
* `Matrix.ellipsoidPoints_eq_empty`: if the quadratic form of `G` is nonnegative, the set is empty
  when `R < 0`.
* `Matrix.PosSemidef.ellipsoidPoints_eq_empty`: in particular, for positive semidefinite `G` over
  a ring with trivial star, the set is empty when `R < 0`.
* `Matrix.ellipsoidPoints_subset_ellipsoidPoints`: the set is monotone in `R`.
* `Matrix.neg_mem_ellipsoidPoints_iff`, `Matrix.neg_ellipsoidPoints`: negation maps the set with
  centre `t` onto the set with centre `-t`.
* `Matrix.mem_ellipsoidPoints_iff_forall_sub_sum_nonneg`: the level-set description of Fincke and
  Pohst, by the tail remainders of the completed squares.
* `Matrix.mem_ellipsoidPoints_transpose_mul_self`,
  `Matrix.image_mulVec_ellipsoidPoints_transpose_mul_self`: the integer points of the ellipsoid of
  `Bᵀ B` give the lattice vectors `B x` within squared distance `R` of the target `y = B t`.
* `Matrix.le_dotProduct_of_forall_mem_ellipsoidPoints_transpose_mul_self`: the squared distance
  from the lattice to `y` is bounded below by the values at the integer points of the ellipsoid.
* `Matrix.finite_ellipsoidPoints_transpose_mul_self`: there are finitely many when `x ↦ B x` is
  injective.

## References

* U. Fincke and M. Pohst, *Improved methods for calculating vectors of short length in a lattice,
  including a complexity analysis*, Math. Comp. 44 (1985), 463–471, §2, (2.6)–(2.8).
* B. M. M. de Weger, *Algorithms for Diophantine Equations*, CWI Tract 65, Centrum voor Wiskunde
  en Informatica, Amsterdam, 1989, §3.6, printed pp. 51–53.
-/

public section

open scoped Pointwise

namespace Matrix

variable {ι K : Type*} [Fintype ι]

section Ring

variable [Ring K]

/-- The integer points of the ellipsoid of `G` with centre `t` and bound `R`: the integer vectors
`x` with `(x - t)ᵀ G (x - t) ≤ R`. -/
def ellipsoidPoints [LE K] (G : Matrix ι ι K) (t : ι → K) (R : K) : Set (ι → ℤ) :=
  {x | (Int.cast ∘ x - t) ⬝ᵥ G *ᵥ (Int.cast ∘ x - t) ≤ R}

/-- The integer points of the ellipsoid are the integer vectors `x` with
`(x - t)ᵀ G (x - t) ≤ R`. -/
theorem ellipsoidPoints_def [LE K] (G : Matrix ι ι K) (t : ι → K) (R : K) :
    G.ellipsoidPoints t R = {x | (Int.cast ∘ x - t) ⬝ᵥ G *ᵥ (Int.cast ∘ x - t) ≤ R} :=
  (rfl)

/-- An integer vector `x` is an integer point of the ellipsoid exactly when
`(x - t)ᵀ G (x - t) ≤ R`. This characterization is not a simp rule:
`neg_mem_ellipsoidPoints_iff` normalizes negated membership without expanding the predicate. -/
theorem mem_ellipsoidPoints [LE K] {G : Matrix ι ι K} {t : ι → K} {R : K} {x : ι → ℤ} :
    x ∈ G.ellipsoidPoints t R ↔ (Int.cast ∘ x - t) ⬝ᵥ G *ᵥ (Int.cast ∘ x - t) ≤ R :=
  Iff.rfl

/-- Negating an integer point of the ellipsoid with centre `-t` gives one of the ellipsoid with
centre `t`, and conversely. For the centre `0`, the set is symmetric under `x ↦ -x`. -/
@[simp]
theorem neg_mem_ellipsoidPoints_iff [LE K] {G : Matrix ι ι K} {t : ι → K} {R : K}
    {x : ι → ℤ} : -x ∈ G.ellipsoidPoints t R ↔ x ∈ G.ellipsoidPoints (-t) R := by
  have hv : (Int.cast ∘ (-x) - t : ι → K) = -(Int.cast ∘ x - -t) := by
    ext i
    simp only [Pi.sub_apply, Function.comp_apply, Pi.neg_apply, Int.cast_neg]
    abel
  rw [mem_ellipsoidPoints, mem_ellipsoidPoints, hv, mulVec_neg, neg_dotProduct, dotProduct_neg,
    neg_neg]

/-- Negation maps the integer points of the ellipsoid with centre `t` onto those of the
ellipsoid with centre `-t`. For the centre `0`, the set is symmetric under `x ↦ -x`. -/
@[simp]
theorem neg_ellipsoidPoints [LE K] (G : Matrix ι ι K) (t : ι → K) (R : K) :
    -G.ellipsoidPoints t R = G.ellipsoidPoints (-t) R := by
  ext x
  rw [Set.mem_neg, neg_mem_ellipsoidPoints_iff]

/-- The integer points of an ellipsoid form a monotone family in the bound. -/
theorem ellipsoidPoints_subset_ellipsoidPoints [Preorder K] (G : Matrix ι ι K) (t : ι → K)
    {R S : K} (h : R ≤ S) : G.ellipsoidPoints t R ⊆ G.ellipsoidPoints t S :=
  fun _ hx ↦ le_trans hx h

/-- An ellipsoid of a matrix with nonnegative quadratic form, `0 ≤ yᵀ G y` for every `y`, has no
integer points when the bound is negative. The matrix `G` need not be symmetric. -/
theorem ellipsoidPoints_eq_empty [Preorder K] {G : Matrix ι ι K}
    (hG : ∀ y : ι → K, 0 ≤ y ⬝ᵥ G *ᵥ y) (t : ι → K) {R : K} (hR : R < 0) :
    G.ellipsoidPoints t R = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦ (hR.trans_le' hx).not_ge (hG _)

/-- An ellipsoid of a positive semidefinite matrix with a negative bound has no integer points.
The star of `K` is trivial, so that the form of `G` is the one appearing in the definition. -/
theorem PosSemidef.ellipsoidPoints_eq_empty [PartialOrder K] [StarRing K] [TrivialStar K]
    {G : Matrix ι ι K} (hG : G.PosSemidef) (t : ι → K) {R : K} (hR : R < 0) :
    G.ellipsoidPoints t R = ∅ :=
  Matrix.ellipsoidPoints_eq_empty
    (fun y ↦ by simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg y) t hR

end Ring

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **An ellipsoid has finitely many integer points.** If the quadratic form of a matrix `G` over
an Archimedean linearly ordered field is positive, `0 < yᵀ G y` for every `y ≠ 0`, then only
finitely many integer vectors `x` satisfy `(x - t)ᵀ G (x - t) ≤ R`, whatever the centre `t` and
the bound `R`. The matrix `G` need not be symmetric. -/
theorem finite_ellipsoidPoints [Archimedean K] {G : Matrix ι ι K}
    (hG : ∀ y : ι → K, y ≠ 0 → 0 < y ⬝ᵥ G *ᵥ y) (t : ι → K) (R : K) :
    (G.ellipsoidPoints t R).Finite := by
  obtain ⟨c, hc, hG⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hG
  refine (TauCeti.finite_setOf_sum_mul_intCast_add_sq_le (fun _ ↦ hc) (-t) R).subset
    fun x hx ↦ ?_
  simpa [Finset.mul_sum, sub_eq_add_neg] using (hG _).trans hx

/-- **An ellipsoid of a positive definite matrix has finitely many integer points.** For a
positive definite matrix `G` over an Archimedean linearly ordered field, only finitely many
integer vectors `x` satisfy `(x - t)ᵀ G (x - t) ≤ R`, whatever the centre `t` and the bound
`R`. -/
theorem PosDef.finite_ellipsoidPoints [Archimedean K] [StarRing K] {G : Matrix ι ι K}
    (hG : G.PosDef) (t : ι → K) (R : K) : (G.ellipsoidPoints t R).Finite := by
  refine Matrix.finite_ellipsoidPoints (fun y hy ↦ ?_) t R
  obtain ⟨i, -⟩ := Function.ne_iff.1 hy
  have : Nonempty ι := ⟨i⟩
  have := hG.trivialStar
  simpa only [star_trivial] using (posDef_iff_dotProduct_mulVec.1 hG).2 hy

/-- **The level-set description of Fincke and Pohst.** Let `G` be symmetric, such that
elimination without pivoting leaves an upper triangular matrix `gaussReduced G n`, with
nonnegative pivots `pⱼ = gaussPivot G j`. Both hold when all pivots are positive, that is, for
positive definite `G` over `ℚ` or `ℝ`; the first holds whenever the first `n - 1` pivots are
nonzero, see `Matrix.isLU_gaussLower_gaussReduced`. For an integer vector `x`, write
`lᵢⱼ = gaussLower G i j` and `wⱼ = xⱼ - tⱼ + ∑_{i > j} lᵢⱼ (xᵢ - tᵢ)`. Then
`(x - t)ᵀ G (x - t) ≤ R` exactly when every tail remainder `R - ∑_{j ≥ k} pⱼ wⱼ²`, for `k ≤ n`,
is nonnegative. The remainder for `k = n` is `R` itself. -/
theorem mem_ellipsoidPoints_iff_forall_sub_sum_nonneg {n : ℕ} {G : Matrix (Fin n) (Fin n) K}
    (hG : G.IsSymm) (hU : (gaussReduced G n).IsUpperTriangular) (hp : ∀ j, 0 ≤ gaussPivot G j)
    (t : Fin n → K) (R : K) (x : Fin n → ℤ) :
    x ∈ G.ellipsoidPoints t R ↔ ∀ k ≤ n, 0 ≤ R - ∑ j : Fin n with k ≤ j.val,
      gaussPivot G j * ((x j - t j) + ∑ i ∈ Finset.Ioi j, gaussLower G i j * (x i - t i)) ^ 2 := by
  rw [mem_ellipsoidPoints, dotProduct_mulVec_eq_sum_gaussPivot_mul_sq G hG hU]
  simp only [Pi.sub_apply, Function.comp_apply]
  refine ⟨fun hx k _ ↦ sub_nonneg.2 (le_trans ?_ hx), fun h ↦ ?_⟩
  · exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (hp j) (sq_nonneg _)
  · simpa only [zero_le, Finset.filter_true, sub_nonneg] using h 0 n.zero_le

end Field

section Lattice

/-! ### Lattice vectors close to a target -/

variable {m : Type*} [Fintype m]

section CommRing

variable [CommRing K] {B : Matrix m ι K} {t : ι → K} {y : m → K}

/-- **Lattice vectors close to a target.** Let `B` be a matrix, rectangular or square, whose
columns span the lattice of the vectors `B x` with `x` an integer vector, and let `B t = y`. An
integer vector `x` is an integer point of the ellipsoid of `Bᵀ B` with centre `t` and bound `R`
exactly when the squared Euclidean distance `(B x - y) ⬝ᵥ (B x - y)` from the lattice vector `B x`
to the target `y` is at most `R`. -/
theorem mem_ellipsoidPoints_transpose_mul_self [LE K] (h : B *ᵥ t = y) {R : K} {x : ι → ℤ} :
    x ∈ (Bᵀ * B).ellipsoidPoints t R ↔
      (B *ᵥ (Int.cast ∘ x) - y) ⬝ᵥ (B *ᵥ (Int.cast ∘ x) - y) ≤ R := by
  rw [mem_ellipsoidPoints, ← mulVec_mulVec, dotProduct_transpose_mulVec, mulVec_sub, h]

/-- **The lattice vectors close to a target.** If `B t = y`, the vectors of the lattice spanned by
the columns of `B` at squared Euclidean distance at most `R` from `y` are the images `B x` of the
integer points `x` of the ellipsoid of `Bᵀ B` with centre `t` and bound `R`. -/
theorem image_mulVec_ellipsoidPoints_transpose_mul_self [LE K] (h : B *ᵥ t = y) (R : K) :
    (fun x ↦ B *ᵥ (Int.cast ∘ x)) '' (Bᵀ * B).ellipsoidPoints t R =
      {v | v ∈ Set.range (fun x : ι → ℤ ↦ B *ᵥ (Int.cast ∘ x)) ∧ (v - y) ⬝ᵥ (v - y) ≤ R} := by
  ext v
  simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq,
    mem_ellipsoidPoints_transpose_mul_self h]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, hx, rfl⟩

/-- **Distance from a lattice to a target.** Let `B t = y` and `L ≤ R`. If every lattice vector
`B x` with `x` an integer point of the ellipsoid of `Bᵀ B` with centre `t` and bound `R` has
squared distance at least `L` from `y`, then every vector of the lattice spanned by the columns of
`B` does. Taking for `L` the least of `R` and of the values at the integer points of the
ellipsoid, this bounds the squared distance from the lattice to `y` by a finite computation. -/
theorem le_dotProduct_of_forall_mem_ellipsoidPoints_transpose_mul_self [LinearOrder K]
    (h : B *ᵥ t = y) {L R : K} (hLR : L ≤ R)
    (hE : ∀ x ∈ (Bᵀ * B).ellipsoidPoints t R,
      L ≤ (B *ᵥ (Int.cast ∘ x) - y) ⬝ᵥ (B *ᵥ (Int.cast ∘ x) - y))
    (x : ι → ℤ) : L ≤ (B *ᵥ (Int.cast ∘ x) - y) ⬝ᵥ (B *ᵥ (Int.cast ∘ x) - y) := by
  by_cases hx : x ∈ (Bᵀ * B).ellipsoidPoints t R
  · exact hE x hx
  · exact hLR.trans (not_le.mp ((mem_ellipsoidPoints_transpose_mul_self h).not.mp hx)).le

end CommRing

/-- **Finitely many lattice vectors lie close to a target.** If `x ↦ B x` is injective, as for a
nonsingular square matrix `B`, over an Archimedean linearly ordered field, then the ellipsoid of
`Bᵀ B` has finitely many integer points, whatever the centre `t` and the bound `R`. -/
theorem finite_ellipsoidPoints_transpose_mul_self [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {B : Matrix m ι K} (hB : Function.Injective B.mulVec)
    (t : ι → K) (R : K) : ((Bᵀ * B).ellipsoidPoints t R).Finite := by
  refine finite_ellipsoidPoints (fun v hv ↦ ?_) t R
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_self_pos_iff]
  exact fun h ↦ hv (hB (h.trans (mulVec_zero B).symm))

end Lattice

end Matrix
