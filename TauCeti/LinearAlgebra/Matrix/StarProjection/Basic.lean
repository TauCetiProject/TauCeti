/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Data.Matrix.Composition
import TauCeti.LinearAlgebra.Matrix.Rank.Idempotent

/-!
# Matrix star projections

A matrix projection is a square matrix `p` over a star ring with `p * p = p` and `pᴴ = p`. This
file records facts about matrix projections that do not depend on comparing projections.
Applying a star ring homomorphism to the entries of a matrix projection gives a matrix projection;
conversely, along an injective star ring homomorphism, a matrix projection whose entries lie in
its range is the image of a matrix projection. The flattening `M_k(M_n(R)) ≅ M_{k × n}(R)` of
Mathlib's `Matrix.comp` preserves and reflects matrix projections.
If `a` is self-adjoint and `a * b = 0`, then rectangular matrices whose columns lie in the ranges
of `a` and `b` are orthogonal: `vᴴ * w = 0`, and likewise for rows.
Over a star-ordered proper star ring, such as `ℂ` or a C⋆-algebra with its spectral order,
`vᴴ * v = 0` forces `v = 0` for rectangular matrices (`Matrix.conjTranspose_mul_self_eq_zero`).
Hence a rectangular matrix `v` whose initial element `vᴴ * v` is a projection is a partial
isometry, `v * vᴴ * v = v`. When `vᴴ * v = 1`, the range projection `v * vᴴ` is a star
projection and the reflection `2 • (v * vᴴ) - 1` fixes `v` by left multiplication.

## Main statements

* `IsStarProjection.matrix_map`: the entrywise image of a matrix projection under a star ring
  homomorphism is a matrix projection.
* `IsStarProjection.exists_isStarProjection_matrix_map_eq`: along an injective star ring
  homomorphism, a matrix projection with entries in its range is the image of a matrix projection.
* `IsStarProjection.kroneckerTMul`: the Kronecker product of matrix projections over star algebras
  `A` and `B` is a matrix projection over `A ⊗[R] B`.
* `Matrix.isStarProjection_comp_iff`: flattening preserves and reflects matrix projections.
* `Matrix.conjTranspose_mul_eq_zero_of_mul_eq_zero` and
  `Matrix.mul_conjTranspose_eq_zero_of_mul_eq_zero`: if `a * b = 0` and `a` (respectively `b`)
  is self-adjoint, then rectangular matrices with columns (respectively rows) in the ranges of
  `a` and `b` are orthogonal.
* `Matrix.isStarProjection_diagonal_iff` and `Matrix.isStarProjection_diagonal_indicator_one`: a
  diagonal matrix is a star projection iff every diagonal entry is a star projection, and the
  coordinate projector `diagonal (s.indicator 1)` is a star projection. (The coordinate-projection
  statement is adapted from `isStarProjection_coordProj` in
  `src/Lib/General/LinearAlgebra/MatricesNearIdentity.lean` of `lsernau/grh-lean`, commit `72fead1`,
  Apache 2.0, Copyright 2026 Anthropic, PBC.)
* `Matrix.isStarProjection_fin_two_of_one_zero_zero_zero`: the matrix `diag(1, 0)` is a star
  projection.
* `Matrix.exists_isStarProjection_rank_eq`: over a field, `Matrix m m K` has a star projection of
  every rank `r ≤ card m`.
* `IsStarProjection.diag_nonneg`: over a star-ordered ring, the diagonal entries of a matrix
  projection are nonnegative.
* `Matrix.mul_conjTranspose_mul_self_eq_of_isStarProjection`: over a star-ordered proper star
  ring, a matrix `v` with `vᴴ * v` a projection is a partial isometry.
-/

public section

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- The range projection of a rectangular matrix `v` with `vᴴ * v = 1` is a star projection. -/
theorem isStarProjection_mul_conjTranspose_of_conjTranspose_mul_self_eq_one
    [Semiring R] [StarRing R] [DecidableEq n] (v : Matrix m n R) (hv : vᴴ * v = 1) :
    IsStarProjection (v * vᴴ) := by
  refine ⟨?_, (isHermitian_mul_conjTranspose_self v).isSelfAdjoint⟩
  rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, hv, Matrix.one_mul]

/-- The reflection across the range of `v` fixes `v` when `vᴴ * v = 1`. -/
theorem two_nsmul_mul_conjTranspose_sub_one_mul_eq_self
    [Ring R] [Star R] [DecidableEq m] [DecidableEq n] (v : Matrix m n R) (hv : vᴴ * v = 1) :
    (2 • (v * vᴴ) - 1) * v = v := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hv, Matrix.mul_one, Matrix.one_mul,
    two_nsmul, add_sub_cancel_right]

/-- The entrywise image of a matrix projection under a star ring homomorphism is a matrix
projection. -/
theorem _root_.IsStarProjection.matrix_map {S F : Type*} [NonUnitalNonAssocSemiring R] [Star R]
    [NonUnitalNonAssocSemiring S] [Star S] [FunLike F R S] [NonUnitalRingHomClass F R S]
    [StarHomClass F R S] {p : Matrix m m R} (hp : IsStarProjection p) (f : F) :
    IsStarProjection (p.map f) :=
  ⟨by rw [IsIdempotentElem, ← Matrix.map_mul, hp.isIdempotentElem.eq],
    (IsHermitian.map hp.isSelfAdjoint f fun _ ↦ map_star f _).isSelfAdjoint⟩

/-- Along an injective star ring homomorphism `f`, a matrix projection whose entries lie in the
range of `f` is the entrywise image of a matrix projection. -/
theorem _root_.IsStarProjection.exists_isStarProjection_matrix_map_eq {S F : Type*}
    [NonUnitalNonAssocSemiring R] [Star R] [NonUnitalNonAssocSemiring S] [Star S] [FunLike F R S]
    [NonUnitalRingHomClass F R S] [StarHomClass F R S] {p : Matrix m m S}
    (hp : IsStarProjection p) {f : F} (hf : Function.Injective f)
    (hpf : ∀ i j, p i j ∈ Set.range f) : ∃ q : Matrix m m R, IsStarProjection q ∧ q.map f = p := by
  choose q hq using hpf
  have hqp : (Matrix.of q).map f = p := Matrix.ext hq
  -- `f` is injective on matrices, so `q` inherits the projection identities of `p`.
  have hinj := Matrix.map_injective (m := m) (n := m) hf
  refine ⟨Matrix.of q, ⟨hinj ?_, hinj ?_⟩, hqp⟩
  · dsimp only
    rw [Matrix.map_mul, hqp, hp.isIdempotentElem.eq]
  · dsimp only
    rw [star_eq_conjTranspose, conjTranspose_map _ (map_star f), hqp, ← star_eq_conjTranspose,
      hp.isSelfAdjoint.star_eq]

open scoped Kronecker in
/-- The Kronecker product `p ⊗ q` of matrix projections over star algebras `A` and `B` is a matrix
projection over `A ⊗[R] B`. -/
theorem _root_.IsStarProjection.kroneckerTMul (R : Type*) {A B : Type*} [CommSemiring R]
    [StarRing R] [NonUnitalSemiring A] [StarRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] [StarModule R A] [NonUnitalSemiring B] [StarRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] [StarModule R B] {p : Matrix m m A}
    {q : Matrix n n B} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    IsStarProjection (p ⊗ₖₜ[R] q) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← mul_kroneckerTMul_mul, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_kroneckerTMul,
      ← star_eq_conjTranspose, ← star_eq_conjTranspose, hp.isSelfAdjoint.star_eq,
      hq.isSelfAdjoint.star_eq]

/-- A diagonal matrix is a star projection if and only if every diagonal entry is a star
projection. -/
@[simp]
theorem isStarProjection_diagonal_iff [NonUnitalNonAssocSemiring R] [StarRing R] [DecidableEq m]
    {d : m → R} : IsStarProjection (diagonal d) ↔ ∀ i, IsStarProjection (d i) := by
  simp [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint, star_eq_conjTranspose,
    diagonal_conjTranspose, Pi.star_def, diagonal_mul_diagonal, diagonal_eq_diagonal_iff,
    forall_and]

/-- The coordinate projector onto the coordinates in a set of indices is a star projection. -/
theorem isStarProjection_diagonal_indicator_one [NonAssocSemiring R] [StarRing R] [DecidableEq m]
    (s : Set m) : IsStarProjection (diagonal (s.indicator 1) : Matrix m m R) :=
  isStarProjection_diagonal_iff.2 fun i ↦ by
    by_cases hi : i ∈ s <;> simp [hi, IsStarProjection.one, IsStarProjection.zero]

/-- Coordinate projectors onto disjoint sets of indices have zero product. -/
theorem diagonal_indicator_one_mul_eq_zero_of_disjoint [NonAssocSemiring R] [DecidableEq m]
    {s t : Set m} (hst : Disjoint s t) :
    (diagonal (s.indicator 1) : Matrix m m R) * diagonal (t.indicator 1) = 0 := by
  ext r c
  simp only [diagonal_mul_diagonal, diagonal_apply, Matrix.zero_apply]
  by_cases hrc : r = c
  · subst hrc
    by_cases hr : r ∈ s
    · simp [hr, Set.disjoint_left.mp hst hr]
    · simp [hr]
  · simp [hrc]

omit [Fintype m] in
/-- The coordinate projectors onto the fibres of a finite-valued map `tag : m → Ω` sum to the
identity matrix. -/
theorem sum_diagonal_indicator_one_preimage_singleton [Semiring R] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (tag : m → Ω) :
    ∑ i : Ω, (diagonal ((tag ⁻¹' {i}).indicator 1) : Matrix m m R) = 1 := by
  classical
  ext r c
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp [Set.indicator_apply]
  · simp [hrc]

/-- Stacking matrices `B i : Matrix (S i) ι R` along an equivalence `e : (Σ i, S i) ≃ κ` and
compressing the coordinate projector onto the `i`-th block recovers `(B i)ᴴ * B i`. -/
theorem conjTranspose_mul_diagonal_indicator_one_mul_of_equiv
    [Semiring R] [StarRing R] {Ω κ ι : Type*} [Fintype κ] [DecidableEq κ]
    {S : Ω → Type*} [∀ i, Fintype (S i)]
    (B : ∀ i : Ω, Matrix (S i) ι R) (e : (Σ i, S i) ≃ κ) (i : Ω) :
    let V : Matrix κ ι R := of fun r k => B (e.symm r).fst (e.symm r).snd k
    Vᴴ * (diagonal (((fun r => (e.symm r).fst) ⁻¹' {i}).indicator 1) : Matrix κ κ R) * V =
      (B i)ᴴ * B i := by
  classical
  intro V
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hVQ (r : κ) :
      (Vᴴ * (diagonal (((fun r => (e.symm r).fst) ⁻¹' {i}).indicator 1) : Matrix κ κ R)) a r =
        if (e.symm r).fst = i then star (V r a) else 0 := by
    simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Set.indicator_apply]
  simp_rw [hVQ, ite_mul, zero_mul, ← Finset.sum_filter]
  refine (Finset.sum_nbij (fun j : S i => e ⟨i, j⟩) ?_ ?_ ?_ ?_).symm
  · intro j _
    simp
  · intro j₁ _ j₂ _ h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2
  · intro r hr
    have hri : (e.symm r).fst = i := (Finset.mem_filter.mp hr).2
    rcases hsym : e.symm r with ⟨i', j'⟩
    simp only [hsym] at hri
    subst hri
    exact ⟨j', Finset.mem_coe.mpr (Finset.mem_univ j'), by simpa [hsym] using e.apply_symm_apply r⟩
  · intro j _
    change star (B i j a) * B i j b =
      star (B (e.symm (e ⟨i, j⟩)).fst (e.symm (e ⟨i, j⟩)).snd a) *
        B (e.symm (e ⟨i, j⟩)).fst (e.symm (e ⟨i, j⟩)).snd b
    rw [e.symm_apply_apply ⟨i, j⟩]

/-- If each block `B i : Matrix (S i) ι R` in a stacked matrix `V` along `e : (Σ i, S i) ≃ κ`
has surjective `mulVec`, then the images of the coordinate-projected blocks hit every standard
basis vector `Pi.single r 1`. -/
theorem exists_diagonal_indicator_one_mul_mulVec_eq_single_of_surjective
    [Semiring R] {Ω κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {S : Ω → Type*} (B : ∀ i : Ω, Matrix (S i) ι R)
    (hsurj : ∀ i, Function.Surjective (B i).mulVec) (e : (Σ i, S i) ≃ κ) (r : κ) :
    let V : Matrix κ ι R := of fun t k => B (e.symm t).fst (e.symm t).snd k
    ∃ (i : Ω) (ξ : ι → R),
      (diagonal (((fun t => (e.symm t).fst) ⁻¹' {i}).indicator 1) * V).mulVec ξ =
        Pi.single r 1 := by
  classical
  intro V
  rcases hsym : e.symm r with ⟨i, j⟩
  obtain ⟨ξ, hξ⟩ := hsurj i (Pi.single j 1)
  refine ⟨i, ξ, ?_⟩
  ext s
  have hQV :
      ((diagonal (((fun t => (e.symm t).fst) ⁻¹' {i}).indicator 1) * V).mulVec ξ) s =
        if (e.symm s).fst = i then (V.mulVec ξ) s else 0 := by
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Set.indicator_apply]
  rw [hQV, Pi.single_apply]
  rcases hsyms : e.symm s with ⟨i', j'⟩
  by_cases hi : i' = i
  · subst hi
    simp only [↓reduceIte]
    have hVξ : (V.mulVec ξ) s = (B i').mulVec ξ j' := by
      simp only [Matrix.mulVec, dotProduct, V, of_apply]
      generalize e.symm s = p at hsyms ⊢
      subst hsyms; rfl
    rw [hVξ, congrFun hξ j', Pi.single_apply]
    have hs_iff : s = r ↔ j' = j :=
      ⟨fun h => by
          subst h; rw [hsym] at hsyms; exact (eq_of_heq (Sigma.mk.inj_iff.mp hsyms).2).symm,
       fun h => by subst h; exact e.symm.injective (hsyms.trans hsym.symm)⟩
    simp [hs_iff]
  · have hsr : s ≠ r := fun h =>
      hi (by subst h; rw [hsym] at hsyms; exact (Sigma.mk.inj_iff.mp hsyms).1.symm)
    simp [hi, hsr]

/-- The matrix `diag(1, 0)` is a star projection. -/
theorem isStarProjection_fin_two_of_one_zero_zero_zero [NonAssocSemiring R] [StarRing R] :
    IsStarProjection (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) := by
  rw [← diagonal_vec2, isStarProjection_diagonal_iff, Fin.forall_fin_two]
  exact ⟨.one R, .zero R⟩

/-- Over a field, a square matrix algebra has a star projection of every rank `r ≤ card m`: a
coordinate projector onto `r` of the coordinates. -/
theorem exists_isStarProjection_rank_eq {K : Type*} [Field K] [StarRing K] {r : ℕ}
    (hr : r ≤ Fintype.card m) : ∃ p : Matrix m m K, IsStarProjection p ∧ p.rank = r := by
  classical
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := Finset.univ) (by simpa using hr)
  refine ⟨diagonal ((s : Set m).indicator 1), isStarProjection_diagonal_indicator_one _, ?_⟩
  rw [rank_diagonal_indicator_one, ← hs]
  exact Fintype.card_coe s

section NonUnitalSemiring

variable [NonUnitalSemiring R] [StarRing R]

/-- Flattening preserves and reflects star projections. -/
@[simp]
theorem isStarProjection_comp_iff {L : Type*} [Fintype L] {p : Matrix m m (Matrix L L R)} :
    IsStarProjection (comp m m L L R p) ↔ IsStarProjection p := by
  simp only [isStarProjection_iff, IsIdempotentElem, ← isHermitian_iff_isSelfAdjoint,
    isHermitian_comp_iff, ← comp_mul, (comp m m L L R).injective.eq_iff]

/-- If `a` is self-adjoint and `a * b = 0`, then matrices `v` and `w` with `a * v = v` and
`b * w = w` (columns in the ranges of `a` and `b`) satisfy `vᴴ * w = 0`. -/
theorem conjTranspose_mul_eq_zero_of_mul_eq_zero {k l : Type*} {a b : Matrix n n R}
    (ha : IsSelfAdjoint a) {v : Matrix n k R} {w : Matrix n l R} (hv : a * v = v)
    (hw : b * w = w) (hab : a * b = 0) : vᴴ * w = 0 := by
  rw [← hv, ← hw, conjTranspose_mul, ← star_eq_conjTranspose a, ha.star_eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc a, hab, Matrix.zero_mul, Matrix.mul_zero]

/-- If `b` is self-adjoint and `a * b = 0`, then matrices `v` and `w` with `v * a = v` and
`w * b = w` (rows in the ranges of `a` and `b`) satisfy `v * wᴴ = 0`. -/
theorem mul_conjTranspose_eq_zero_of_mul_eq_zero {k l : Type*} {a b : Matrix m m R}
    (hb : IsSelfAdjoint b) {v : Matrix k m R} {w : Matrix l m R} (hv : v * a = v)
    (hw : w * b = w) (hab : a * b = 0) : v * wᴴ = 0 := by
  rw [← hv, ← hw, conjTranspose_mul, ← star_eq_conjTranspose b, hb.star_eq, ← Matrix.mul_assoc,
    Matrix.mul_assoc v, hab, Matrix.mul_zero, Matrix.zero_mul]

end NonUnitalSemiring

/-- Over a star-ordered ring, the diagonal entries of a matrix projection are nonnegative. -/
theorem _root_.IsStarProjection.diag_nonneg [NonUnitalSemiring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] {p : Matrix m m R} (hp : IsStarProjection p) (i : m) : 0 ≤ p i i := by
  have h : pᴴ * p = p := by
    rw [← star_eq_conjTranspose, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  rw [← h, Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ by simp

section StarOrderedRing

variable [NonUnitalRing R] [StarRing R] [PartialOrder R] [StarOrderedRing R] [IsProperStar R]

/-- Over a star-ordered proper star ring, a rectangular matrix `v` whose initial element `vᴴ * v` is
a projection is a partial isometry. -/
theorem mul_conjTranspose_mul_self_eq_of_isStarProjection {v : Matrix n m R}
    (h : IsStarProjection (vᴴ * v)) : v * vᴴ * v = v := by
  have hp : vᴴ * (v * (vᴴ * v)) = vᴴ * v := by
    rw [← Matrix.mul_assoc, h.isIdempotentElem.eq]
  have hx : (v * (vᴴ * v) - v)ᴴ * (v * (vᴴ * v) - v) = 0 := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc, hp, sub_self]
  rw [conjTranspose_mul_self_eq_zero, sub_eq_zero] at hx
  rwa [Matrix.mul_assoc]

end StarOrderedRing

end Matrix
