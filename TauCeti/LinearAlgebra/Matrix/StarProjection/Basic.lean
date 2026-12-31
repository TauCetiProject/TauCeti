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
import TauCeti.LinearAlgebra.Matrix.DotProduct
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
* `Matrix.diagonal_ite_one_zero_apply`, `Matrix.diagonal_ite_one_zero_mulVec_single`,
  `Matrix.star_diagonal_ite_one_zero`, `Matrix.diagonal_ite_one_zero_eq_indicator`,
  `Matrix.diagonal_ite_eq_mul_diagonal_ite_eq`, and `Matrix.sum_diagonal_ite_eq`: basic entry,
  action, star, indicator conversion, orthogonality, and resolution-of-identity lemmas for `0`/`1`
  diagonal predicate and level-set projectors.
* `IsStarProjection.mul_mulVec_eq_self_iff` and `Matrix.sum_one_sub_mulVec_eq_zero_iff`:
  over a star-ordered proper star ring, fixed-point characterization of a product of two matrix
  star projections (without commutation) and null-vector characterization of a finite sum of
  complements `1 - P i`.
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

omit [Fintype m] [Fintype n] in
/-- Entry formula for the diagonal `0`/`1` projector defined by a decidable predicate `p`. -/
theorem diagonal_ite_one_zero_apply [Zero R] [One R] [DecidableEq m]
    (p : m → Prop) [DecidablePred p] (x y : m) :
    (diagonal fun z => if p z then (1 : R) else 0) x y = if x = y ∧ p x then 1 else 0 := by
  by_cases hxy : x = y <;> simp [hxy]

omit [Fintype n] in
/-- Action of a diagonal `0`/`1` projector on a standard basis vector `Pi.single z 1`. -/
theorem diagonal_ite_one_zero_mulVec_single [NonAssocSemiring R] [DecidableEq m]
    (p : m → Prop) [DecidablePred p] (z : m) :
    (diagonal fun x => if p x then (1 : R) else 0) *ᵥ Pi.single z 1 =
      if p z then Pi.single z 1 else 0 := by
  ext x
  by_cases hz : p z <;> by_cases hx : x = z <;> simp [hz, hx]

omit [Fintype m] [Fintype n] in
/-- Every diagonal `0`/`1` projector is self-adjoint. -/
theorem star_diagonal_ite_one_zero [NonAssocSemiring R] [StarRing R] [DecidableEq m]
    (p : m → Prop) [DecidablePred p] :
    star (diagonal fun z => if p z then (1 : R) else 0) =
      diagonal fun z => if p z then 1 else 0 := by
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1; ext z
  by_cases hz : p z <;> simp [hz]

omit [Fintype n] in
/-- Orthogonality and idempotence of diagonal level-set projectors of a function `f : m → α`. -/
theorem diagonal_ite_eq_mul_diagonal_ite_eq {α : Type*} [NonAssocSemiring R] [DecidableEq m]
    [DecidableEq α] (f : m → α) (h k : α) :
    (diagonal fun z => if f z = h then (1 : R) else 0) *
      (diagonal fun z => if f z = k then (1 : R) else 0) =
      if h = k then diagonal fun z => if f z = h then 1 else 0 else 0 := by
  split_ifs with hk
  · subst hk
    rw [diagonal_mul_diagonal]
    congr 1; ext x
    by_cases h1 : f x = h <;> simp [h1]
  · ext x y
    simp only [diagonal_mul_diagonal, diagonal_apply]
    split_ifs <;> simp_all

omit [Fintype m] [Fintype n] in
/-- A diagonal `0`/`1` projector defined by a decidable predicate `p` equals the indicator
diagonal of `{z | p z}`. -/
theorem diagonal_ite_one_zero_eq_indicator [Zero R] [One R] [DecidableEq m]
    (p : m → Prop) [DecidablePred p] :
    (diagonal fun z => if p z then (1 : R) else 0) =
      diagonal ({z | p z}.indicator (1 : m → R)) := by
  congr 1; ext z
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

omit [Fintype m] [Fintype n] in
/-- The diagonal level-set projectors of a function `f : m → α` into a finite type resolve the
identity. -/
@[simp]
theorem sum_diagonal_ite_eq {α : Type*} [AddCommMonoid R] [One R] [DecidableEq m] [Fintype α]
    [DecidableEq α] (f : m → α) :
    ∑ h : α, (diagonal fun z => if f z = h then (1 : R) else 0) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, one_apply_ne hxy, hxy]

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

omit [Fintype m] in
/-- Over a star-ordered proper star ring, a vector is fixed by the product `P * Q` of two matrix
star projections if and only if it is fixed by both `P` and `Q`, with no commutation hypothesis. -/
theorem _root_.IsStarProjection.mul_mulVec_eq_self_iff {P Q : Matrix n n R}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (ψ : n → R) :
    (P * Q) *ᵥ ψ = ψ ↔ P *ᵥ ψ = ψ ∧ Q *ᵥ ψ = ψ := by
  refine ⟨fun h => ?_, fun ⟨hPψ, hQψ⟩ => by rw [← mulVec_mulVec, hQψ, hPψ]⟩
  have hPψ : P *ᵥ ψ = ψ := by
    calc P *ᵥ ψ = P *ᵥ ((P * Q) *ᵥ ψ) := by rw [h]
      _ = (P * P * Q) *ᵥ ψ := by rw [mulVec_mulVec, Matrix.mul_assoc]
      _ = ψ := by rw [hP.isIdempotentElem.eq, h]
  refine ⟨hPψ, ?_⟩
  have hPφ : P *ᵥ (ψ - Q *ᵥ ψ) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, hPψ, h, sub_self]
  have hQφ : Q *ᵥ (ψ - Q *ᵥ ψ) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, hQ.isIdempotentElem.eq, sub_self]
  have hQdot : star (Q *ᵥ ψ) ⬝ᵥ (ψ - Q *ᵥ ψ) = 0 := by
    rw [hQ.isSelfAdjoint.isHermitian.star_mulVec_dotProduct_eq, hQφ, dotProduct_zero]
  have hPdot : star ψ ⬝ᵥ (ψ - Q *ᵥ ψ) = 0 :=
    calc star ψ ⬝ᵥ (ψ - Q *ᵥ ψ)
        = star (P *ᵥ ψ) ⬝ᵥ (ψ - Q *ᵥ ψ) := by rw [hPψ]
      _ = star ψ ⬝ᵥ (P *ᵥ (ψ - Q *ᵥ ψ)) :=
          hP.isSelfAdjoint.isHermitian.star_mulVec_dotProduct_eq _ _
      _ = 0 := by rw [hPφ, dotProduct_zero]
  have hdot : star (ψ - Q *ᵥ ψ) ⬝ᵥ (ψ - Q *ᵥ ψ) = 0 := by
    rw [star_sub, sub_dotProduct, hPdot, hQdot, sub_zero]
  exact (sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hdot)).symm

end StarOrderedRing

omit [Fintype m] in
/-- Over a star-ordered proper star ring, a finite sum of complements `1 - P i` of matrix star
projections annihilates `ψ` if and only if every `P i` for `i ∈ s` fixes `ψ`. -/
theorem sum_one_sub_mulVec_eq_zero_iff {ι : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] [IsProperStar R] [DecidableEq n] (s : Finset ι)
    {P : ι → Matrix n n R} (hP : ∀ i ∈ s, IsStarProjection (P i)) (ψ : n → R) :
    (∑ i ∈ s, (1 - P i)) *ᵥ ψ = 0 ↔ ∀ i ∈ s, P i *ᵥ ψ = ψ := by
  refine ⟨fun h => ?_, fun h => by
    rw [sum_mulVec]
    exact Finset.sum_eq_zero fun i hi => by rw [sub_mulVec, one_mulVec, h i hi, sub_self]⟩
  have hterm (i : ι) (hi : i ∈ s) :
      star ψ ⬝ᵥ ((1 - P i) *ᵥ ψ) = star ((1 - P i) *ᵥ ψ) ⬝ᵥ ((1 - P i) *ᵥ ψ) := by
    rw [(hP i hi).one_sub.isSelfAdjoint.isHermitian.star_mulVec_dotProduct_eq, mulVec_mulVec,
      (hP i hi).one_sub.isIdempotentElem.eq]
  have hsum : ∑ i ∈ s, star ((1 - P i) *ᵥ ψ) ⬝ᵥ ((1 - P i) *ᵥ ψ) = 0 := by
    rw [← Finset.sum_congr rfl hterm, ← dotProduct_sum, ← sum_mulVec, h, dotProduct_zero]
  intro i hi
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    dotProduct_star_self_nonneg ((1 - P j) *ᵥ ψ)).mp hsum i hi
  have hsub : (1 - P i) *ᵥ ψ = 0 := dotProduct_star_self_eq_zero.mp h0
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hsub
  exact hsub.symm

end Matrix
