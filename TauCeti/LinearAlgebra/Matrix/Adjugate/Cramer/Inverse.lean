/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Data.Matrix.ExtendByZero
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Cramer.Kernel
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.InnerInverse
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Logic.Function.Extend

/-!
# Generalized inverses from a maximal minor

Let `A` be a matrix with rows indexed by `m` and columns by `n`, and let `B = A_{P,Q}` be a square
submatrix of `A`, on the rows `P` and the columns `Q`, with determinant `δ`. The *minor adjugate*
`Matrix.minorAdjugate A P Q` is the `n × m` matrix that is `adjugate B` on the rows `Q` and the
columns `P`, and zero elsewhere; the *minor inverse* `Matrix.minorInv A P Q` is `δ⁻¹` times it, so
that it is `B⁻¹` on the rows `Q` and the columns `P`. Over every commutative ring,
`S = minorAdjugate A P Q` satisfies `S * A * S = δ • S`, and the columns of `δ • 1 - S * A` are
the Cramer kernel vectors `Matrix.cramerKerVec A P Q`.

When `B` is invertible over a field and has size the rank of `A`, the minor inverse `G` is an inner
inverse of `A`: `A * G * A = A` (`Matrix.mul_minorInv_mul_eq_self`). Over every commutative ring,
whenever `δ` is a unit and `G` is an inner inverse of `A`, `1 - G * A` is the projection onto
`ker A` along the subspace of vectors vanishing off the columns `Q`, which is a complement of
`ker A` (`Matrix.isCompl_ker_mulVecLin_ker_funLeft_of_mul_minorInv_mul_eq_self`,
`Matrix.mulVecLin_one_sub_minorInv_mul_eq_projection`). The results on inner inverses in
`TauCeti.LinearAlgebra.Matrix.InnerInverse` then apply to `G`: `1 - A * G` is an idempotent with
kernel `range A`, and `G` is a right inverse of `A` when `A` is surjective and a left inverse
when `A` is injective.

Over `ℚ`, for an integer matrix `A` of rank `r` with entries of absolute value at most `M`, this
gives a generalized inverse `δ⁻¹ S` and the projection `δ⁻¹ T = 1 - δ⁻¹ S A` onto `ker A`, with
`δ ≠ 0` and `S`, `T` integer matrices, all with entries at most `r! Mʳ`
(`Matrix.exists_int_generalizedInverse`). These are the projections and sections with explicit
heights that effective linear algebra over `ℚ` builds on.

## Main definitions

* `Matrix.minorAdjugate`: the adjugate of a square submatrix, placed on the transposed position.
* `Matrix.minorInv`: the inverse of a square submatrix, placed on the transposed position.

## Main results

* `Matrix.minorAdjugate_mul_mul_minorAdjugate`: `S * A * S = δ • S`.
* `Matrix.det_smul_one_sub_minorAdjugate_mul`: the columns of `δ • 1 - S * A` are the Cramer kernel
  vectors.
* `Matrix.det_smul_eq_smul_cramerKerVec`: `δ` times a vector killed by the rows `P` and supported on
  the columns `Q` and one more column `j` is a multiple of the Cramer kernel vector of `j`.
* `Matrix.apply_dvd_apply_of_det_dvd`: the entry at `j` of such a vector divides all its entries, if
  `δ` is not a zero divisor and divides the minors with one column replaced by `j`.
* `Matrix.mul_minorInv_mul_eq_self`: the minor inverse of a nonzero minor of maximal size is an
  inner inverse.
* `Matrix.ker_mulVecLin_one_sub_minorInv_mul`,
  `Matrix.isCompl_ker_mulVecLin_ker_funLeft_of_mul_minorInv_mul_eq_self` and
  `Matrix.mulVecLin_one_sub_minorInv_mul_eq_projection`: `1 - G * A` is the projection onto
  `ker A` along the coordinate subspace of the columns `Q`.
* `Matrix.abv_minorAdjugate_apply_le` and `Matrix.abs_minorAdjugate_apply_le_of_det_ne_zero`:
  entrywise bounds for the minor adjugate.
* `Matrix.exists_int_generalizedInverse`: generalized inverses and projections onto kernels of
  integer matrices, with entries bounded by `r! Mʳ`.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapter 3.
-/

public section

open Function

namespace Matrix

variable {R S m n κ : Type*} [Fintype κ] [DecidableEq κ]

section CommRing

variable [CommRing R] (A : Matrix m n R) (P : κ ↪ m) (Q : κ ↪ n)

/-- The *minor adjugate* of `A` with respect to the square submatrix `A_{P,Q}` on the rows `P`
and the columns `Q`: the matrix whose entry at `(Q a, P b)` is the entry `(a, b)` of
`adjugate A_{P,Q}`, and whose other entries vanish. -/
noncomputable def minorAdjugate : Matrix n m R :=
  (adjugate (A.submatrix P Q)).extendByZero Q P

/-- The minor adjugate is the adjugate of `A_{P,Q}` extended by zero along `Q` and `P`. -/
theorem minorAdjugate_def :
    A.minorAdjugate P Q = (adjugate (A.submatrix P Q)).extendByZero Q P := (rfl)

/-- The *minor inverse* of `A` with respect to the square submatrix `A_{P,Q}`: the matrix whose
entry at `(Q a, P b)` is the entry `(a, b)` of `A_{P,Q}⁻¹`, and whose other entries vanish. It is
`Ring.inverse (det A_{P,Q})` times the minor adjugate. -/
noncomputable def minorInv : Matrix n m R :=
  Ring.inverse (A.submatrix P Q).det • A.minorAdjugate P Q

/-- The minor inverse is `Ring.inverse (det A_{P,Q})` times the minor adjugate. -/
theorem minorInv_def :
    A.minorInv P Q = Ring.inverse (A.submatrix P Q).det • A.minorAdjugate P Q := (rfl)

/-- On the rows `Q` and the columns `P`, the minor adjugate is the adjugate of `A_{P,Q}`. -/
@[simp]
theorem minorAdjugate_apply_embedding (a b : κ) :
    A.minorAdjugate P Q (Q a) (P b) = adjugate (A.submatrix P Q) a b :=
  extendByZero_apply _ Q P a b

/-- The rows of the minor adjugate off `Q` vanish. -/
@[simp]
theorem minorAdjugate_apply_of_notMem_range_left {k : n} (hk : k ∉ Set.range Q) (i : m) :
    A.minorAdjugate P Q k i = 0 :=
  extendByZero_apply_of_notMem_range_left _ Q P hk i

/-- The columns of the minor adjugate off `P` vanish. -/
@[simp]
theorem minorAdjugate_apply_of_notMem_range_right (k : n) {i : m} (hi : i ∉ Set.range P) :
    A.minorAdjugate P Q k i = 0 :=
  extendByZero_apply_of_notMem_range_right _ Q P k hi

/-- On the rows `Q` and the columns `P`, the minor inverse is the inverse of `A_{P,Q}`. -/
@[simp]
theorem minorInv_apply_embedding (a b : κ) :
    A.minorInv P Q (Q a) (P b) = (A.submatrix P Q)⁻¹ a b := by
  simp [minorInv, inv_def]

/-- The rows of the minor inverse off `Q` vanish. -/
@[simp]
theorem minorInv_apply_of_notMem_range_left {k : n} (hk : k ∉ Set.range Q) (i : m) :
    A.minorInv P Q k i = 0 := by
  simp [minorInv, A.minorAdjugate_apply_of_notMem_range_left P Q hk]

/-- The columns of the minor inverse off `P` vanish. -/
@[simp]
theorem minorInv_apply_of_notMem_range_right (k : n) {i : m} (hi : i ∉ Set.range P) :
    A.minorInv P Q k i = 0 := by
  simp [minorInv, A.minorAdjugate_apply_of_notMem_range_right P Q k hi]

/-- The minor adjugate of the transpose is the transpose of the minor adjugate. -/
theorem transpose_minorAdjugate : (A.minorAdjugate P Q)ᵀ = Aᵀ.minorAdjugate Q P := by
  rw [minorAdjugate_def, minorAdjugate_def, transpose_extendByZero, adjugate_transpose,
    transpose_submatrix]

/-- The minor inverse of the transpose is the transpose of the minor inverse. -/
theorem transpose_minorInv : (A.minorInv P Q)ᵀ = Aᵀ.minorInv Q P := by
  rw [minorInv, minorInv, transpose_smul, transpose_minorAdjugate, ← transpose_submatrix,
    det_transpose]

/-- The entries of `S * A`, for the minor adjugate `S`: on the rows `Q`, the column `l` is the
Cramer solution `cramer A_{P,Q} A_{P,l}`, and the other rows vanish. -/
theorem minorAdjugate_mul_apply [Fintype m] (k l : n) :
    (A.minorAdjugate P Q * A) k l =
      extend Q (cramer (A.submatrix P Q) fun b ↦ A (P b) l) 0 k := by
  by_cases hk : k ∈ Set.range Q
  · obtain ⟨a, rfl⟩ := hk
    rw [Q.injective.extend_apply, cramer_eq_adjugate_mulVec, Matrix.mul_apply]
    simpa [minorAdjugate_def, extendByZero_apply_row, dotProduct, mulVec] using
      extend_zero_dotProduct P.injective (adjugate (A.submatrix P Q) a) fun i ↦ A i l
  · rw [extend_apply' _ _ _ hk, Matrix.mul_apply]
    simp [A.minorAdjugate_apply_of_notMem_range_left P Q hk]

/-- The columns of `δ • 1 - S * A`, for the minor adjugate `S` and `δ = det A_{P,Q}`, are the
Cramer kernel vectors of `A`. -/
theorem det_smul_one_sub_minorAdjugate_mul [Fintype m] [DecidableEq n] :
    (A.submatrix P Q).det • (1 : Matrix n n R) - A.minorAdjugate P Q * A =
      of fun k l ↦ A.cramerKerVec P Q l k := by
  ext k l
  rw [Matrix.sub_apply, Matrix.smul_apply, minorAdjugate_mul_apply, of_apply, smul_eq_mul]
  by_cases hl : l ∈ Set.range Q
  · obtain ⟨c, rfl⟩ := hl
    rw [cramerKerVec_embedding, Pi.zero_apply,
      cramer_row_self (A.submatrix P Q) (fun b ↦ A (P b) (Q c)) c fun _ ↦ rfl,
      Q.injective.extend_single]
    by_cases hk : k = Q c
    · subst hk
      simp
    · simp [hk, one_apply_ne hk]
  · by_cases hk : k ∈ Set.range Q
    · obtain ⟨a, rfl⟩ := hk
      have hal : Q a ≠ l := fun h ↦ hl ⟨a, h⟩
      simp [cramerKerVec_apply_embedding _ _ _ hl, Q.injective.extend_apply, one_apply_ne hal]
    · rw [extend_apply' _ _ _ hk, Pi.zero_apply, sub_zero]
      by_cases hkl : k = l
      · subst hkl
        simp [cramerKerVec_apply_self _ _ _ hl]
      · simp [cramerKerVec_apply_of_ne _ _ _ _ hk hkl, one_apply_ne hkl]

/-- **Kernel vectors supported on one more column.** If a vector `v` is killed by the rows `P` of
`A` and vanishes away from the columns `Q` and the column `j`, then `det A_{P,Q} • v` is `v j` times
the Cramer kernel vector of `j`. The column `j` may lie in `Q`, and then both sides are zero. -/
theorem det_smul_eq_smul_cramerKerVec [Fintype n] [DecidableEq n] {A : Matrix m n R} {P : κ → m}
    {Q : κ ↪ n} {j : n} {v : n → R} (hv : A.submatrix P id *ᵥ v = 0)
    (hsupp : ∀ k ∉ Set.range Q, k ≠ j → v k = 0) :
    (A.submatrix P Q).det • v = v j • A.cramerKerVec P Q j := by
  -- Apply `δ • 1 - S * B` to `v`, for the matrix `B` of the rows `P` and its minor adjugate `S`.
  have h := congrArg (· *ᵥ v)
    (det_smul_one_sub_minorAdjugate_mul (A.submatrix P id) (Embedding.refl κ) Q)
  simp only [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hv, mulVec_zero, sub_zero,
    submatrix_submatrix, Embedding.coe_refl, comp_id, id_comp, cramerKerVec_submatrix_id] at h
  refine h.trans (funext fun k ↦ ?_)
  simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun l _ hl ↦ ?_, mul_comm]
  obtain ⟨a, rfl⟩ | hlQ := em (l ∈ Set.range Q)
  · rw [cramerKerVec_embedding, Pi.zero_apply, zero_mul]
  · rw [hsupp l hlQ hl, mul_zero]

/-- Over a commutative ring, let `det A_{P,Q}` be a non-zero-divisor that divides the determinants
of `A_{P,Q}` with one column replaced by the column `j` of `A`. If the rows `P` of `A` kill `v`, and
`Q` contains the support of `v` except possibly `j`, then `v j` divides every entry of `v`. -/
theorem apply_dvd_apply_of_det_dvd [Fintype n] {A : Matrix m n R} {P : κ → m}
    {Q : κ ↪ n} {j : n} {v : n → R} (hdet : (A.submatrix P Q).det ∈ nonZeroDivisors R)
    (hdvd : ∀ a, (A.submatrix P Q).det ∣ (A.submatrix P (update Q a j)).det)
    (hv : A.submatrix P id *ᵥ v = 0) (hsupp : support v \ {j} ⊆ Set.range Q) (k : n) :
    v j ∣ v k := by
  classical
  obtain ⟨t, ht⟩ := det_dvd_cramerKerVec_apply hdvd k
  have h := congrFun (det_smul_eq_smul_cramerKerVec hv fun l hl hlj ↦
    notMem_support.1 fun hvl ↦ hl (hsupp ⟨hvl, hlj⟩)) k
  simp only [Pi.smul_apply, smul_eq_mul, ht] at h
  exact ⟨t, (isRegular_iff_mem_nonZeroDivisors.mpr hdet).left (h.trans (mul_left_comm _ _ _))⟩

/-- The minor adjugate `S` and `δ = det A_{P,Q}` satisfy `S * A * S = δ • S`, over every
commutative ring. -/
theorem minorAdjugate_mul_mul_minorAdjugate [Fintype m] [Fintype n] :
    A.minorAdjugate P Q * A * A.minorAdjugate P Q =
      (A.submatrix P Q).det • A.minorAdjugate P Q := by
  classical
  -- The columns `Q` of `δ • 1 - S * A` vanish, and only the rows `Q` of `S` are nonzero.
  have h : ((A.submatrix P Q).det • (1 : Matrix n n R) - A.minorAdjugate P Q * A) *
      A.minorAdjugate P Q = 0 := by
    ext k i
    rw [det_smul_one_sub_minorAdjugate_mul, Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l ∈ Set.range Q
    · obtain ⟨c, rfl⟩ := hl
      simp
    · simp [A.minorAdjugate_apply_of_notMem_range_left P Q hl]
  rwa [Matrix.sub_mul, smul_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at h

/-- The minor inverse `G` satisfies `G * A * G = G`, over every commutative ring. -/
theorem minorInv_mul_mul_minorInv_eq_self [Fintype m] [Fintype n] :
    A.minorInv P Q * A * A.minorInv P Q = A.minorInv P Q := by
  by_cases hδ : IsUnit (A.submatrix P Q).det
  · rw [minorInv, smul_mul, Matrix.mul_smul, smul_mul, minorAdjugate_mul_mul_minorAdjugate,
      smul_smul, smul_smul, mul_assoc, Ring.inverse_mul_cancel _ hδ, mul_one]
  · simp [minorInv, Ring.inverse_non_unit _ hδ]

/-- The minor adjugate commutes with ring homomorphisms applied to the entries. -/
theorem _root_.RingHom.map_minorAdjugate [CommRing S] (f : R →+* S) :
    (A.minorAdjugate P Q).map f = (A.map f).minorAdjugate P Q := by
  rw [minorAdjugate_def, minorAdjugate_def, extendByZero_map _ _ _ f.map_zero, ← f.mapMatrix_apply,
    f.map_adjugate, f.mapMatrix_apply, submatrix_map]

variable {A P Q} in
/-- If `δ = det A_{P,Q}` is a unit, the minor inverse `G` satisfies
`δ • (1 - G * A) = δ • 1 - S * A` for the minor adjugate `S`; its columns are the Cramer kernel
vectors. -/
theorem det_smul_one_sub_minorInv_mul [Fintype m] [DecidableEq n]
    (hdet : IsUnit (A.submatrix P Q).det) :
    (A.submatrix P Q).det • (1 - A.minorInv P Q * A) =
      of fun k l ↦ A.cramerKerVec P Q l k := by
  rw [← det_smul_one_sub_minorAdjugate_mul, minorInv, smul_sub, smul_mul, smul_smul,
    Ring.mul_inverse_cancel _ hdet, one_smul]

variable {A P Q} in
/-- If `det A_{P,Q}` is a unit, the kernel of `1 - G * A`, for the minor inverse `G`, is the
subspace of vectors vanishing at the columns outside `Q`. -/
theorem ker_mulVecLin_one_sub_minorInv_mul [Fintype m] [Fintype n] [DecidableEq n]
    (hdet : IsUnit (A.submatrix P Q).det) :
    LinearMap.ker (1 - A.minorInv P Q * A).mulVecLin =
      LinearMap.ker (LinearMap.funLeft R R (Subtype.val : ↥(Set.range Q)ᶜ → n)) := by
  ext x
  simp only [LinearMap.mem_ker, funext_iff, LinearMap.funLeft_apply, Pi.zero_apply,
    Subtype.forall, Set.mem_compl_iff, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
  constructor
  · -- `x = G *ᵥ (A *ᵥ x)` vanishes off the columns `Q`, since the rows of `G` off `Q` do.
    intro hx k hk
    rw [hx k, ← mulVec_mulVec]
    simp [mulVec, dotProduct, A.minorInv_apply_of_notMem_range_left P Q hk]
  · -- The columns `Q` of `δ • (1 - G * A)` are Cramer kernel vectors of columns in `Q`, which
    -- vanish, so `1 - G * A` kills every vector supported on `Q`.
    intro hx
    have hext : x = extend Q (x ∘ Q) 0 := (extend_comp_eq_of_forall_notMem_range hx).symm
    have h : ((A.submatrix P Q).det • (1 - A.minorInv P Q * A)) *ᵥ x = 0 := by
      rw [det_smul_one_sub_minorInv_mul hdet, hext, mulVec_extend_zero Q.injective]
      convert zero_mulVec (x ∘ Q)
      ext k a
      simp
    rw [smul_mulVec, hdet.smul_eq_zero, sub_mulVec, one_mulVec, sub_eq_zero] at h
    exact fun k ↦ congr_fun h k

variable {A P Q} in
/-- If `det A_{P,Q}` is a unit and the minor inverse `G` is an inner inverse of `A`
(`A * G * A = A`), then the kernel of `A` and the subspace of vectors vanishing at the columns
outside `Q` are complementary. -/
theorem isCompl_ker_mulVecLin_ker_funLeft_of_mul_minorInv_mul_eq_self [Fintype m] [Fintype n]
    (hdet : IsUnit (A.submatrix P Q).det) (h : A * A.minorInv P Q * A = A) :
    IsCompl (LinearMap.ker A.mulVecLin)
      (LinearMap.ker (LinearMap.funLeft R R (Subtype.val : ↥(Set.range Q)ᶜ → n))) := by
  classical
  have h' : IsIdempotentElem (1 - A.minorInv P Q * A).mulVecLin :=
    (isIdempotentElem_mul_of_mul_mul_eq_self h).one_sub.map mulVecModuleEnd
  rw [← range_mulVecLin_one_sub_mul_of_mul_mul_eq_self h,
    ← ker_mulVecLin_one_sub_minorInv_mul hdet]
  exact LinearMap.IsIdempotentElem.isCompl h'

variable {A P Q} in
/-- **The projection onto the kernel.** If `det A_{P,Q}` is a unit and the minor inverse `G` is an
inner inverse of `A` (`A * G * A = A`), then `1 - G * A` is the projection onto the kernel of `A`
along the subspace of vectors vanishing at the columns outside `Q`. -/
theorem mulVecLin_one_sub_minorInv_mul_eq_projection [Fintype m] [Fintype n] [DecidableEq n]
    (hdet : IsUnit (A.submatrix P Q).det) (h : A * A.minorInv P Q * A = A) :
    (1 - A.minorInv P Q * A).mulVecLin = (LinearMap.ker A.mulVecLin).projection _
      (isCompl_ker_mulVecLin_ker_funLeft_of_mul_minorInv_mul_eq_self hdet h) := by
  set T := (1 - A.minorInv P Q * A).mulVecLin
  have hT : IsIdempotentElem T :=
    (isIdempotentElem_mul_of_mul_mul_eq_self h).one_sub.map mulVecModuleEnd
  -- An idempotent is the projection onto its range along its kernel.
  have key : ∀ (p q : Submodule R (n → R)) (_ : LinearMap.range T = p) (_ : LinearMap.ker T = q)
      (hpq : IsCompl p q), T = p.projection q hpq := by
    rintro p q rfl rfl _
    exact LinearMap.IsIdempotentElem.eq_projection hT
  exact key _ _ (range_mulVecLin_one_sub_mul_of_mul_mul_eq_self h)
    (ker_mulVecLin_one_sub_minorInv_mul hdet) _

section AbsoluteValue

variable [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]

/-- If every entry of `A` has `abv` at most `M`, then every entry of the minor adjugate has `abv`
at most `r! M^(r - 1)`, where `r` is the size of the submatrix `A_{P,Q}`. -/
theorem abv_minorAdjugate_apply_le {A : Matrix m n R} {abv : AbsoluteValue R S} {M : S}
    (hA : ∀ i j, abv (A i j) ≤ M) (P : κ ↪ m) (Q : κ ↪ n) (k : n) (i : m) :
    abv (A.minorAdjugate P Q k i) ≤
      (Fintype.card κ).factorial * M ^ (Fintype.card κ - 1) := by
  by_cases hk : k ∈ Set.range Q
  · obtain ⟨a, rfl⟩ := hk
    by_cases hi : i ∈ Set.range P
    · obtain ⟨b, rfl⟩ := hi
      -- An entry of `adjugate A_{P,Q}` is a Cramer solution for `A_{P,Q}ᵀ` and a standard basis
      -- vector.
      have h1 : abv 1 ≤ 1 := by
        rcases subsingleton_or_nontrivial R with _ | _
        · simp [Subsingleton.elim (1 : R) 0]
        · simp
      rw [minorAdjugate_apply_embedding, adjugate_def, of_apply, ← mul_one (M ^ _)]
      exact abv_cramer_apply_le (A := (A.submatrix P Q)ᵀ) (fun _ _ ↦ hA _ _)
        (fun c ↦ by rw [Pi.single_apply]; split_ifs <;> simp [h1]) b
    · rw [A.minorAdjugate_apply_of_notMem_range_right P Q _ hi, abv.map_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ((abv.nonneg _).trans (hA (P a) (Q a))) _)
  · rw [A.minorAdjugate_apply_of_notMem_range_left P Q hk, abv.map_zero]
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨a⟩⟩
    · simp
    · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ((abv.nonneg _).trans (hA (P a) (Q a))) _)

end AbsoluteValue

end CommRing

section Field

variable {K : Type*} [Field K] [Fintype m] [Fintype n] {A : Matrix m n K} {P : κ ↪ m}
  {Q : κ ↪ n}

/-- **Generalized inverses from a maximal minor.** Over a field, if the square submatrix `A_{P,Q}`
has size the rank of `A` and nonzero determinant, the minor inverse `G` is an inner inverse of
`A`: `A * G * A = A`. -/
theorem mul_minorInv_mul_eq_self (hdet : (A.submatrix P Q).det ≠ 0)
    (hκ : Fintype.card κ = A.rank) :
    A * A.minorInv P Q * A = A := by
  classical
  -- `A` kills the columns of `δ • (1 - G * A)`, which are Cramer kernel vectors.
  have h : A * ((A.submatrix P Q).det • (1 - A.minorInv P Q * A)) = 0 := by
    rw [det_smul_one_sub_minorInv_mul hdet.isUnit]
    ext i l
    simpa [Matrix.mul_apply, mulVec, dotProduct] using
      congr_fun (mulVec_cramerKerVec_eq_zero hdet hκ l) i
  rwa [Matrix.mul_smul, smul_eq_zero_iff_right hdet, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero,
    eq_comm, ← Matrix.mul_assoc] at h

end Field

/-- For an integer matrix with entries of absolute value at most `M` and a nonzero minor
`det A_{P,Q}` of size `r`, the entries of the minor adjugate have absolute value at most `r! Mʳ`. -/
theorem abs_minorAdjugate_apply_le_of_det_ne_zero {A : Matrix m n ℤ} {M : ℤ}
    (hA : ∀ i j, |A i j| ≤ M) {P : κ ↪ m} {Q : κ ↪ n} (hδ : (A.submatrix P Q).det ≠ 0) (k : n)
    (i : m) :
    |A.minorAdjugate P Q k i| ≤ (Fintype.card κ).factorial * M ^ Fintype.card κ := by
  have hM : ∀ i j, AbsoluteValue.abs (A i j) ≤ M := fun i j ↦
    (AbsoluteValue.abs_apply _).trans_le (hA i j)
  rw [← AbsoluteValue.abs_apply]
  refine (abv_minorAdjugate_apply_le hM P Q k i).trans ?_
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  -- If `r ≥ 1`, the nonzero minor has a nonzero entry, so `M ≥ 1`.
  have hM1 : 1 ≤ M := by
    by_contra! hM1
    have h0 : A.submatrix P Q = 0 := by
      ext c d
      have := hA (P c) (Q d)
      rw [submatrix_apply, Matrix.zero_apply]
      exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
    exact hδ (by simp [h0])
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (Nat.sub_le _ 1)) (by positivity)

/-- **Generalized inverses with bounded entries.** Let `A` be an integer matrix of rank `r` over
`ℚ` whose entries have absolute value at most `M`. There are a nonzero integer `δ` and integer
matrices `S` and `T`, all with entries of absolute value at most `r! Mʳ`, such that over `ℚ` the
matrix `δ⁻¹ S` is a generalized inverse of `A` (`A (δ⁻¹ S) A = A`) and `δ⁻¹ T = 1 - δ⁻¹ S A` is an
idempotent with range the kernel of `A`. -/
theorem exists_int_generalizedInverse [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) {M : ℤ} (hA : ∀ i j, |A i j| ≤ M) :
    ∃ (δ : ℤ) (S : Matrix n m ℤ) (T : Matrix n n ℤ), δ ≠ 0 ∧
      |δ| ≤ ((A.map (Int.cast : ℤ → ℚ)).rank.factorial : ℤ) * M ^ (A.map (Int.cast : ℤ → ℚ)).rank ∧
      (∀ i j, |S i j| ≤
        ((A.map (Int.cast : ℤ → ℚ)).rank.factorial : ℤ) * M ^ (A.map (Int.cast : ℤ → ℚ)).rank) ∧
      (∀ i j, |T i j| ≤
        ((A.map (Int.cast : ℤ → ℚ)).rank.factorial : ℤ) * M ^ (A.map (Int.cast : ℤ → ℚ)).rank) ∧
      A.map (Int.cast : ℤ → ℚ) * ((δ : ℚ)⁻¹ • S.map (Int.cast : ℤ → ℚ)) *
          A.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) ∧
      (δ : ℚ)⁻¹ • T.map (Int.cast : ℤ → ℚ) =
        1 - (δ : ℚ)⁻¹ • S.map (Int.cast : ℤ → ℚ) * A.map (Int.cast : ℤ → ℚ) ∧
      IsIdempotentElem ((δ : ℚ)⁻¹ • T.map (Int.cast : ℤ → ℚ)) ∧
      LinearMap.range ((δ : ℚ)⁻¹ • T.map (Int.cast : ℤ → ℚ)).mulVecLin =
        LinearMap.ker (A.map (Int.cast : ℤ → ℚ)).mulVecLin := by
  classical
  -- `δ` is a nonzero `r × r` minor of `A`, `S` its minor adjugate, and the columns of `T` are
  -- Cramer kernel vectors.
  set B := A.map (Int.cast : ℤ → ℚ) with hB
  set r := B.rank
  -- A nonzero `r × r` minor of `A` over `ℚ`, on rows `P` and columns `Q`.
  obtain ⟨P, Q, hPQ⟩ := le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl r)
  have hdetB : (B.submatrix P Q).det = ((A.submatrix P Q).det : ℚ) := by
    rw [hB, submatrix_map]
    simpa only [Int.coe_castRingHom, RingHom.mapMatrix_apply] using
      ((Int.castRingHom ℚ).map_det _).symm
  have hδ : (A.submatrix P Q).det ≠ 0 := by exact_mod_cast hdetB ▸ hPQ
  have hκ : Fintype.card (Fin r) = B.rank := Fintype.card_fin r
  -- The minor inverse of `B` is `δ⁻¹` times the cast of the minor adjugate of `A`.
  have hG : B.minorInv P Q = ((A.submatrix P Q).det : ℚ)⁻¹ • (A.minorAdjugate P Q).map
      (Int.cast : ℤ → ℚ) := by
    rw [minorInv, hdetB, Ring.inverse_eq_inv']
    congr 1
    simpa only [Int.coe_castRingHom] using ((Int.castRingHom ℚ).map_minorAdjugate A P Q).symm
  -- The cast of `T` is `δ • (1 - G * B)`.
  have hT : (of fun k l ↦ A.cramerKerVec P Q l k).map (Int.cast : ℤ → ℚ) =
      ((A.submatrix P Q).det : ℚ) • (1 - B.minorInv P Q * B) := by
    rw [← hdetB, det_smul_one_sub_minorInv_mul hPQ.isUnit]
    ext k l
    simpa only [Int.coe_castRingHom, map_apply, of_apply, hB] using
      (Int.castRingHom ℚ).map_cramerKerVec_apply A P Q l k
  have hδ' : ((A.submatrix P Q).det : ℚ) ≠ 0 := by exact_mod_cast hδ
  have hT' : ((A.submatrix P Q).det : ℚ)⁻¹ •
      (of fun k l ↦ A.cramerKerVec P Q l k).map (Int.cast : ℤ → ℚ) = 1 - B.minorInv P Q * B := by
    rw [hT, smul_smul, inv_mul_cancel₀ hδ', one_smul]
  have hM : ∀ i j, AbsoluteValue.abs (A i j) ≤ M := fun i j ↦
    (AbsoluteValue.abs_apply _).trans_le (hA i j)
  refine ⟨(A.submatrix P Q).det, A.minorAdjugate P Q, of fun k l ↦ A.cramerKerVec P Q l k, hδ,
    ?_, fun k i ↦ ?_, fun k l ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simpa using abv_det_le_factorial_prod' (A.submatrix P Q) AbsoluteValue.abs (b := fun _ ↦ M)
      fun _ _ ↦ hM _ _
  · simpa using abs_minorAdjugate_apply_le_of_det_ne_zero hA hδ k i
  · simpa using abv_cramerKerVec_le (abv := AbsoluteValue.abs) hM P Q l k
  · rw [← hG]
    exact mul_minorInv_mul_eq_self hPQ hκ
  · rw [hT', hG, smul_mul]
  · rw [hT']
    exact (isIdempotentElem_mul_of_mul_mul_eq_self (mul_minorInv_mul_eq_self hPQ hκ)).one_sub
  · rw [hT']
    exact range_mulVecLin_one_sub_mul_of_mul_mul_eq_self (mul_minorInv_mul_eq_self hPQ hκ)

end Matrix
