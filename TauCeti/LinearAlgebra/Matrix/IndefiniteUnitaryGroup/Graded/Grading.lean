/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Data.Fin.Rev
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Gradings of a Gram matrix

Let `J` be a square matrix on an index set `ι` over a ring `R`, `X` a type, `m` a natural
number, and `N`, `c` elements of `R` (in applications, units fixed by an involution; that is
assumed only where it is used). A **grading** of `J`
by `(X, m, N, c)` is an identification of `ι` with `X ⊕ Fin m`, the basis `X` and the *string*
`e₀, …, e_{m-1}`, under which `J` is the graded Gram matrix `TauCeti.gradedGram X m N`: the
identity on `X`, `X` orthogonal to the string, and `e_a` paired with `e_{m-1-a}` to `1`, except
that the middle vector of a string of odd length has norm `-N`. The string length is called `m`,
since gradings are used for hermitian spaces with an adelic frame of signs `s`. A grading of such a
space `V` is a grading of its Gram matrix `V.gram`, and a grading over a number field passes to its
completions and adeles by `Matrix.Grading.map`.

The **grade** of `i ∈ ι` is that of its image, `0` on `X` and `m - 1 - 2a` on `e_a`, and `J` pairs
only opposite grades. The **shift** `𝔢` is `TauCeti.gradedShift X m N c` read along the
identification. It raises the grade by at least `-2`, and on `X ⊕ Fin m` the string powers are
its orbit (`TauCeti.gradedShift_mulVec_stringPower`). Over a commutative star ring, with finite
index sets, a self-adjoint unit `N` and a self-adjoint `c`, the shift of the longer string is
`T†T` for the string map `T` (`TauCeti.formAdjoint_stringMap_mul_stringMap`). The string spans
the complement `X^⊥`: the rows of `J` at `X` are those of the identity, the vectors with zero
coordinates on `X` are the images of the string inclusion, and the rows of `J` on the string are
those of `TauCeti.gradedStringGram m N`.

## Main definitions

* `Matrix.Grading J X m N c`: the gradings of `J` by `(X, m, N, c)`.
* `Matrix.Grading.grade`, `Matrix.Grading.shift`: the grade of an index and the shift.
* `Matrix.Grading.stringMap`: the string map between two gradings with strings of lengths `m + 1`
  and `m`.
* `Matrix.Grading.stringIncl`: the matrix of the string inclusion, with columns the `e_a`.
* `Matrix.Grading.map`: the image of a grading under a ring homomorphism.
* `Matrix.Grading.unitaryGroupEquiv`: `U(J)` read in the coordinates of the grading, as the
  unitary group of the graded Gram matrix.
* `TauCeti.splitGramGrading`: the canonical grading of `splitGram ϱ (middleGram N)` by
  `(X, 2ϱ + 1, N, 0)` along `(gradedSplitEquiv X ϱ).symm`.

## Main results

* `Matrix.Grading.finite_left`: the basis `X` of a grading on a finite index set is finite.
* `Matrix.Grading.star_eq_of_odd`: for a hermitian `J` with an odd string, the middle norm constant
  `N` is self-adjoint.
* `Matrix.Grading.grade_eq_zero_iff_of_even`, `Matrix.Grading.grade_eq_zero_iff_of_odd`:
  characterization of the grade-zero indices for even and odd string lengths.
* `Matrix.Grading.gram_apply_eq_zero_of_grade_add_ne_zero`,
  `Matrix.Grading.inv_gram_apply_eq_zero_of_grade_add_ne_zero`: `J` and `J⁻¹` pair only opposite
  grades.
* `Matrix.Grading.raisesDegree_shift`: the shift raises the grade by at least `-2`.
* `Matrix.Grading.stringMap_apply_eq_zero_of_ne`: the string map lowers the grade by exactly one.
* `Matrix.Grading.mul_map_stringMap_apply_of_raisesDegree`: a matrix that differs from the identity
  by one raising the grade by at least `2` fixes the entries of degree at most `0` of the string
  map.
* `Matrix.Grading.trace_gradedShift_mul_submatrix`: the trace of the shift times a matrix, computed
  in the coordinates of the grading.
* `Matrix.Grading.formAdjoint_stringMap`: the form adjoint of the string map is that of
  `TauCeti.stringMap X X' m N c`, read along the identifications.
* `Matrix.Grading.formAdjoint_stringMap_apply_symm_inl`,
  `Matrix.Grading.formAdjoint_stringMap_apply_symm_inl_right`,
  `Matrix.Grading.formAdjoint_stringMap_apply_symm_inr`: the entries of that form adjoint, which
  vanishes on `X'`, has zero coordinates on `X` and maps `e'_b` to a multiple of `e_{b+1}`.
* `Matrix.Grading.formAdjoint_stringMap_apply_symm_inr_succ_of_even`: for even `m` that multiple is
  `star c` when the grade of `e_{b+1}` is nonnegative.
* `Matrix.Grading.formAdjoint_stringMap_mul_stringMap`,
  `Matrix.Grading.stringMap_mul_formAdjoint_stringMap`: `T†T` and `TT†`, for the string map `T`, are
  the shifts of its source and of its target.
* `Matrix.Grading.gram_mul_apply_symm_inl`: the rows of `J` at `X` are those of the identity.
* `Matrix.Grading.transpose_stringIncl_mul`: multiplying by the transpose of the string inclusion
  takes the rows on the string.
* `Matrix.Grading.transpose_stringIncl_mul_gram`,
  `Matrix.Grading.transpose_stringIncl_mul_gram_mul_stringIncl`: the rows of `J` on the string,
  and the Gram matrix `TauCeti.gradedStringGram m N` of the string.
* `Matrix.Grading.transpose_stringIncl_mul_stringIncl`,
  `Matrix.Grading.exists_stringIncl_mulVec_eq_iff`: the transpose of the string inclusion is a
  left inverse, and the vectors with zero coordinates on `X` are its images.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Weil/Periods/Grading.lean`, declarations `New.Grading`, `New.Grading.gradeOf`,
`New.Grading.gradeOf_inl`, `New.Grading.gradeOf_inr`, `New.Grading.shift`. Here a grading is one
of a matrix rather than of a hermitian space, the identification runs from `ι` to `X ⊕ Fin m`, and
`N` and `c` are parameters. `Matrix.Grading.stringMap` follows `New.Grading.stringMap` in the same
file.
-/

public section

open TauCeti

namespace Matrix

variable {R : Type*} {ι : Type*}

/-- A **grading** of a square matrix `J` by `(X, m, N, c)`: an identification of its index set
with `X ⊕ Fin m`, the basis `X` and the string `e₀, …, e_{m-1}`, under which `J` is the graded
Gram matrix `gradedGram X m N`. The constant `c` enters the shift and the string maps; the
conditions that `N` and `c` be units fixed by an involution are hypotheses of the results that
need them. -/
@[ext]
structure Grading [Zero R] [One R] [Neg R] (J : Matrix ι ι R) (X : Type*) [DecidableEq X] (m : ℕ)
    (N c : R) where
  /-- The identification of the index set with `X` and the string. -/
  indexEquiv : ι ≃ X ⊕ Fin m
  /-- Under the identification, `J` is the graded Gram matrix. -/
  gram_eq : J = (gradedGram X m N).submatrix indexEquiv indexEquiv

namespace Grading

variable {X : Type*} [DecidableEq X] {m : ℕ}

section Basic

variable [Zero R] [One R] [Neg R] {J : Matrix ι ι R} {N c : R} (Y : J.Grading X m N c)

/-! ### The Gram matrix and the grade -/

/-- The entries of `J` are those of the graded Gram matrix at the images of the indices. -/
theorem gram_apply (i j : ι) : J i j = gradedGram X m N (Y.indexEquiv i) (Y.indexEquiv j) :=
  congrFun (congrFun Y.gram_eq i) j

/-- Read along the identification, `J` is the graded Gram matrix. -/
@[simp] theorem submatrix_gram :
    J.submatrix Y.indexEquiv.symm Y.indexEquiv.symm = gradedGram X m N := by
  ext a b
  simp [Y.gram_apply]

include Y in
/-- If `J` is hermitian, so is the graded Gram matrix. -/
theorem isHermitian_gradedGram [Star R] (hJ : J.IsHermitian) : (gradedGram X m N).IsHermitian :=
  Y.submatrix_gram ▸ hJ.submatrix _

include Y in
/-- If `ι` is finite, so is the basis `X` of a grading, as it embeds in `ι`. -/
theorem finite_left [Finite ι] : Finite X :=
  .of_injective _ (Y.indexEquiv.symm.injective.comp Sum.inl_injective)

/-- The **grade** of an index: `0` on `X` and `m - 1 - 2a` on the string vector `e_a`. -/
def grade : ι → ℤ :=
  gradedGrade X m ∘ Y.indexEquiv

/-- The grade is the grade of `X ⊕ Fin m` read along the identification. -/
theorem grade_def : Y.grade = gradedGrade X m ∘ Y.indexEquiv := (rfl)

/-- The vectors of `X` have grade `0`. -/
@[simp] theorem grade_symm_inl (x : X) : Y.grade (Y.indexEquiv.symm (.inl x)) = 0 := by
  simp [grade_def]

/-- The string vector `e_a` has grade `m - 1 - 2a`. -/
@[simp] theorem grade_symm_inr (a : Fin m) :
    Y.grade (Y.indexEquiv.symm (.inr a)) = m - 1 - 2 * a := by
  simp [grade_def]

/-- For a string of even length, the indices of grade zero are those of `X`. -/
theorem grade_eq_zero_iff_of_even (hm : Even m) {i : ι} :
    Y.grade i = 0 ↔ ∃ x, Y.indexEquiv.symm (.inl x) = i := by
  refine ⟨fun hi ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ Y.grade_symm_inl x⟩
  obtain ⟨x | a, rfl⟩ := Y.indexEquiv.symm.surjective i
  · exact ⟨x, rfl⟩
  · rw [grade_def, Function.comp_apply, Equiv.apply_symm_apply, gradedGrade_inr_eq_zero_iff] at hi
    exact (a.ne_rev_of_even hm hi).elim

/-- For a string of odd length, the indices of grade zero are those of `X` together with the
middle string vector. -/
theorem grade_eq_zero_iff_of_odd (hm : Odd m) {i : ι} :
    Y.grade i = 0 ↔ (∃ x, Y.indexEquiv.symm (.inl x) = i) ∨
      Y.indexEquiv.symm (.inr ⟨m / 2, Nat.div_lt_self hm.pos one_lt_two⟩) = i := by
  refine ⟨fun hi ↦ ?_, ?_⟩
  · obtain ⟨x | a, rfl⟩ := Y.indexEquiv.symm.surjective i
    · exact .inl ⟨x, rfl⟩
    · right
      rw [grade_def, Function.comp_apply, Equiv.apply_symm_apply, gradedGrade_inr_eq_zero_iff] at hi
      have hmid : (⟨m / 2, Nat.div_lt_self hm.pos one_lt_two⟩ : Fin m).rev =
          ⟨m / 2, Nat.div_lt_self hm.pos one_lt_two⟩ := Fin.rev_mid_of_odd hm
      rw [Fin.eq_of_eq_rev_of_eq_rev hmid.symm hi]
  · rintro (⟨x, rfl⟩ | rfl)
    · exact Y.grade_symm_inl x
    · rw [grade_def, Function.comp_apply, Equiv.apply_symm_apply, gradedGrade_inr_eq_zero_iff]
      exact (Fin.rev_mid_of_odd hm).symm

/-- **`J` pairs only opposite grades.** -/
theorem gram_apply_eq_zero_of_grade_add_ne_zero {i j : ι} (h : Y.grade i + Y.grade j ≠ 0) :
    J i j = 0 := by
  rw [Y.gram_apply]
  exact gradedGram_apply_eq_zero_of_add_ne_zero N h

/-! ### The string and the complement of `X` -/

/-- The matrix of the **string inclusion** `Fin m → ι`: its column `a` is the basis vector
`e_a`. -/
def stringIncl : Matrix ι (Fin m) R :=
  (1 : Matrix (X ⊕ Fin m) (X ⊕ Fin m) R).submatrix Y.indexEquiv Sum.inr

/-- The entry of the string inclusion at `(i, a)` is `1` if `i` is `e_a`, and `0` otherwise. -/
@[simp] theorem stringIncl_apply (i : ι) (a : Fin m) :
    Y.stringIncl i a = if Y.indexEquiv i = .inr a then 1 else 0 := by
  rw [stringIncl, submatrix_apply, Matrix.one_apply]

end Basic

/-- If `J` is hermitian and has a grading with an odd string, the middle norm constant `N` is
self-adjoint. -/
theorem star_eq_of_odd [AddGroup R] [One R] [StarAddMonoid R] {J : Matrix ι ι R} {N c : R}
    (Y : J.Grading X m N c) (hJ : J.IsHermitian) (hm : Odd m) : star N = N := by
  let a : Fin m := ⟨m / 2, Nat.div_lt_self hm.pos one_lt_two⟩
  have ha : a.rev = a := Fin.rev_mid_of_odd hm
  have hdiag : J (Y.indexEquiv.symm (.inr a)) (Y.indexEquiv.symm (.inr a)) = -N := by
    simp [Y.gram_apply, ha]
  have h := hJ.apply (Y.indexEquiv.symm (.inr a)) (Y.indexEquiv.symm (.inr a))
  rwa [hdiag, star_neg, neg_inj] at h

section Inverse

variable [CommRing R] [Fintype ι] [DecidableEq ι] {J : Matrix ι ι R} {N c : R}
  (Y : J.Grading X m N c)

/-- **`J⁻¹` pairs only opposite grades.** -/
theorem inv_gram_apply_eq_zero_of_grade_add_ne_zero {i j : ι}
    (h : Y.grade i + Y.grade j ≠ 0) : J⁻¹ i j = 0 := by
  -- `X` is finite, as it embeds in `ι`
  let : Fintype X := @Fintype.sumLeft X (Fin m) (Fintype.ofEquiv ι Y.indexEquiv)
  rw [Y.gram_eq, inv_submatrix_equiv]
  exact inv_gradedGram_apply_eq_zero_of_add_ne_zero (by simpa [grade_def] using h)

end Inverse

/-! ### The shift -/

section Shift

variable [Ring R] {J : Matrix ι ι R} {N c : R} (Y : J.Grading X m N c)

/-- The **shift** `𝔢` of the grading: `gradedShift X m N c` read along the identification. It
maps `e_a` to a multiple of `e_{a+1}` and kills `X` and `e_{m-1}`. -/
def shift : Matrix ι ι R :=
  (gradedShift X m N c).submatrix Y.indexEquiv Y.indexEquiv

/-- The shift is `gradedShift X m N c` transported along the identification. -/
theorem shift_def : Y.shift = (gradedShift X m N c).submatrix Y.indexEquiv Y.indexEquiv := (rfl)

/-- Read along the identification, the shift is `gradedShift X m N c`. -/
@[simp] theorem submatrix_shift :
    Y.shift.submatrix Y.indexEquiv.symm Y.indexEquiv.symm = gradedShift X m N c := by
  rw [shift_def, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

/-- **The trace against the shift in the coordinates of the grading**: reading a matrix `A` along
the identification does not change the trace of its product with the shift. -/
theorem trace_gradedShift_mul_submatrix [Fintype ι] [Fintype X] (A : Matrix ι ι R) :
    (gradedShift X m N c * A.submatrix Y.indexEquiv.symm Y.indexEquiv.symm).trace =
      (Y.shift * A).trace := by
  rw [← Y.submatrix_shift, submatrix_mul_equiv, ← reindex_apply, trace_reindex_self]

/-- **The shift raises the grade by at least `-2`**: it maps `e_a` to a multiple of `e_{a+1}`. -/
theorem raisesDegree_shift : RaisesDegree Y.grade (-2) Y.shift :=
  (raisesDegree_gradedShift N c).submatrix Y.indexEquiv

end Shift

section NonAssocRing

variable [NonAssocRing R] {J : Matrix ι ι R} {N c : R} (Y : J.Grading X m N c)

/-- The string inclusion places a vector on the string, with zero coordinates on `X`. -/
theorem stringIncl_mulVec (t : Fin m → R) :
    Y.stringIncl *ᵥ t = fun i ↦ Sum.elim (0 : X → R) t (Y.indexEquiv i) := by
  ext i
  rcases h : Y.indexEquiv i with x | a <;> simp [mulVec, dotProduct, h]

/-- **The vectors with zero coordinates on `X` are the images of the string inclusion.** -/
theorem exists_stringIncl_mulVec_eq_iff (v : ι → R) :
    (∃ t, Y.stringIncl *ᵥ t = v) ↔ ∀ x, v (Y.indexEquiv.symm (.inl x)) = 0 := by
  simp only [stringIncl_mulVec]
  refine ⟨?_, fun h ↦ ⟨fun a ↦ v (Y.indexEquiv.symm (.inr a)), funext fun i ↦ ?_⟩⟩
  · rintro ⟨t, rfl⟩ x
    simp
  · rcases hi : Y.indexEquiv i with x | a <;>
      obtain rfl := Y.indexEquiv.symm_apply_eq.2 hi.symm
    · simp [h]
    · simp

section Fintype

variable [Fintype ι]

/-- Multiplying by the transpose of the string inclusion takes the rows on the string. -/
theorem transpose_stringIncl_mul {n : Type*} (M : Matrix ι n R) :
    Y.stringInclᵀ * M = M.submatrix (Y.indexEquiv.symm ∘ Sum.inr) id := by
  have := Finite.of_equiv ι Y.indexEquiv
  rw [stringIncl, transpose_submatrix, transpose_one, one_submatrix_mul]

/-- **The transpose of the string inclusion is a left inverse**: it reads the string
coordinates. -/
@[simp] theorem transpose_stringIncl_mul_stringIncl : Y.stringInclᵀ * Y.stringIncl = 1 := by
  rw [transpose_stringIncl_mul]
  ext a b
  simp [Matrix.one_apply]

/-- **The rows of `J` at `X` are those of the identity**: the pairing of `x ∈ X` with a vector
is its coordinate at `x`. -/
theorem gram_mul_apply_symm_inl {n : Type*} (M : Matrix ι n R) (x : X) (k : n) :
    (J * M) (Y.indexEquiv.symm (.inl x)) k = M (Y.indexEquiv.symm (.inl x)) k := by
  let : Fintype X := @Fintype.sumLeft X (Fin m) (Fintype.ofEquiv ι Y.indexEquiv)
  have h := congrFun (congrFun (submatrix_mul_equiv (gradedGram X m N)
    (M.submatrix Y.indexEquiv.symm id) Y.indexEquiv Y.indexEquiv id) (Y.indexEquiv.symm (.inl x))) k
  rw [← Y.gram_eq] at h
  simpa [gradedGram_mul_apply_inl] using h

/-- **The rows of `J` on the string** are those of the string block `gradedStringGram m N`. -/
theorem transpose_stringIncl_mul_gram :
    Y.stringInclᵀ * J = gradedStringGram m N * Y.stringInclᵀ := by
  rw [transpose_stringIncl_mul]
  ext a j
  rcases h : Y.indexEquiv j with x | b <;> simp [Matrix.mul_apply, Y.gram_apply, h]

/-- **The Gram matrix of the string** is the string block `gradedStringGram m N`. -/
theorem transpose_stringIncl_mul_gram_mul_stringIncl :
    Y.stringInclᵀ * J * Y.stringIncl = gradedStringGram m N := by
  have := Finite.of_equiv ι Y.indexEquiv
  rw [transpose_stringIncl_mul, stringIncl, mul_submatrix_one, submatrix_submatrix]
  ext a b
  simp [Y.gram_apply]

end Fintype

/-! ### Change of rings -/

variable {S : Type*} [NonAssocRing S] (f : R →+* S)

/-- The image of a grading of `J` under a ring homomorphism `f`: a grading of `J.map f` by
`(X, m, f N, f c)`, with the same identification. -/
def map : (J.map f).Grading X m (f N) (f c) where
  indexEquiv := Y.indexEquiv
  gram_eq := by rw [← TauCeti.gradedGram_map, submatrix_map, ← Y.gram_eq]

/-- The image of a grading has the same identification. -/
@[simp] theorem map_indexEquiv : (Y.map f).indexEquiv = Y.indexEquiv := (rfl)

/-- The image of a grading has the same grades. -/
@[simp] theorem grade_map : (Y.map f).grade = Y.grade := (rfl)

/-- The string inclusion of the image of a grading is the image of the string inclusion. -/
@[simp] theorem stringIncl_map : (Y.map f).stringIncl = Y.stringIncl.map f := by
  ext i a
  simp [apply_ite f]

end NonAssocRing

/-- The shift of the image of a grading is the image of the shift. -/
@[simp] theorem shift_map [Ring R] {S : Type*} [Ring S] {J : Matrix ι ι R} {N c : R}
    (Y : J.Grading X m N c) (f : R →+* S) : (Y.map f).shift = Y.shift.map f := by
  rw [shift_def, shift_def, map_indexEquiv, ← submatrix_map, gradedShift_map]

/-! ### The string map of two gradings -/

private theorem mul_gradedGram_apply_inr {R X n : Type*} {s : ℕ} [DecidableEq X] [Fintype X]
    [NonAssocRing R] (N : R) (M : Matrix n (X ⊕ Fin s) R) (i : n) (b : Fin s) :
    (M * gradedGram X s N) i (.inr b) =
      M i (.inr b.rev) * gradedGram X s N (.inr b.rev) (.inr b) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.rev_eq_iff]

section StringMap

variable {R ι ι' X X' : Type*} [DecidableEq X] [DecidableEq X'] {m : ℕ}

section Ring

variable [Ring R] {J : Matrix ι ι R} {J' : Matrix ι' ι' R} {N c : R}
  (Y : J.Grading X (m + 1) N c) (Y' : J'.Grading X' m N c)

/-- The **string map** of a grading `Y` with string `e₀, …, e_m` and a grading `Y'` with string
`e'₀, …, e'_{m-1}`, for the same constants: `stringMap X X' m N c` read along the two
identifications. It maps `e_a` to a multiple of `e'_a` for `a < m`, and kills `e_m` and `X`. -/
def stringMap : Matrix ι' ι R :=
  (TauCeti.stringMap X X' m N c).submatrix Y'.indexEquiv Y.indexEquiv

/-- The string map is `TauCeti.stringMap X X' m N c` transported along the identifications. -/
theorem stringMap_def : Y.stringMap Y' =
    (TauCeti.stringMap X X' m N c).submatrix Y'.indexEquiv Y.indexEquiv := (rfl)

/-- Read along the identifications, the string map is `TauCeti.stringMap X X' m N c`. -/
@[simp] theorem submatrix_stringMap :
    (Y.stringMap Y').submatrix Y'.indexEquiv.symm Y.indexEquiv.symm =
      TauCeti.stringMap X X' m N c := by
  simp [stringMap_def]

/-- The string map lowers the grade by exactly one: its entry `(i, j)` vanishes unless the grade of
`i` is one less than that of `j`. -/
theorem stringMap_apply_eq_zero_of_ne {i : ι'} {j : ι} (h : Y'.grade i ≠ Y.grade j - 1) :
    Y.stringMap Y' i j = 0 := by
  rw [stringMap_def, submatrix_apply]
  exact TauCeti.stringMap_apply_eq_zero_of_ne N c (by simpa [grade_def] using h)

/-- The string map of the images of two gradings is the image of the string map. -/
@[simp] theorem stringMap_map {S : Type*} [Ring S] (f : R →+* S) :
    (Y.map f).stringMap (Y'.map f) = (Y.stringMap Y').map f := by
  rw [stringMap_def, stringMap_def, map_indexEquiv, map_indexEquiv, ← submatrix_map,
    TauCeti.stringMap_map]

/-- **The string map up to matrices raising the grade by two.** Let `T` be the image of the string
map under a ring homomorphism `f`. The string map lowers the grade by exactly one, so a matrix `M`
with `M - 1` raising the grade of `Y'` by at least `2` fixes the entries of `T` of degree at most
`0`: `(M T) i j = T i j` whenever the grade of `i` is at most that of `j`. -/
theorem mul_map_stringMap_apply_of_raisesDegree [Fintype ι'] [DecidableEq ι'] {S : Type*} [Ring S]
    (f : R →+* S) {M : Matrix ι' ι' S} (hM : RaisesDegree Y'.grade 2 (M - 1)) {i : ι'} {j : ι}
    (hij : Y'.grade i ≤ Y.grade j) :
    (M * (Y.stringMap Y').map f) i j = f (Y.stringMap Y' i j) := by
  have hsub : ((M - 1) * (Y.stringMap Y').map f : Matrix ι' ι S) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : Y'.grade l = Y.grade j - 1
    · rw [hM.apply_eq_zero (by omega), zero_mul]
    · rw [map_apply, Y.stringMap_apply_eq_zero_of_ne Y' hl, map_zero, mul_zero]
  rwa [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_eq_zero, map_apply] at hsub

end Ring

variable [CommRing R] [StarRing R] [Fintype ι] [DecidableEq ι] [Fintype ι']
  {J : Matrix ι ι R} {J' : Matrix ι' ι' R} {N c : R}
  (Y : J.Grading X (m + 1) N c) (Y' : J'.Grading X' m N c)

/-- The form adjoint of the string map is that of `TauCeti.stringMap X X' m N c`, read along the
identifications. -/
theorem formAdjoint_stringMap [Fintype X] [Fintype X'] : formAdjoint J J' (Y.stringMap Y') =
    (formAdjoint (gradedGram X (m + 1) N) (gradedGram X' m N)
      (TauCeti.stringMap X X' m N c)).submatrix Y.indexEquiv Y'.indexEquiv := by
  rw [← formAdjoint_submatrix_equiv, ← Y.gram_eq, ← Y'.gram_eq, stringMap_def]

/-- The rows at `X` of the form adjoint of the string map vanish. -/
@[simp] theorem formAdjoint_stringMap_apply_symm_inl (x : X) (l : ι') :
    formAdjoint J J' (Y.stringMap Y') (Y.indexEquiv.symm (.inl x)) l = 0 := by
  by_cases hJ : IsUnit J.det
  · rw [← Y.gram_mul_apply_symm_inl (formAdjoint _ _ _), mul_formAdjoint hJ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases hj : Y'.indexEquiv j with y | b <;> simp [stringMap_def, hj]
  · rw [formAdjoint_def, nonsing_inv_apply_not_isUnit _ hJ]
    simp

/-- The columns at `X'` of the form adjoint of the string map vanish. -/
@[simp] theorem formAdjoint_stringMap_apply_symm_inl_right (i : ι) (y : X') :
    formAdjoint J J' (Y.stringMap Y') i (Y'.indexEquiv.symm (.inl y)) = 0 := by
  rw [formAdjoint_def, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases hj : Y'.indexEquiv j with z | b <;>
    simp [Matrix.mul_apply, stringMap_def, Y'.gram_apply, hj]

/-- **The form adjoint of the string map on the strings**: it maps `e'_b` to a multiple of
`e_{b+1}`, where `N'` is the inverse of `N`. -/
theorem formAdjoint_stringMap_apply_symm_inr {N' : R} (h : N * N' = 1) (a : Fin (m + 1))
    (b : Fin m) :
    formAdjoint J J' (Y.stringMap Y') (Y.indexEquiv.symm (.inr a)) (Y'.indexEquiv.symm (.inr b)) =
      if a = b.succ then (if a = a.rev then -N' else 1) *
        (star (stringMapCoeff m N c a.rev) * if b = b.rev then -N else 1) else 0 := by
  let : Fintype X := @Fintype.sumLeft X (Fin (m + 1)) (Fintype.ofEquiv ι Y.indexEquiv)
  let : Fintype X' := @Fintype.sumLeft X' (Fin m) (Fintype.ofEquiv ι' Y'.indexEquiv)
  have hab : a.rev = b.rev.castSucc ↔ a = b.succ := by
    rw [← Fin.rev_succ, Fin.rev_inj]
  simp only [formAdjoint_stringMap, submatrix_apply, Equiv.apply_symm_apply]
  rw [formAdjoint_def, inv_gradedGram h, Matrix.mul_assoc, gradedGram_mul_apply_inr,
    mul_gradedGram_apply_inr]
  simp only [conjTranspose_apply, stringMap_inr_inr, gradedGram_inr_inr,
    Fin.rev_rev, ite_true, hab]
  by_cases ha : a = b.succ <;> simp [ha, eq_comm]

/-- **The rows of nonnegative grade of the form adjoint of the string map**: for a string of `Y'` of
even length `m`, the only nonzero entry in the row of `e_{b+1}`, for `2 (b + 1) ≤ m`, is `star c`,
at `e'_b`. For `2 (b + 1) = m` this is the row of the middle vector of `Y`. -/
theorem formAdjoint_stringMap_apply_symm_inr_succ_of_even (hN : IsUnit N) (hN' : star N = N)
    (hm : Even m) {b : Fin m} (hb : 2 * ((b : ℕ) + 1) ≤ m) (l : ι') :
    formAdjoint J J' (Y.stringMap Y') (Y.indexEquiv.symm (.inr b.succ)) l =
      if Y'.indexEquiv l = .inr b then star c else 0 := by
  obtain ⟨u, rfl⟩ := hN
  obtain ⟨y | d, rfl⟩ := Y'.indexEquiv.symm.surjective l
  · simp
  · have hrev : (b.succ.rev : ℕ) = m - (b + 1) := by simp only [Fin.val_succ, Fin.val_rev]; omega
    have hmid : b.succ = b.succ.rev ↔ 2 * ((b : ℕ) + 1) = m := by
      rw [Fin.ext_iff, hrev, Fin.val_succ]
      omega
    rw [Y.formAdjoint_stringMap_apply_symm_inr Y' u.mul_inv]
    simp only [Fin.succ_inj, Equiv.apply_symm_apply, Sum.inr.injEq, eq_comm (a := b)]
    refine if_congr Iff.rfl ?_ rfl
    rw [ite_eq_right (d.ne_rev_of_even hm), stringMapCoeff_def, ite_eq_left hm, hrev,
      ite_eq_right (show ¬2 * (m - ((b : ℕ) + 1)) < m by omega)]
    simp only [hmid]
    rcases hb.eq_or_lt with h | h
    · rw [ite_eq_left h, ite_eq_left (by omega), star_mul, star_neg, hN']
      linear_combination (star c) * u.inv_mul
    · rw [ite_eq_right h.ne, ite_eq_right (by omega), one_mul, mul_one]

/-- **`T†T = 𝔢`**: the form adjoint of the string map composed with the string map is the shift of
the source. -/
theorem formAdjoint_stringMap_mul_stringMap (hN : IsUnit N) (hN' : star N = N)
    (hc : star c = c) : formAdjoint J J' (Y.stringMap Y') * Y.stringMap Y' = Y.shift := by
  -- `X` and `X'` are finite, as they embed in `ι` and `ι'`
  let : Fintype X := @Fintype.sumLeft X (Fin (m + 1)) (Fintype.ofEquiv ι Y.indexEquiv)
  let : Fintype X' := @Fintype.sumLeft X' (Fin m) (Fintype.ofEquiv ι' Y'.indexEquiv)
  rw [formAdjoint_stringMap, stringMap_def, submatrix_mul_equiv,
    TauCeti.formAdjoint_stringMap_mul_stringMap hN hN' hc, shift_def]

/-- **`TT† = 𝔢'`**: the string map composed with its form adjoint is the shift of the target. -/
theorem stringMap_mul_formAdjoint_stringMap (hN : IsUnit N) (hN' : star N = N)
    (hc : star c = c) : Y.stringMap Y' * formAdjoint J J' (Y.stringMap Y') = Y'.shift := by
  let : Fintype X := @Fintype.sumLeft X (Fin (m + 1)) (Fintype.ofEquiv ι Y.indexEquiv)
  let : Fintype X' := @Fintype.sumLeft X' (Fin m) (Fintype.ofEquiv ι' Y'.indexEquiv)
  rw [formAdjoint_stringMap, stringMap_def, submatrix_mul_equiv,
    TauCeti.stringMap_mul_formAdjoint_stringMap hN hN' hc, shift_def]

end StringMap

/-! ### The unitary group in the coordinates of a grading -/

section Unitary

variable [Ring R] [StarRing R] [Fintype ι] [DecidableEq ι] [Fintype X] {J : Matrix ι ι R}
  {N c : R} (Y : J.Grading X m N c)

/-- The **unitary group in graded coordinates**: reindexing along the identification of a grading
`Y` of `J` is an isomorphism from `U(J)` onto the unitary group of the graded Gram matrix. -/
def unitaryGroupEquiv : unitaryGroupOf J ≃* unitaryGroupOf (gradedGram X m N) :=
  TauCeti.Subgroup.congrOfMapEq (Y.indexEquiv.reindexGL R) <| by
    rw [Equiv.map_reindexGL_unitaryGroupOf, reindex_apply, Y.submatrix_gram]

/-- In graded coordinates the matrix of `g` is reindexed along the identification. -/
@[simp] theorem coe_unitaryGroupEquiv (g : unitaryGroupOf J) :
    ((Y.unitaryGroupEquiv g : GL (X ⊕ Fin m) R) : Matrix (X ⊕ Fin m) (X ⊕ Fin m) R) =
      ((g : GL ι R) : Matrix ι ι R).submatrix Y.indexEquiv.symm Y.indexEquiv.symm := by
  rw [unitaryGroupEquiv, TauCeti.Subgroup.coe_congrOfMapEq_apply, Equiv.coe_reindexGL]

/-- Back from graded coordinates, the matrix of `h` is reindexed along the identification. -/
@[simp] theorem coe_unitaryGroupEquiv_symm (h : unitaryGroupOf (gradedGram X m N)) :
    ((Y.unitaryGroupEquiv.symm h : GL ι R) : Matrix ι ι R) =
      ((h : GL (X ⊕ Fin m) R) : Matrix (X ⊕ Fin m) (X ⊕ Fin m) R).submatrix Y.indexEquiv
        Y.indexEquiv := by
  rw [unitaryGroupEquiv, TauCeti.Subgroup.coe_congrOfMapEq_symm_apply, Equiv.reindexGL_symm,
    Equiv.coe_reindexGL, Equiv.symm_symm]

end Unitary

end Grading

end Matrix

namespace TauCeti

/-- For an odd string length `2 * ϱ + 1`, the split Gram matrix
`splitGram ϱ (middleGram (κ := X) N)` carries a canonical grading by `(X, 2 * ϱ + 1, N, 0)` along
`(gradedSplitEquiv X ϱ).symm`. -/
def splitGramGrading {R : Type*} [Zero R] [One R] [Neg R] (X : Type*) [DecidableEq X] (ϱ : ℕ)
    (N : R) :
    (splitGram ϱ (middleGram (κ := X) N)).Grading X (2 * ϱ + 1) N 0 where
  indexEquiv := (gradedSplitEquiv X ϱ).symm
  gram_eq := by
    rw [← reindex_gradedGram (R := R) (X := X) ϱ N, Matrix.reindex_apply]

/-- The index identification of `splitGramGrading` is `(gradedSplitEquiv X ϱ).symm`. -/
@[simp] theorem splitGramGrading_indexEquiv {R : Type*} [Zero R] [One R] [Neg R]
    (X : Type*) [DecidableEq X] (ϱ : ℕ) (N : R) :
    (splitGramGrading X ϱ N).indexEquiv = (gradedSplitEquiv X ϱ).symm := (rfl)

end TauCeti
