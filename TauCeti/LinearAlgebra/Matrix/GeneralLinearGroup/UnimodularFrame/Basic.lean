/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Unimodular
public import TauCeti.LinearAlgebra.Unimodular.List.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Unimodular frames and their faces

A unimodular `k`-frame of `Rⁿ` is an `n × k` matrix `A` with a left inverse `B * A = 1`: its
columns form a basis of a free direct summand of `Rⁿ` (van der Kallen's unimodular sequences of
length `p` are the `Fin p`-frames). The general linear group `GL n R` acts on the `n × k` matrices
by left multiplication and, over a commutative ring, preserves frames, `B * g⁻¹` being a left
inverse of `g • A`; it thus acts on the set `TauCeti.unimodularFrames R n k` of frames. A frame
with a single column is a unimodular vector in the sense of `Module.IsUnimodular`
(`TauCeti.mem_unimodularFrames_iff_isUnimodular`). Deleting the `i`-th column of a `(p + 1)`-frame
gives a `p`-frame (`TauCeti.frameFace`), equivariantly, and these faces satisfy the
semi-simplicial identities (`TauCeti.frameFace_comp_frameFace`).

## Main definitions

* `TauCeti.unimodularFrames R n k`: the unimodular `k`-frames of `Rⁿ`, a set of `n × k` matrices
  on which `GL n R` acts by left multiplication.
* `TauCeti.frameFace R n i`: the equivariant map deleting the `i`-th column of a frame.

## Main results

* `TauCeti.submatrix_one_mem_unimodularFrames`: the standard frame of an injective `f : k → n`
  is a frame.
* `TauCeti.submatrix_equiv_mem_unimodularFrames_iff`: being a frame is invariant under
  reindexing the rows and columns.
* `TauCeti.fromBlocks_zero_zero_mem_unimodularFrames_iff`: a direct sum of matrices is a frame
  exactly when both summands are.
* `TauCeti.fromCols_submatrix_one_mem_unimodularFrames_iff`: a matrix completes a standard frame to
  a frame exactly when it has a left inverse vanishing on the columns of that standard frame.
* `TauCeti.mul_units_mem_unimodularFrames`: frames are stable under changes of column basis.
* `TauCeti.isEmpty_unimodularFrames_of_card_lt`: over a ring satisfying the rank condition,
  for instance a nontrivial commutative ring, no frame has more columns than rows.
* `TauCeti.mem_unimodularFrames_iff_isUnit`: over a stably finite ring, for instance a commutative
  ring, the square frames are the invertible matrices.
* `TauCeti.mem_unimodularFrames_iff_isUnimodular`: the frames with one column are the unimodular
  vectors.
* `TauCeti.of_vecCons_mem_unimodularFrames_iff`: a vector `v` prepends to a frame `A` as a frame
  exactly when some functional vanishing on the columns of `A` takes the value `1` at `v`; the
  introduction form is `TauCeti.of_vecCons_mem_unimodularFrames`.
* `TauCeti.isUnimodularList_ofFn_col_iff`: the frames are the matrices whose columns form a
  unimodular list, in the module of columns over the opposite ring;
  `TauCeti.isUnimodularList_ofFn_append_col_iff` is the form for the columns of a matrix `(A, u)`.
* `TauCeti.mem_unimodularFrames_mulOpposite_iff`: the frames over the opposite ring are the
  transposes of the matrices with a right inverse.
* `TauCeti.frameFace_comp_frameFace`: the semi-simplicial identities between the faces.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  2.4 (unimodular sequences).
-/

public section

noncomputable section

open Matrix

namespace TauCeti

section Ring

variable (R : Type*) [Ring R] (n : Type*) [Fintype n]

/-- The unimodular `k`-frames of `Rⁿ`: the `n × k` matrices `A` with a left inverse `B * A = 1`,
whose columns form a basis of a free direct summand of `Rⁿ`. Over a commutative ring they form a
sub-`GL n R`-set of the `n × k` matrices, `B * g⁻¹` being a left inverse of `g • A`. -/
@[expose] def unimodularFrames (k : Type*) [DecidableEq k] : Set (Matrix n k R) :=
  {A | ∃ B : Matrix k n R, B * A = 1}

variable {R n} {k l : Type*} [DecidableEq k] [DecidableEq l]

theorem mem_unimodularFrames_iff {A : Matrix n k R} :
    A ∈ unimodularFrames R n k ↔ ∃ B : Matrix k n R, B * A = 1 :=
  Iff.rfl

/-- Deleting some columns of a frame leaves a frame. -/
theorem submatrix_mem_unimodularFrames {A : Matrix n k R} (hA : A ∈ unimodularFrames R n k)
    {f : l → k} (hf : Function.Injective f) : A.submatrix id f ∈ unimodularFrames R n l := by
  obtain ⟨B, hB⟩ := hA
  exact ⟨B.submatrix f id, by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hB, submatrix_one _ hf]⟩

/-- Reindexing the rows and columns along equivalences preserves the frame condition. -/
@[simp]
theorem submatrix_equiv_mem_unimodularFrames_iff {m : Type*} [Fintype m] (e : m ≃ n) (e' : l ≃ k)
    {A : Matrix n k R} :
    A.submatrix e e' ∈ unimodularFrames R m l ↔ A ∈ unimodularFrames R n k := by
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨B.submatrix e'.symm e.symm, ?_⟩,
    fun ⟨B, hB⟩ ↦ ⟨B.submatrix e' e, ?_⟩⟩
  · have hA : A = (A.submatrix e e').submatrix e.symm e'.symm := by
      ext
      simp
    rw [hA, submatrix_mul_equiv, hB, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, hB, submatrix_one_equiv]

/-- **Prepending a vector to a frame.** If `B * A = 1` and a functional `f` vanishes on the columns
of `A` and takes the value `1` at `v`, then the matrix `(v, A)`, with first column `v` followed by
the columns of `A`, is a frame: a left inverse has first row `f`, followed by the rows of
`B - (B v) f`. -/
theorem of_vecCons_mem_unimodularFrames {p : ℕ} {A : Matrix n (Fin p) R}
    {B : Matrix (Fin p) n R} (hBA : B * A = 1) {v f : n → R} (hfA : f ᵥ* A = 0)
    (hfv : f ⬝ᵥ v = 1) :
    (of fun r ↦ vecCons (v r) (A r)) ∈ unimodularFrames R n (Fin (p + 1)) := by
  refine ⟨of fun i r ↦ vecCons (f r) (fun j ↦ (B - vecMulVec (B *ᵥ v) f) j r) i, ?_⟩
  have hfA' (c : Fin p) : ∑ r, f r * A r c = 0 := congrFun hfA c
  have hBA' (j c : Fin p) : ∑ r, B j r * A r c = (1 : Matrix (Fin p) (Fin p) R) j c := by
    rw [← hBA, Matrix.mul_apply]
  simp only [dotProduct] at hfv
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, vecMulVec_apply, mul_assoc,
      ← Finset.mul_sum, hfv, hfA', hBA', mulVec, dotProduct, Matrix.one_apply, Fin.succ_inj,
      eq_comm (a := (0 : Fin _))]

/-- The matrix `(v, A)`, with first column `v` followed by the columns of `A`, is a frame exactly
when `A` is a frame and some functional vanishes on the columns of `A` and takes the value `1` at
`v`, as the first row of a left inverse does. -/
theorem of_vecCons_mem_unimodularFrames_iff {p : ℕ} {A : Matrix n (Fin p) R} {v : n → R} :
    (of fun r ↦ vecCons (v r) (A r)) ∈ unimodularFrames R n (Fin (p + 1)) ↔
      A ∈ unimodularFrames R n (Fin p) ∧ ∃ f : n → R, f ᵥ* A = 0 ∧ f ⬝ᵥ v = 1 := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨?_, C 0, funext fun c ↦ ?_, ?_⟩,
    fun ⟨⟨B, hB⟩, f, hfA, hfv⟩ ↦ of_vecCons_mem_unimodularFrames hB hfA hfv⟩
  · convert submatrix_mem_unimodularFrames ⟨C, hC⟩ (Fin.succ_injective p)
    ext r c
    simp
  · simpa [Matrix.mul_apply, vecMul, dotProduct, Matrix.one_apply, eq_comm (a := (0 : Fin _))] using
      congrFun₂ hC 0 c.succ
  · simpa [Matrix.mul_apply, dotProduct] using congrFun₂ hC 0 0

/-- Frames are stable under right multiplication by the general linear group of the columns. -/
theorem mul_units_mem_unimodularFrames [Fintype k] {A : Matrix n k R}
    (hA : A ∈ unimodularFrames R n k) (u : GL k R) :
    A * (u : Matrix k k R) ∈ unimodularFrames R n k := by
  obtain ⟨B, hB⟩ := mem_unimodularFrames_iff.mp hA
  exact mem_unimodularFrames_iff.mpr ⟨((u⁻¹ : GL k R) : Matrix k k R) * B, by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc B, hB]⟩

/-- **Direct sums of frames.** A block diagonal matrix is a unimodular frame exactly when both of
its blocks are. -/
@[simp]
theorem fromBlocks_zero_zero_mem_unimodularFrames_iff {m : Type*} [Fintype m]
    {A : Matrix n k R} {B : Matrix m l R} :
    fromBlocks A 0 0 B ∈ unimodularFrames R (n ⊕ m) (k ⊕ l) ↔
      A ∈ unimodularFrames R n k ∧ B ∈ unimodularFrames R m l := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨⟨A', hA⟩, B', hB⟩ ↦ ⟨fromBlocks A' 0 0 B', by
    simp [fromBlocks_multiply, hA, hB]⟩⟩
  rw [← fromBlocks_toBlocks C, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hC
  exact ⟨⟨C.toBlocks₁₁, by simpa using hC.1⟩, C.toBlocks₂₂, by simpa using hC.2.2.2⟩

/-- Over a ring satisfying the rank condition, for instance a nontrivial commutative ring, there are
no unimodular frames with more columns than rows: a left inverse `B * A = 1` of an `n × k` matrix
makes `v ↦ v ᵥ* A` a surjection from `Rⁿ` onto `Rᵏ`, which forces `card k ≤ card n`. -/
theorem isEmpty_unimodularFrames_of_card_lt [RankCondition R] [Fintype k]
    (h : Fintype.card n < Fintype.card k) : IsEmpty (unimodularFrames R n k) :=
  ⟨fun ⟨A, hA⟩ ↦ h.not_ge <| card_le_of_surjective R A.vecMulLinear <|
    vecMul_surjective_iff_exists_left_inverse.2 (mem_unimodularFrames_iff.1 hA)⟩

variable [DecidableEq n]

/-- A square matrix is a unimodular frame exactly when it is invertible, over every ring for which
one-sided inverses of square matrices are two-sided, for instance a commutative ring. -/
theorem mem_unimodularFrames_iff_isUnit [IsStablyFiniteRing R] {A : Matrix n n R} :
    A ∈ unimodularFrames R n n ↔ IsUnit A :=
  mem_unimodularFrames_iff.trans isUnit_iff_exists_inv'.symm

/-- The standard frame `(e_(f a))_a` of an injective `f : k → n`, the columns `f` of the identity
matrix, is a unimodular frame. -/
theorem submatrix_one_mem_unimodularFrames {f : k → n} (hf : Function.Injective f) :
    (1 : Matrix n n R).submatrix id f ∈ unimodularFrames R n k :=
  ⟨(1 : Matrix n n R).submatrix f id, submatrix_one_mul_submatrix_one ⟨f, hf⟩⟩

/-- **Completing a standard frame.** A matrix `A` completes the standard frame `(e_(f a))_a` of an
injective `f` to a frame exactly when `A` has a left inverse whose columns indexed by the values
of `f` vanish. -/
theorem fromCols_submatrix_one_mem_unimodularFrames_iff [Finite k]
    {A : Matrix n k R} {f : l → n} (hf : Function.Injective f) :
    fromCols A ((1 : Matrix n n R).submatrix id f) ∈ unimodularFrames R n (k ⊕ l) ↔
      ∃ B : Matrix k n R, B * A = 1 ∧ ∀ j a, B j (f a) = 0 := by
  have := Fintype.ofFinite k
  have := Finite.of_injective f hf
  have := Fintype.ofFinite l
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨B.submatrix Sum.inl id, ?_, fun j a ↦ ?_⟩, fun ⟨B, hBA, hB⟩ ↦
    ⟨fromRows B ((1 : Matrix n n R).submatrix f id - A.submatrix f id * B), ?_⟩⟩
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hB (.inl i) (.inl j)
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hB (.inl j) (.inr a)
  · have h₁ : B * (1 : Matrix n n R).submatrix id f = 0 := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply, hB]
    have h₂ : (1 : Matrix n n R).submatrix f id * A = A.submatrix f id := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    have h₃ : (1 : Matrix n n R).submatrix f id * (1 : Matrix n n R).submatrix id f = 1 :=
      submatrix_one_mul_submatrix_one ⟨f, hf⟩
    simp [Matrix.sub_mul, Matrix.mul_assoc, hBA, h₁, h₂, h₃]

/-- Frames are stable under left multiplication by the general linear group. -/
theorem mul_mem_unimodularFrames (g : GL n R) {A : Matrix n k R}
    (hA : A ∈ unimodularFrames R n k) : (g : Matrix n n R) * A ∈ unimodularFrames R n k := by
  obtain ⟨B, hB⟩ := hA
  exact ⟨B * ((g⁻¹ : GL n R) : Matrix n n R), by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc _ (g : Matrix n n R), hB]⟩

omit [DecidableEq n] in
/-- There is exactly one frame with no columns, the empty matrix. -/
instance [IsEmpty k] : Unique (unimodularFrames R n k) where
  default := ⟨0, mem_unimodularFrames_iff.2 ⟨0, Subsingleton.elim _ _⟩⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

omit [DecidableEq n] in
/-- The columns of a matrix form a unimodular list, over the opposite ring, exactly when the matrix
is a unimodular frame. -/
theorem isUnimodularList_ofFn_col_iff {p : ℕ} {A : Matrix n (Fin p) R} :
    IsUnimodularList Rᵐᵒᵖ (List.ofFn A.col) ↔ A ∈ unimodularFrames R n (Fin p) := by
  classical
  induction p with
  | zero => simpa using ⟨0, Subsingleton.elim _ _⟩
  | succ p ih =>
    have hA : (of fun r ↦ vecCons (A.col 0 r) (A.submatrix id Fin.succ r)) = A := by
      ext r c
      cases c using Fin.cases <;> simp
    have hcons := of_vecCons_mem_unimodularFrames_iff (A := A.submatrix id Fin.succ) (v := A.col 0)
    rw [hA] at hcons
    rw [List.ofFn_succ, isUnimodularList_cons, hcons]
    refine and_comm.trans (and_congr (ih (A := A.submatrix id Fin.succ))
      ⟨fun ⟨f, hf, hf'⟩ ↦ ?_, fun ⟨b, hb', hb⟩ ↦ ?_⟩)
    · -- a linear functional on columns is given by a row
      have hfb (v : n → R) : (fun i ↦ (f (Pi.single i 1)).unop) ⬝ᵥ v = (f v).unop := by
        simpa [dotProduct] using (LinearMap.apply_eq_sum_apply_single_one_mul (LinearMap.pi
          fun _ : Unit ↦ (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.toLinearMap ∘ₗ f) v ()).symm
      refine ⟨_, funext fun j ↦ ?_, (hfb (A.col 0)).trans (by rw [hf, MulOpposite.unop_one])⟩
      rw [vecMul_apply, col_submatrix_eq_comp, Function.comp_id, hfb,
        hf' _ (List.mem_ofFn.2 ⟨j, rfl⟩), MulOpposite.unop_zero, Pi.zero_apply]
    · have hg (x : n → R) : ((MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap ∘ₗ
          dotProductBilin ℕ Rᵐᵒᵖ b) x = MulOpposite.op (b ⬝ᵥ x) := by simp
      refine ⟨_, (hg _).trans (by rw [hb, MulOpposite.op_one]), fun x hx ↦ ?_⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      have := congrFun hb' j
      rw [vecMul_apply, col_submatrix_eq_comp, Function.comp_id, Pi.zero_apply] at this
      rw [hg, this, MulOpposite.op_zero]

omit [DecidableEq n] in
/-- The columns of `A` followed by those of `u` form a unimodular list, over the opposite ring,
exactly when the matrix `(A, u)` is a unimodular frame. -/
theorem isUnimodularList_ofFn_append_col_iff {p q : ℕ} {A : Matrix n (Fin p) R}
    {u : Matrix n (Fin q) R} :
    IsUnimodularList Rᵐᵒᵖ (List.ofFn (Fin.append A.col u.col)) ↔
      fromCols A u ∈ unimodularFrames R n (Fin p ⊕ Fin q) := by
  have h : Fin.append A.col u.col =
      ((fromCols A u).submatrix id finSumFinEquiv.symm).col := by
    ext j i
    cases j using Fin.addCases <;> simp
  rw [h, isUnimodularList_ofFn_col_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ submatrix_mem_unimodularFrames h (Equiv.injective _)⟩
  simpa using submatrix_mem_unimodularFrames h (finSumFinEquiv (m := p) (n := q)).injective

omit [DecidableEq n] in
/-- Row frames are the column frames over the opposite ring: a matrix over `Rᵐᵒᵖ` is a unimodular
frame exactly when the transposed matrix over `R` has a right inverse. -/
theorem mem_unimodularFrames_mulOpposite_iff {A : Matrix n k Rᵐᵒᵖ} :
    A ∈ unimodularFrames Rᵐᵒᵖ n k ↔ ∃ B : Matrix n k R, (A.map MulOpposite.unop)ᵀ * B = 1 := by
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨Bᵀ.map MulOpposite.unop, ?_⟩, fun ⟨B, hB⟩ ↦
    ⟨Bᵀ.map MulOpposite.op, ?_⟩⟩
  · rw [← transpose_map, ← transpose_mul_map_unop, hB]
    simp
  · have h := transpose_mul_map_op (A.map MulOpposite.unop)ᵀ B
    rw [hB] at h
    simpa [Function.comp_def] using h.symm

end Ring

/-- Over a field, a matrix is a unimodular frame exactly when its linear map is injective. -/
theorem mem_unimodularFrames_iff_injective_mulVecLin
    {K n r : Type*} [Field K] [Fintype n] [Fintype r] [DecidableEq r]
    {A : Matrix n r K} :
    A ∈ unimodularFrames K n r ↔ Function.Injective A.mulVecLin := by
  classical
  constructor
  · rintro ⟨B, hB⟩
    have hcomp : B.mulVecLin.comp A.mulVecLin = LinearMap.id := by
      rw [← Matrix.mulVecLin_mul, hB, Matrix.mulVecLin_one]
    have hleft : Function.LeftInverse B.mulVecLin A.mulVecLin :=
      fun v ↦ LinearMap.congr_fun hcomp v
    exact hleft.injective
  · intro hA
    exact Matrix.exists_mul_eq_one_of_linearIndependent_col (Matrix.mulVec_injective_iff.mp hA)

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {k : Type*} [DecidableEq k]

/-- Frames are stable under the action of the general linear group. -/
theorem smul_mem_unimodularFrames (g : GL n R) {A : Matrix n k R}
    (hA : A ∈ unimodularFrames R n k) : g • A ∈ unimodularFrames R n k :=
  mul_mem_unimodularFrames g hA

/-- `GL n R` acts on the unimodular `k`-frames of `Rⁿ` by left multiplication. -/
instance : MulAction (GL n R) (unimodularFrames R n k) where
  smul g A := ⟨g • (A : Matrix n k R), smul_mem_unimodularFrames g A.property⟩
  one_smul A := Subtype.ext (one_smul _ (A : Matrix n k R))
  mul_smul g h A := Subtype.ext (mul_smul g h (A : Matrix n k R))

@[simp]
theorem coe_smul_unimodularFrames (g : GL n R) (A : unimodularFrames R n k) :
    ((g • A : unimodularFrames R n k) : Matrix n k R) = g • (A : Matrix n k R) :=
  (rfl)

omit [DecidableEq n] in
/-- A frame with a single column is a unimodular vector: an `n × 1` matrix has a left inverse if
and only if its entries generate the unit ideal, which `TauCeti.Module.isUnimodular_pi_iff`
identifies with unimodularity of its column. -/
theorem mem_unimodularFrames_iff_isUnimodular [Unique k] {A : Matrix n k R} :
    A ∈ unimodularFrames R n k ↔ Module.IsUnimodular R fun i ↦ A i default := by
  rw [TauCeti.Module.isUnimodular_pi_iff]
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨fun i ↦ B default i, ?_⟩, fun ⟨b, hb⟩ ↦
    ⟨Matrix.of fun _ j ↦ b j, Matrix.ext fun i j ↦ ?_⟩⟩
  · simpa [Matrix.mul_apply, mul_comm] using congrFun₂ hB default default
  · rw [Subsingleton.elim i default, Subsingleton.elim j default, one_apply_eq, ← hb]
    simp [Matrix.mul_apply, mul_comm]

variable (R n) in
/-- The `i`-th face of a `(p + 1)`-frame: the `p`-frame obtained by deleting its `i`-th column.
It is equivariant for `GL n R`, which acts on frames by left multiplication. -/
def frameFace {p : ℕ} (i : Fin (p + 1)) :
    unimodularFrames R n (Fin (p + 1)) →[GL n R] unimodularFrames R n (Fin p) where
  toFun A := ⟨(A : Matrix n (Fin (p + 1)) R).submatrix id i.succAbove,
    submatrix_mem_unimodularFrames A.property Fin.succAbove_right_injective⟩
  map_smul' g A := Subtype.ext <| by
    simp only [coe_smul_unimodularFrames, GeneralLinearGroup.smul_def, id_eq]
    rw [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]

@[simp]
theorem coe_frameFace_apply {p : ℕ} (i : Fin (p + 1)) (A : unimodularFrames R n (Fin (p + 1))) :
    (frameFace R n i A : Matrix n (Fin p) R) =
      (A : Matrix n (Fin (p + 1)) R).submatrix id i.succAbove :=
  (rfl)

/-- The semi-simplicial identities: for `i ≤ j`, deleting the column `j + 1` and then the
column `i` is the same as deleting the column `i` and then the column `j`. -/
theorem frameFace_comp_frameFace {p : ℕ} {i j : Fin (p + 1)} (hij : i ≤ j)
    (A : unimodularFrames R n (Fin (p + 2))) :
    frameFace R n i (frameFace R n j.succ A) = frameFace R n j (frameFace R n i.castSucc A) := by
  refine Subtype.ext <| Matrix.ext fun r c ↦ ?_
  have h := congrFun (Fin.removeNth_removeNth_eq_swap (fun c ↦ (A : Matrix _ _ R) r c) i j.succ) c
  rw [Fin.predAbove_succ_of_le _ _ hij, Fin.succAbove_succ_of_le _ _ hij] at h
  simpa [Fin.removeNth] using h

end TauCeti
