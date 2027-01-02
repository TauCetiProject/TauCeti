/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block
-- `TauCeti.unitDiagonalMatrixOfEntries` is a source of block unitriangular matrices.
public import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Data.Matrix.Mul
import TauCeti.Order.Fin.Basic

/-!
# Block `LDU` factorization

Let `M` be a square matrix over a commutative ring whose indices are ranked by a map `b` into a
linear order, so that the indices fall into consecutive blocks `{i | b i = c}`. A *block `LDU`
factorization* of `M` is an equation `M = L * D * U` in which `L` is block lower unitriangular,
`D` is block diagonal and `U` is block upper unitriangular for `b`. When `b` is injective the blocks
are single indices and this is the usual `LDU` factorization.

The *leading blocks* of `M` are its square blocks on the initial segments `{j | b j ≤ b i}`, and
their determinants are the *leading block minors*. This file proves that `M` has a block `LDU`
factorization with invertible middle factor exactly when every leading block minor is a unit, and
that this factorization is then unique. The leading blocks of `L * D * U` are the products of the
leading blocks of the factors, so its leading block minors are those of `D`; this is the
direction from a factorization to the minors. Conversely, if the leading blocks on the strict
initial segments `{j | b j < b i}` have unit determinants, row reduction by a block lower
unitriangular matrix makes `M` block upper triangular, the same reduction applied to the columns
makes it block lower triangular, and what is left in the middle is block diagonal. Uniqueness holds
because a matrix that is at once block lower triangular with identity diagonal blocks after a
block diagonal factor, and block upper triangular, is that block diagonal factor.

On points this describes the *big cell* of `GLₙ` attached to the ranking: the matrices whose
leading block minors are invertible are exactly the products of a block lower unitriangular, an
invertible block diagonal and a block upper unitriangular matrix, and the three factors are
unique. Ring homomorphisms preserve all three shapes (`Matrix.BlockUnitriangular.map` and
`Matrix.BlockTriangular.map`), so by uniqueness the factorization commutes with any change of the
coefficient ring. The leading blocks of a product `L * g * U` with `L` block lower triangular and
`U` block upper triangular are the products of the leading blocks of the three factors
(`Matrix.BlockTriangular.toSquareBlockProp_mul_of_toDual` and
`Matrix.BlockTriangular.toSquareBlockProp_mul`, in `TauCeti.LinearAlgebra.Matrix.Block`), which is
how membership in the big cell is read off a Bruhat normal form.

## Main definitions

* `Matrix.BlockUnitriangular`: block triangular with identity diagonal blocks, characterized by
  `Matrix.blockUnitriangular_iff`, and for a linear order of the blocks by
  `Matrix.blockUnitriangular_iff_forall_le`. For a strictly increasing ranking it means upper
  unitriangular (`Matrix.blockUnitriangular_iff_isUpperUnitriangular`). A transvection is block
  unitriangular exactly when its off-diagonal entry lies above the diagonal blocks or is zero
  (`Matrix.blockUnitriangular_transvection_iff`).
* `Matrix.IsInCornerBlock`: matrices supported on the `(s, t)` block of a labelling `ε`, stable
  under block-diagonal multiplication (`Matrix.IsInCornerBlock.mul_mul`).

## Main results

* `Matrix.BlockUnitriangular.det_eq_one`, `Matrix.BlockUnitriangular.principalMinor_eq_one`,
  `Matrix.BlockUnitriangular.mul` and `Matrix.BlockUnitriangular.inv`: block unitriangular matrices
  have determinant one, all their principal minors are one, and they are closed under products and
  inverses.
* `TauCeti.blockUnitriangular_unitDiagonalMatrixOfEntries`: the unit diagonal matrix with
  prescribed entries above the diagonal blocks is block unitriangular.
* `Matrix.submatrix_mul_of_apply_eq_one_apply`: if the columns `f b` of `A` agree with the
  identity matrix outside the rows `f a` with `a < b`, the columns `f` of `B * A` only involve the
  block of `A` on `f`.
* `Matrix.BlockUnitriangular.mul_apply_of_covBy`: one step above the diagonal blocks, a product
  of block unitriangular matrices has the sum of the entries of its factors.
* `Matrix.mul_eq_of_blockUnitriangular_toDual`: a block diagonal matrix multiplied on the left by
  a block lower unitriangular matrix is unchanged once the product is block upper triangular.
* `Matrix.det_toSquareBlockProp_blockLDU`: the leading block minors of `L * D * U` are those of
  `D`.
* `Matrix.IsHermitian.exists_blockLDU`: a Hermitian matrix whose leading block minors are units
  admits a symmetric block `LDU` factorization `G = Uᴴ * D * U` with `D` Hermitian block diagonal
  and `U` block upper unitriangular.
* `Matrix.det_submatrix_castLE_mul_mul`: for `Fin n`-indexed matrices, the leading principal
  minors of `L * M * U` are those of `M` for lower unitriangular `L` and upper unitriangular `U`.
  More generally `L` does not affect the minors on the first rows
  (`Matrix.BlockUnitriangular.det_submatrix_castLE_mul_left`), and `U` does not affect the minors on
  the first columns (`Matrix.BlockUnitriangular.det_submatrix_castLE_mul_right`).
* `Matrix.exists_blockUnitriangular_mul_blockTriangular`: block row reduction.
* `Matrix.exists_blockLDU`: a block `LDU` factorization exists when the leading blocks on the
  strict initial segments have unit determinants.
* `Matrix.eq_of_blockLDU_eq`: uniqueness of the factorization with invertible middle factor.
* `Matrix.IsInCornerBlock.blockUnitriangular_of_sub_one`,
  `Matrix.IsInCornerBlock.det_eq_one_of_sub_one`: if `x - 1` lies in one corner block, `x` is block
  unitriangular for every ranking putting `s` before `t`, and `x.det = 1` when `s ≠ t`.
* `Matrix.exists_blockLDU_iff`: a block `LDU` factorization with invertible middle factor exists
  exactly when all leading block minors are units.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, §3.5.
* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 5, Theorem 7.
* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, AMS (2003), Part II,
  Chapter 1.

## Provenance

`Matrix.IsInCornerBlock`, `Matrix.IsInCornerBlock.mul_mul` and
`Matrix.IsInCornerBlock.blockUnitriangular_of_sub_one` are adapted from `New.IsInCornerBlock`,
`IsInCornerBlock.mul_mul` and `IsInCornerBlock.isBorelMatrix_and_diagChar_eq_one` in
`src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean` of grh-lean
(https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `ℂ` and `ℤˣ` to arbitrary rings and
labellings and stated through `Matrix.BlockUnitriangular`.
-/

public section

open OrderDual

namespace Matrix

variable {m R α : Type*} [DecidableEq m]

section Defs

variable [Zero R] [One R] [LT α] {M : Matrix m m R} {b : m → α}

/-- A square matrix is *block unitriangular* for a ranking `b` of its indices when it is block
triangular for `b` (`Matrix.BlockTriangular`) and each of its diagonal blocks is the identity: its
entry at `(i, j)` is that of the identity matrix whenever `b i = b j`. Ranking by `toDual ∘ b`
instead of `b` gives the block lower unitriangular matrices. -/
def BlockUnitriangular (M : Matrix m m R) (b : m → α) : Prop :=
  M.BlockTriangular b ∧ ∀ ⦃i j⦄, b i = b j → M i j = (1 : Matrix m m R) i j

/-- A matrix is block unitriangular exactly when it is block triangular and agrees with the
identity matrix on its diagonal blocks. -/
theorem blockUnitriangular_iff : M.BlockUnitriangular b ↔
    M.BlockTriangular b ∧ ∀ ⦃i j⦄, b i = b j → M i j = (1 : Matrix m m R) i j :=
  Iff.rfl

/-- Injective coefficient maps preserving zero and one reflect block unitriangularity. -/
theorem blockUnitriangular_map_iff {S F : Type*} [Zero S] [One S] [FunLike F R S]
    [ZeroHomClass F R S] [OneHomClass F R S] (f : F) (hf : Function.Injective f) :
    (M.map f).BlockUnitriangular b ↔ M.BlockUnitriangular b := by
  simp only [blockUnitriangular_iff, BlockTriangular, map_apply,
    ← Matrix.map_one f (map_zero _) (map_one _), map_eq_zero_iff f hf, hf.eq_iff]

theorem BlockUnitriangular.blockTriangular (h : M.BlockUnitriangular b) : M.BlockTriangular b :=
  h.1

theorem BlockUnitriangular.apply_of_eq (h : M.BlockUnitriangular b) {i j : m} (hij : b i = b j) :
    M i j = (1 : Matrix m m R) i j :=
  h.2 hij

/-- Each diagonal block of a block unitriangular matrix is the identity matrix. -/
theorem BlockUnitriangular.toSquareBlock_eq_one (h : M.BlockUnitriangular b) (a : α) :
    M.toSquareBlock b a = 1 := by
  rw [← Matrix.toSquareBlock_one b a]
  exact Matrix.ext fun i j ↦ h.apply_of_eq (i.property.trans j.property.symm)

@[simp]
theorem blockUnitriangular_one {α : Type*} [Preorder α] {b : m → α} :
    (1 : Matrix m m R).BlockUnitriangular b :=
  ⟨blockTriangular_one, fun _ _ _ => rfl⟩

/-- A matrix is block unitriangular if its entries agree with the identity whenever the row's
block does not strictly precede the column's block. -/
theorem blockUnitriangular_of_apply_eq_one_apply_of_not_lt {α : Type*} [Preorder α]
    {b : m → α} (h : ∀ r s, ¬ b r < b s → M r s = (1 : Matrix m m R) r s) :
    M.BlockUnitriangular b := by
  refine ⟨fun r s hsr => ?_, fun r s hrs => h r s (by rw [hrs]; exact lt_irrefl _)⟩
  rw [h r s (not_lt_of_gt hsr), one_apply_ne]
  exact fun hrs => (ne_of_lt hsr) (congrArg b hrs.symm)

/-- A matrix `1 + t Eₚq` whose off-diagonal entry lies in a block column strictly later than its
block row is block unitriangular. -/
theorem blockUnitriangular_one_add_single {S : Type*} [NonAssocSemiring S] {α : Type*} [Preorder α]
    {b : m → α} {p q : m} (hpq : b p < b q) (t : S) : (1 + single p q t).BlockUnitriangular b :=
  blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun r s hrs ↦ by
    rw [Matrix.add_apply, single_apply_of_ne (h := by rintro ⟨rfl, rfl⟩; exact hrs hpq), add_zero]

/-- For a linear order of the blocks, a matrix is block unitriangular exactly when it agrees with
the identity matrix at every entry whose column block does not come after its row block. -/
theorem blockUnitriangular_iff_forall_le {α : Type*} [LinearOrder α] {b : m → α} :
    M.BlockUnitriangular b ↔ ∀ i j, b j ≤ b i → M i j = (1 : Matrix m m R) i j := by
  refine ⟨fun h i j hji => ?_, fun h => blockUnitriangular_of_apply_eq_one_apply_of_not_lt
    fun r s hrs => h r s (not_lt.mp hrs)⟩
  rcases hji.lt_or_eq with hlt | heq
  · rw [h.1 hlt, one_apply_ne fun hij => hlt.ne (congrArg b hij.symm)]
  · exact h.2 heq.symm

/-- For a strictly increasing ranking of linearly ordered indices the blocks have size one, and a
matrix is block unitriangular exactly when it is upper unitriangular. -/
theorem blockUnitriangular_iff_isUpperUnitriangular {ι α : Type*} [LinearOrder ι] [Preorder α]
    {b : ι → α} (hb : StrictMono b) {M : Matrix ι ι R} :
    M.BlockUnitriangular b ↔ M.IsUpperUnitriangular := by
  rw [blockUnitriangular_iff, isUpperUnitriangular_iff]
  refine and_congr ⟨fun hM i j hij ↦ hM (hb hij), fun hM i j hij ↦ hM (hb.lt_iff_lt.mp hij)⟩
    ⟨fun hM i ↦ (hM rfl).trans (one_apply_eq i), fun hM i j hij ↦ ?_⟩
  obtain rfl := hb.injective hij
  rw [hM, one_apply_eq]

/-- For a linear order of the blocks, a transvection is block unitriangular exactly when its
off-diagonal entry lies in a block column strictly later than its block row or is zero. -/
@[simp]
theorem blockUnitriangular_transvection_iff {S : Type*} [CommRing S] {α : Type*} [LinearOrder α]
    {b : m → α} {p q : m} {t : S} :
    (transvection p q t).BlockUnitriangular b ↔ b p < b q ∨ t = 0 := by
  refine ⟨fun ht ↦ or_iff_not_imp_left.2 fun hpq ↦ ?_, ?_⟩
  · simpa [transvection] using blockUnitriangular_iff_forall_le.1 ht p q (not_lt.1 hpq)
  · rintro (hpq | rfl)
    · exact blockUnitriangular_one_add_single hpq t
    · simp

/-- Restricting a block unitriangular matrix along an injective map of indices keeps it block
unitriangular for the restricted ranking. -/
theorem BlockUnitriangular.submatrix {n : Type*} [DecidableEq n] (h : M.BlockUnitriangular b)
    {f : n → m} (hf : Function.Injective f) : (M.submatrix f f).BlockUnitriangular (b ∘ f) :=
  ⟨h.1.submatrix, fun i j hij => by
    rw [submatrix_apply, h.2 hij, ← submatrix_one f hf, submatrix_apply]⟩

/-- Restricting an upper unitriangular `(n + 1) × (n + 1)` matrix along `Fin.castSucc` keeps it
upper unitriangular for the `ℕ`-valued ranking `Fin.val`. -/
theorem BlockUnitriangular.submatrix_castSucc {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (h : M.BlockUnitriangular id) :
    (M.submatrix Fin.castSucc Fin.castSucc).BlockUnitriangular fun a ↦ (a : ℕ) :=
  let h' := h.submatrix (Fin.castSucc_injective n)
  blockUnitriangular_iff.2
    ⟨fun _ _ hij ↦ h'.blockTriangular (Fin.castSucc_lt_castSucc_iff.2 hij),
      fun _ _ hij ↦ h'.apply_of_eq (congrArg _ (Fin.ext hij))⟩

/-- Let `f` pick out some indices, ordered by a linear order on its domain. If each column `f b` of
`A` agrees with the identity matrix outside the rows `f a` with `a < b`, then the block of `A` on
the rows and columns `f` is unitriangular. -/
theorem blockUnitriangular_submatrix_of_apply_eq_one_apply {ι : Type*} [LinearOrder ι]
    (A : Matrix m m R) {f : ι → m} (hf : Function.Injective f)
    (hA : ∀ k b, (∀ a, f a = k → b ≤ a) → A k (f b) = (1 : Matrix m m R) k (f b)) :
    (A.submatrix f f).BlockUnitriangular id :=
  blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun a b hab => by
    have hba : b ≤ a := not_lt.mp hab
    rw [submatrix_apply, hA (f a) b fun a' h => hba.trans (hf h).ge, ← submatrix_one f hf,
      submatrix_apply]

/-- A square block of a block unitriangular matrix is block unitriangular for the restricted
ranking. -/
theorem BlockUnitriangular.toSquareBlockProp (h : M.BlockUnitriangular b) (p : m → Prop) :
    (M.toBlock p p).BlockUnitriangular (b ∘ Subtype.val) :=
  h.submatrix Subtype.val_injective

/-- Applying a map of coefficients that preserves `0` and `1`, such as a ring homomorphism,
entrywise keeps a matrix block unitriangular. -/
theorem BlockUnitriangular.map {S F : Type*} [Zero S] [One S] [FunLike F R S] [ZeroHomClass F R S]
    [OneHomClass F R S] (f : F) (h : M.BlockUnitriangular b) : (M.map f).BlockUnitriangular b :=
  ⟨h.1.map f, fun i j hij => by
    rw [map_apply, h.2 hij, ← Matrix.map_one f (map_zero f) (map_one f), map_apply]⟩

/-- The transpose of a block unitriangular matrix is block unitriangular for the reversed
ranking: transposition exchanges block upper and block lower unitriangular matrices. -/
@[simp]
theorem blockUnitriangular_transpose_iff :
    Mᵀ.BlockUnitriangular (toDual ∘ b) ↔ M.BlockUnitriangular b := by
  refine ⟨fun h => ⟨fun i j hij => h.1 (i := j) (j := i) (toDual_lt_toDual.mpr hij),
    fun i j hij => ?_⟩, fun h => ⟨fun i j hij => h.1 (i := j) (j := i) (toDual_lt_toDual.mp hij),
    fun i j hij => ?_⟩⟩
  · have hji := h.2 (i := j) (j := i) (congrArg toDual hij.symm)
    rw [transpose_apply] at hji
    rw [hji]
    exact congrFun (congrFun (transpose_one : (1 : Matrix m m R)ᵀ = 1) i) j
  · rw [transpose_apply, h.2 (toDual_inj.mp hij).symm]
    exact congrFun (congrFun (transpose_one : (1 : Matrix m m R)ᵀ = 1) i) j

end Defs

section Star

variable [NonAssocSemiring R] [StarRing R] [LT α] {M : Matrix m m R} {b : m → α}

/-- The conjugate transpose of a block unitriangular matrix is block unitriangular for the
reversed ranking: conjugate transposition exchanges block upper and block lower unitriangular
matrices. -/
theorem BlockUnitriangular.conjTranspose (h : M.BlockUnitriangular b) :
    Mᴴ.BlockUnitriangular (toDual ∘ b) := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · rw [conjTranspose_apply, h.blockTriangular (toDual_lt_toDual.mp hij), star_zero]
  · rw [conjTranspose_apply, h.apply_of_eq (toDual_inj.mp hij).symm]
    by_cases hji : j = i
    · rw [hji, one_apply_eq, star_one]
    · rw [one_apply_ne hji, one_apply_ne (Ne.symm hji), star_zero]

end Star

section Mul

variable [Fintype m] [NonAssocSemiring R] [LinearOrder α] {A B : Matrix m m R} {b : m → α}

/-- Let `f` pick out some indices, ordered by a linear order on its domain. If each column `f b` of
`A` agrees with the identity matrix outside the rows `f a` with `a < b`, then the columns `f` of a
product `B * A` are computed through the block of `A` on the rows and columns `f`. -/
theorem submatrix_mul_of_apply_eq_one_apply {l n ι : Type*} [Fintype ι] [LinearOrder ι]
    (B : Matrix l m R) (A : Matrix m m R) (g : n → l) {f : ι → m} (hf : Function.Injective f)
    (hA : ∀ k b, (∀ a, f a = k → b ≤ a) → A k (f b) = (1 : Matrix m m R) k (f b)) :
    (B * A).submatrix g f = B.submatrix g f * A.submatrix f f :=
  -- The column `f b` of `A` vanishes outside the range of `f`.
  submatrix_mul_of_injective_right B A g f f hf fun k b hk ↦ by_contra fun hk' ↦ hk <|
    (hA k b fun a h ↦ (hk' ⟨a, h⟩).elim).trans (one_apply_ne fun h ↦ hk' ⟨b, h.symm⟩)

/-- On a diagonal block, multiplying a block triangular matrix on the left by a block
unitriangular one leaves its entries unchanged. -/
theorem BlockUnitriangular.mul_apply_of_eq (hA : A.BlockUnitriangular b)
    (hB : B.BlockTriangular b) {i j : m} (hij : b i = b j) : (A * B) i j = B i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hA.2 rfl, one_apply_eq, one_mul]
  · intro k _ hki
    by_cases hk : b k < b i
    · rw [hA.1 hk, zero_mul]
    by_cases hk' : b j < b k
    · rw [hB hk', mul_zero]
    have hki' : b i = b k :=
      le_antisymm (not_lt.mp hk) ((not_lt.mp hk').trans hij.ge)
    rw [hA.2 hki', one_apply_ne (Ne.symm hki), zero_mul]
  · simp

/-- Block unitriangular matrices are closed under multiplication. -/
theorem BlockUnitriangular.mul (hA : A.BlockUnitriangular b) (hB : B.BlockUnitriangular b) :
    (A * B).BlockUnitriangular b :=
  ⟨hA.1.mul hB.1, fun _ _ hij => (hA.mul_apply_of_eq hB.1 hij).trans (hB.2 hij)⟩

/-- One step above the diagonal blocks, the entries of a product of block unitriangular matrices
are the sums of the entries of the factors: such an entry only meets the identity diagonal blocks
of the two factors. -/
theorem BlockUnitriangular.mul_apply_of_covBy (hA : A.BlockUnitriangular b)
    (hB : B.BlockUnitriangular b) {i j : m} (hij : b i ⋖ b j) :
    (A * B) i j = A i j + B i j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add i j fun h => hij.ne (congrArg b h)]
  · simp [hA.apply_of_eq rfl, hB.apply_of_eq rfl, add_comm]
  · rintro k ⟨hki, hkj⟩
    rcases lt_trichotomy (b k) (b i) with hk | hk | hk
    · rw [hA.1 hk, zero_mul]
    · rw [hA.2 hk.symm, one_apply_ne (Ne.symm hki), zero_mul]
    · rcases (not_lt.mp (hij.2 hk)).lt_or_eq with hjk | hjk
      · rw [hB.1 hjk, mul_zero]
      · rw [hB.2 hjk.symm, one_apply_ne hkj, mul_zero]

/-- A block diagonal matrix `D`, multiplied on the left by a block lower unitriangular matrix, is
unchanged as soon as the product is block upper triangular. -/
theorem mul_eq_of_blockUnitriangular_toDual {Z D : Matrix m m R}
    (hZ : Z.BlockUnitriangular (toDual ∘ b)) (hD : D.BlockTriangular b)
    (hD' : D.BlockTriangular (toDual ∘ b)) (hZD : (Z * D).BlockTriangular b) : Z * D = D := by
  ext i j
  rcases lt_trichotomy (b i) (b j) with hij | hij | hij
  · rw [(hZ.1.mul hD') (toDual_lt_toDual.mpr hij), hD' (toDual_lt_toDual.mpr hij)]
  · exact hZ.mul_apply_of_eq hD' (congrArg toDual hij)
  · rw [hZD hij, hD hij]

end Mul

section CommRing

variable [Fintype m] [CommRing R] [LinearOrder α] {M : Matrix m m R} {b : m → α}

/-- A block unitriangular matrix has determinant one. -/
theorem BlockUnitriangular.det_eq_one (h : M.BlockUnitriangular b) : M.det = 1 := by
  rw [h.1.det]
  exact Finset.prod_eq_one fun a _ ↦ by rw [h.toSquareBlock_eq_one a, det_one]

omit [Fintype m] in
/-- Every principal minor of a block unitriangular matrix is `1`. -/
theorem BlockUnitriangular.principalMinor_eq_one (h : M.BlockUnitriangular b) (s : Finset m) :
    M.principalMinor s = 1 := by
  rw [principalMinor_def, ← (h.toSquareBlockProp (· ∈ s)).det_eq_one,
    toSquareBlockProp_eq_submatrix]

theorem BlockUnitriangular.isUnit_det (h : M.BlockUnitriangular b) : IsUnit M.det :=
  h.det_eq_one ▸ isUnit_one

/-- The inverse of a block unitriangular matrix is block unitriangular. -/
theorem BlockUnitriangular.inv (h : M.BlockUnitriangular b) : M⁻¹.BlockUnitriangular b := by
  let := M.invertibleOfIsUnitDet h.isUnit_det
  have hinv : M⁻¹.BlockTriangular b := blockTriangular_inv_of_blockTriangular h.1
  refine ⟨hinv, fun i j hij => ?_⟩
  rw [← h.mul_apply_of_eq hinv hij, mul_nonsing_inv M h.isUnit_det]

/-! ### Row reduction and existence -/

/-- The multipliers of block row reduction: row `i` holds, on the columns of rank below `b i`, the
coefficients expressing minus row `i` of `M` on those columns through the rows of rank below
`b i`, and vanishes elsewhere. -/
private noncomputable def rowMultiplier (b : m → α) (M : Matrix m m R) : Matrix m m R :=
  of fun i k => if h : b k < b i then
    -((fun j : {j // b j < b i} => M i j) ᵥ*
      (M.toBlock (fun j => b j < b i) (fun j => b j < b i))⁻¹) ⟨k, h⟩
    else 0

private theorem rowMultiplier_apply_of_lt (M : Matrix m m R) {i k : m} (h : b k < b i) :
    rowMultiplier b M i k =
      -((fun j : {j // b j < b i} => M i j) ᵥ*
        (M.toBlock (fun j => b j < b i) (fun j => b j < b i))⁻¹) ⟨k, h⟩ := by
  rw [rowMultiplier, of_apply, dite_eq_left h]

private theorem rowMultiplier_apply_of_not_lt (M : Matrix m m R) {i k : m} (h : ¬b k < b i) :
    rowMultiplier b M i k = 0 := by
  rw [rowMultiplier, of_apply, dite_eq_right h]

private theorem blockUnitriangular_one_add_rowMultiplier (M : Matrix m m R) :
    (1 + rowMultiplier b M).BlockUnitriangular (toDual ∘ b) := by
  refine ⟨fun i k hik => ?_, fun i k hik => ?_⟩
  · have hik' : b i < b k := toDual_lt_toDual.mp hik
    rw [Matrix.add_apply, rowMultiplier_apply_of_not_lt M hik'.not_gt, add_zero,
      one_apply_ne fun h => hik'.ne (congrArg b h)]
  · rw [Matrix.add_apply, rowMultiplier_apply_of_not_lt M (toDual_inj.mp hik).symm.not_lt, add_zero]

private theorem blockTriangular_one_add_rowMultiplier_mul (M : Matrix m m R)
    (hM : ∀ i, IsUnit (M.toBlock (fun j => b j < b i) (fun j => b j < b i)).det) :
    ((1 + rowMultiplier b M) * M).BlockTriangular b := by
  intro i j hij
  -- On the columns of rank below `b i`, the multipliers of row `i` combine the rows of the
  -- leading block `N` into minus row `i` of `M`.
  have hx : (-((fun k : {k // b k < b i} => M i k) ᵥ*
      (M.toBlock (fun k => b k < b i) (fun k => b k < b i))⁻¹)) ᵥ*
        M.toBlock (fun k => b k < b i) (fun k => b k < b i) =
      -fun k : {k // b k < b i} => M i k := by
    rw [neg_vecMul, vecMul_vecMul, nonsing_inv_mul _ (hM i), vecMul_one]
  have hN : ∀ k : {k // b k < b i},
      (M.toBlock (fun k => b k < b i) (fun k => b k < b i)) k ⟨j, hij⟩ = M k j := fun _ => rfl
  have hsum := congrFun hx ⟨j, hij⟩
  rw [vecMul, dotProduct, Pi.neg_apply] at hsum
  simp only [hN, Pi.neg_apply] at hsum
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype fun k => b k < b i,
    Fintype.sum_eq_zero (fun k : {k // ¬b k < b i} => rowMultiplier b M i k * M k j) fun k => by
      rw [rowMultiplier_apply_of_not_lt M k.property, zero_mul], add_zero,
    Finset.sum_congr rfl fun (k : {k // b k < b i}) _ => by
      rw [rowMultiplier_apply_of_lt M k.property, Subtype.coe_eta], hsum, add_neg_cancel]

/-- **Block row reduction.** If, for every index `i`, the leading block of `M` on the indices of
rank strictly below `b i` has a unit determinant, then some block lower unitriangular matrix `P`
makes `P * M` block upper triangular. -/
theorem exists_blockUnitriangular_mul_blockTriangular (M : Matrix m m R)
    (hM : ∀ i, IsUnit (M.toBlock (fun j => b j < b i) (fun j => b j < b i)).det) :
    ∃ P : Matrix m m R, P.BlockUnitriangular (toDual ∘ b) ∧ (P * M).BlockTriangular b :=
  ⟨1 + rowMultiplier b M, blockUnitriangular_one_add_rowMultiplier M,
    blockTriangular_one_add_rowMultiplier_mul M hM⟩

/-- **Existence of a block `LDU` factorization.** If, for every index `i`, the leading block of `M`
on the indices of rank strictly below `b i` has a unit determinant, then `M = L * D * U` with `L`
block lower unitriangular, `D` block diagonal and `U` block upper unitriangular for `b`. -/
theorem exists_blockLDU (M : Matrix m m R)
    (hM : ∀ i, IsUnit (M.toBlock (fun j => b j < b i) (fun j => b j < b i)).det) :
    ∃ L D U : Matrix m m R, L.BlockUnitriangular (toDual ∘ b) ∧ D.BlockTriangular b ∧
      D.BlockTriangular (toDual ∘ b) ∧ U.BlockUnitriangular b ∧ M = L * D * U := by
  obtain ⟨P, hP, hPM⟩ := exists_blockUnitriangular_mul_blockTriangular M hM
  obtain ⟨Q, hQ, hQM⟩ := exists_blockUnitriangular_mul_blockTriangular Mᵀ fun i => by
    -- A square block of `Mᵀ` is the transpose of the corresponding square block of `M`.
    have hblock : (Mᵀ.toBlock (fun j => b j < b i) (fun j => b j < b i)) =
        (M.toBlock (fun j => b j < b i) (fun j => b j < b i))ᵀ := by
      ext
      simp only [toBlock_apply, transpose_apply]
    rw [hblock, det_transpose]
    exact hM i
  have hQt : Qᵀ.BlockUnitriangular b :=
    blockUnitriangular_transpose_iff.mp (by rwa [transpose_transpose])
  refine ⟨P⁻¹, P * M * Qᵀ, Qᵀ⁻¹, hP.inv, hPM.mul hQt.1, ?_, hQt.inv, ?_⟩
  · have hMQ : (M * Qᵀ).BlockTriangular (toDual ∘ b) := by
      simpa only [transpose_mul, transpose_transpose] using hQM.transpose
    rw [Matrix.mul_assoc]
    exact hP.1.mul hMQ
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul P hP.isUnit_det, Matrix.one_mul,
      mul_nonsing_inv_cancel_right _ _ hQt.isUnit_det]

/-! ### Uniqueness -/

/-- **Uniqueness of the block `LDU` factorization.** Two block `LDU` factorizations of the same
matrix with invertible middle factor coincide. -/
theorem eq_of_blockLDU_eq {L D U L' D' U' : Matrix m m R}
    (hL : L.BlockUnitriangular (toDual ∘ b)) (hD : D.BlockTriangular b)
    (hD₁ : D.BlockTriangular (toDual ∘ b)) (hU : U.BlockUnitriangular b)
    (hL' : L'.BlockUnitriangular (toDual ∘ b)) (hD' : D'.BlockTriangular b)
    (hD'₁ : D'.BlockTriangular (toDual ∘ b)) (hU' : U'.BlockUnitriangular b)
    (hDdet : IsUnit D.det) (h : L * D * U = L' * D' * U') : L = L' ∧ D = D' ∧ U = U' := by
  have hLL : (L'⁻¹ * L).BlockUnitriangular (toDual ∘ b) := hL'.inv.mul hL
  have hUU : (U' * U⁻¹).BlockUnitriangular b := hU'.mul hU.inv
  -- Both sides of `L'⁻¹ * L * D = D' * (U' * U⁻¹)` are block upper and block lower triangular.
  have hY : L'⁻¹ * L * D = D' * (U' * U⁻¹) := by
    calc L'⁻¹ * L * D = L'⁻¹ * (L * D * U) * U⁻¹ := by
          rw [Matrix.mul_assoc L'⁻¹ (L * D * U), mul_nonsing_inv_cancel_right U _ hU.isUnit_det,
            Matrix.mul_assoc]
      _ = D' * (U' * U⁻¹) := by
          rw [h, Matrix.mul_assoc L' D' U', nonsing_inv_mul_cancel_left L' _ hL'.isUnit_det,
            Matrix.mul_assoc]
  have hupper : (L'⁻¹ * L * D).BlockTriangular b := hY ▸ hD'.mul hUU.1
  have hlower : (D' * (U' * U⁻¹)).BlockTriangular (toDual ∘ b) := hY ▸ hLL.1.mul hD₁
  have hYD : L'⁻¹ * L * D = D := mul_eq_of_blockUnitriangular_toDual hLL hD hD₁ hupper
  -- Transposing reduces the right-hand side to the same statement.
  have hYD' : D' * (U' * U⁻¹) = D' := by
    have := mul_eq_of_blockUnitriangular_toDual (Z := (U' * U⁻¹)ᵀ) (D := D'ᵀ)
      (blockUnitriangular_transpose_iff.mpr hUU)
      (fun i j hij => hD'₁ (i := j) (j := i) (toDual_lt_toDual.mpr hij)) hD'.transpose
      (by
        rw [← transpose_mul]
        exact fun i j hij => hlower (i := j) (j := i) (toDual_lt_toDual.mpr hij))
    simpa only [← transpose_mul, transpose_inj] using this
  have hDD : D = D' := hYD.symm.trans (hY.trans hYD')
  subst hDD
  refine ⟨?_, rfl, ?_⟩
  · have h1 : L'⁻¹ * L = 1 := by
      rw [← mul_nonsing_inv_cancel_right D (L'⁻¹ * L) hDdet, hYD, mul_nonsing_inv D hDdet]
    rw [← mul_nonsing_inv_cancel_left L' L hL'.isUnit_det, h1, Matrix.mul_one]
  · have h1 : U' * U⁻¹ = 1 := by
      rw [← nonsing_inv_mul_cancel_left D (U' * U⁻¹) hDdet, hYD', nonsing_inv_mul D hDdet]
    rw [← nonsing_inv_mul_cancel_right U U' hU.isUnit_det, h1, Matrix.one_mul]

/-! ### Leading block minors -/

/-- **Leading block minors of a block `LDU` product.** On a set of indices that is down-closed for
`b`, the square block of `L * D * U` has the same determinant as that of `D`. -/
theorem det_toSquareBlockProp_blockLDU {L D U : Matrix m m R}
    (hL : L.BlockUnitriangular (toDual ∘ b)) (hU : U.BlockUnitriangular b) {p : m → Prop}
    [DecidablePred p] (hp : ∀ ⦃i j⦄, b j ≤ b i → p i → p j) :
    ((L * D * U).toBlock p p).det = (D.toBlock p p).det := by
  rw [hU.1.toSquareBlockProp_mul hp, hL.1.toSquareBlockProp_mul_of_toDual hp, det_mul, det_mul,
    (hL.toSquareBlockProp p).det_eq_one, (hU.toSquareBlockProp p).det_eq_one, one_mul, mul_one]

/-- The leading principal submatrix of order `l` of a matrix indexed by `Fin n` is its square
block on the indices below `l`, up to reindexing. -/
theorem det_submatrix_castLE_eq_det_toSquareBlockProp {n l : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (h : l ≤ n) :
    (M.submatrix (Fin.castLE h) (Fin.castLE h)).det =
      (M.toBlock (fun j => (j : ℕ) < l) (fun j => (j : ℕ) < l)).det := by
  rw [← det_submatrix_equiv_self (Fin.castLEquiv h)]
  refine congrArg det (ext fun i j => ?_)
  simp

/-- Multiplying on the left by a lower unitriangular matrix does not change the minors on the first
rows. -/
theorem BlockUnitriangular.det_submatrix_castLE_mul_left {κ : Type*} {n l : ℕ}
    {L : Matrix (Fin n) (Fin n) R} (hL : L.BlockUnitriangular toDual) (M : Matrix (Fin n) κ R)
    (h : l ≤ n) (cols : Fin l → κ) :
    ((L * M).submatrix (Fin.castLE h) cols).det = (M.submatrix (Fin.castLE h) cols).det := by
  rw [IsLowerTriangular.submatrix_mul hL.blockTriangular M (Fin.castLE_injective h)
    (Fin.isLowerSet_range_castLE h), det_mul,
    BlockUnitriangular.det_eq_one (hL.submatrix (Fin.castLE_injective h)), one_mul]

/-- Multiplying on the right by an upper unitriangular matrix does not change the minors on the
first columns. -/
theorem BlockUnitriangular.det_submatrix_castLE_mul_right {κ : Type*} {n l : ℕ}
    {U : Matrix (Fin n) (Fin n) R} (hU : U.BlockUnitriangular id) (M : Matrix κ (Fin n) R)
    (h : l ≤ n) (rows : Fin l → κ) :
    ((M * U).submatrix rows (Fin.castLE h)).det = (M.submatrix rows (Fin.castLE h)).det := by
  have hU' : Uᵀ.BlockUnitriangular toDual := blockUnitriangular_transpose_iff.2 hU
  rw [← det_transpose, transpose_submatrix, transpose_mul, hU'.det_submatrix_castLE_mul_left,
    ← transpose_submatrix, det_transpose]

/-- **Leading principal minors of `L * M * U`.** For a lower unitriangular `L` and an upper
unitriangular `U`, the leading principal minors of `L * M * U` are those of `M`. -/
theorem det_submatrix_castLE_mul_mul {n l : ℕ} {L M U : Matrix (Fin n) (Fin n) R}
    (hL : L.BlockUnitriangular toDual) (hU : U.BlockUnitriangular id) (h : l ≤ n) :
    ((L * M * U).submatrix (Fin.castLE h) (Fin.castLE h)).det =
      (M.submatrix (Fin.castLE h) (Fin.castLE h)).det := by
  rw [hU.det_submatrix_castLE_mul_right, hL.det_submatrix_castLE_mul_left]

/-- **Block `LDU` factorization and leading block minors.** A square matrix has a block `LDU`
factorization with invertible middle factor if and only if each of its leading block minors, the
determinants of its square blocks on the initial segments `{j | b j ≤ b i}`, is a unit. -/
theorem exists_blockLDU_iff (M : Matrix m m R) :
    (∀ i, IsUnit (M.toBlock (fun j => b j ≤ b i) (fun j => b j ≤ b i)).det) ↔
      ∃ L D U : Matrix m m R, L.BlockUnitriangular (toDual ∘ b) ∧ D.BlockTriangular b ∧
        D.BlockTriangular (toDual ∘ b) ∧ U.BlockUnitriangular b ∧ IsUnit D.det ∧
          M = L * D * U := by
  constructor
  · intro hM
    obtain ⟨L, D, U, hL, hD, hD', hU, rfl⟩ :=
      exists_blockLDU M (isUnit_det_toSquareBlockProp_lt M hM)
    refine ⟨L, D, U, hL, hD, hD', hU, ?_, rfl⟩
    -- The determinant of `L * D * U`, which is that of `D`, is the leading block minor of the
    -- top rank.
    have hfull : IsUnit (L * D * U).det := by
      cases isEmpty_or_nonempty m
      · rw [det_isEmpty]
        exact isUnit_one
      obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
      have htop : ((L * D * U).toBlock (fun _ => True) (fun _ => True)).det = (L * D * U).det :=
        det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun _ => trivial) _
      rw [← htop, ← det_toBlock_congr (p := fun j => b j ≤ b k) (q := fun _ => True) rfl
        fun j => ⟨fun _ => trivial, fun _ => hk j (Finset.mem_univ j)⟩]
      exact hM k
    rwa [det_mul, det_mul, hL.det_eq_one, hU.det_eq_one, one_mul, mul_one] at hfull
  · rintro ⟨L, D, U, hL, hD, _, hU, hDdet, rfl⟩ i
    have hp : ∀ ⦃j k⦄, b k ≤ b j → b j ≤ b i → b k ≤ b i := fun _ _ h₁ h₂ => h₁.trans h₂
    rw [det_toSquareBlockProp_blockLDU hL hU hp]
    exact hD.isUnit_det_toSquareBlockProp hDdet hp

/-- **Hermitian block `LDU` factorization.** A Hermitian matrix whose leading block minors are
units admits a symmetric block `LDU` factorization `G = Uᴴ * D * U` with `D` Hermitian block
diagonal (with unit determinant) and `U` block upper unitriangular. -/
theorem IsHermitian.exists_blockLDU [StarRing R] {G : Matrix m m R} (hG : G.IsHermitian)
    (hminors : ∀ i, IsUnit (G.toBlock (fun j ↦ b j ≤ b i) (fun j ↦ b j ≤ b i)).det) :
    ∃ D U : Matrix m m R, D.BlockTriangular b ∧ D.BlockTriangular (toDual ∘ b) ∧
      D.IsHermitian ∧ IsUnit D.det ∧ U.BlockUnitriangular b ∧ G = Uᴴ * D * U := by
  obtain ⟨L, D, U, hL, hD, hD', hU, hDdet, hG_eq⟩ := (exists_blockLDU_iff G).mp hminors
  have hL_conj : Lᴴ.BlockUnitriangular b := hL.conjTranspose
  have hU_conj : Uᴴ.BlockUnitriangular (toDual ∘ b) := hU.conjTranspose
  have hD_conj : Dᴴ.BlockTriangular b := hD'.conjTranspose_of_toDual
  have hD'_conj : Dᴴ.BlockTriangular (toDual ∘ b) := hD.conjTranspose
  have hconj_eq : L * D * U = Uᴴ * Dᴴ * Lᴴ := by
    calc L * D * U = G := hG_eq.symm
      _ = Gᴴ := hG.eq.symm
      _ = Uᴴ * Dᴴ * Lᴴ := by rw [hG_eq, conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨hLU, hDD, _⟩ :=
    eq_of_blockLDU_eq hL hD hD' hU hU_conj hD_conj hD'_conj hL_conj hDdet hconj_eq
  exact ⟨D, U, hD, hD', hDD.symm, hDdet, hU, by rw [hG_eq, hLU]⟩

/-- Changing the source and target by block unitriangular matrices preserves
block triangularity and the diagonal blocks. -/
theorem BlockUnitriangular.blockTriangular_and_toSquareBlock_eq_of_mul_eq_mul
    {A B G H : Matrix m m R} (hG : G.BlockUnitriangular b) (hH : H.BlockUnitriangular b)
    (hA : A.BlockTriangular b) (he : H * A = B * G) :
    B.BlockTriangular b ∧ ∀ x, B.toSquareBlock b x = A.toSquareBlock b x := by
  have hb : B = (H * A) * G⁻¹ := by
    rw [he, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG.isUnit_det, Matrix.mul_one]
  refine ⟨hb ▸ (hH.blockTriangular.mul hA).mul hG.inv.blockTriangular, fun x ↦ ?_⟩
  rw [hb, (hH.blockTriangular.mul hA).toSquareBlock_mul hG.inv.blockTriangular,
    hH.blockTriangular.toSquareBlock_mul hA, hH.toSquareBlock_eq_one,
    hG.inv.toSquareBlock_eq_one, Matrix.one_mul, Matrix.mul_one]

end CommRing

section CornerBlock

omit [DecidableEq m] in
/-- A matrix `y` lies in the `(s, t)` **corner block** of a labelling `ε : m → β` if all its entries
vanish except those in a row labelled `s` and a column labelled `t`. The block may be diagonal
(`s = t`); the lemmas about `x - 1` below that need an off-diagonal block assume `s ≠ t`. -/
def IsInCornerBlock {β : Type*} [Zero R] (y : Matrix m m R) (ε : m → β) (s t : β) : Prop :=
  ∀ i j : m, ¬(ε i = s ∧ ε j = t) → y i j = 0

omit [DecidableEq m] in
/-- Characterization of `Matrix.IsInCornerBlock`. -/
theorem isInCornerBlock_iff {β : Type*} [Zero R] {y : Matrix m m R} {ε : m → β} {s t : β} :
    y.IsInCornerBlock ε s t ↔ ∀ i j : m, ¬(ε i = s ∧ ε j = t) → y i j = 0 :=
  Iff.rfl

omit [DecidableEq m] in
/-- A corner block is stable under left and right multiplication by matrices that are
block-diagonal for `ε`. -/
theorem IsInCornerBlock.mul_mul {β : Type*} [Fintype m] [Semiring R] {ε : m → β} {s t : β}
    {y p q : Matrix m m R} (hy : y.IsInCornerBlock ε s t)
    (hp : ∀ i j, ε i ≠ ε j → p i j = 0) (hq : ∀ i j, ε i ≠ ε j → q i j = 0) :
    (p * y * q).IsInCornerBlock ε s t := by
  refine isInCornerBlock_iff.2 fun i j hij ↦ ?_
  have hterm (a b : m) : p i a * y a b * q b j = 0 := by
    by_cases hrow : ε i = ε a
    · by_cases hcol : ε b = ε j
      · simp [hy a b (by rwa [← hrow, hcol])]
      · simp [hq b j hcol]
    · simp [hp i a hrow]
  simp only [Matrix.mul_apply, Finset.sum_mul, hterm, Finset.sum_const_zero]

/-- If `x - 1` lies in the `(s, t)` corner block and the ranking `b` puts every `s`-labelled index
strictly before every `t`-labelled index, then `x` is block unitriangular for `b`. -/
theorem IsInCornerBlock.blockUnitriangular_of_sub_one {β : Type*} [Preorder α] [Ring R]
    {ε : m → β} {s t : β} {b : m → α} {x : Matrix m m R} (hx : (x - 1).IsInCornerBlock ε s t)
    (hfirst : ∀ i j : m, ε i = s → ε j = t → b i < b j) : x.BlockUnitriangular b :=
  blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hij ↦ by
    simpa [sub_eq_zero] using hx i j fun ⟨hs, ht⟩ ↦ hij (hfirst i j hs ht)

/-- If `x - 1` lies in an off-diagonal corner block (`s ≠ t`), then `x.det = 1`. -/
theorem IsInCornerBlock.det_eq_one_of_sub_one {β : Type*} [Fintype m] [CommRing R] {ε : m → β}
    {s t : β} {x : Matrix m m R} (hx : (x - 1).IsInCornerBlock ε s t) (hst : s ≠ t) :
    x.det = 1 := by
  classical
  exact (hx.blockUnitriangular_of_sub_one (b := fun i ↦ if ε i = s then 0 else 1)
    fun i j hi hj ↦ by simp [hi, hj, hst.symm]).det_eq_one

end CornerBlock

end Matrix

namespace TauCeti

/-- A unit diagonal matrix whose prescribed entries lie above the diagonal blocks of `b` is block
unitriangular: its entries in the diagonal blocks are those of the identity matrix. -/
theorem blockUnitriangular_unitDiagonalMatrixOfEntries {ι α R : Type*} [DecidableEq ι] [Zero R]
    [One R] [Preorder α] {b : ι → α} {P : ι × ι → Prop} (hP : ∀ p, P p → b p.1 < b p.2)
    (f : {p : ι × ι // P p} → R) :
    (unitDiagonalMatrixOfEntries P f).BlockUnitriangular b :=
  Matrix.blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hij => by
    by_cases h_eq : i = j
    · subst h_eq
      rw [unitDiagonalMatrixOfEntries_apply_self, Matrix.one_apply_eq]
    · rw [unitDiagonalMatrixOfEntries_apply_of_notMem P f h_eq fun h => hij (hP _ h),
        Matrix.one_apply_ne h_eq]

end TauCeti
