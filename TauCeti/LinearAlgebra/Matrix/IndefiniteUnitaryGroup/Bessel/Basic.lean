/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Data.Matrix.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The split hermitian form, levels, floors, and the Bessel subgroups

Let `R` be a commutative ring with involution, `ϱ` a natural number, and `κ` a finite type. The
space `R^𝐁` has the basis `e₀, …, e_{ϱ-1}`, then a middle block `x_i` (`i ∈ κ`) and `z`, then
`e*₀, …, e*_{ϱ-1}`; the index type is `TauCeti.BesselIndex ϱ κ`. For a matrix `T` on the middle
block, the **split form** `TauCeti.splitGram ϱ T` pairs `e_a` with `e*_b` by `δ_ab`, makes the
hyperbolic pairs orthogonal to the middle block, and has Gram matrix `T` on the middle block. Its
unitary group is `Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)`.

The basis vectors carry a **level** (`a` for `e_a`, `ϱ` on the middle block, `2ϱ - a` for `e*_a`)
and a **floor** (`a` for `e_a` and `e*_a`, `ϱ` for `z`, `ϱ + 1` for `x_i`). The **frame** is
`(e₀, …, e_{ϱ-1}, z)`, and the **frame Gram matrix** `T.frameGram γ` of `γ` is the matrix of the
products of the frame with its image under `γ`.

## Main definitions

* `TauCeti.SplitIndex`, `TauCeti.BesselIndex`, `TauCeti.BesselIndex.z`: the index types for the
  split form and the Bessel basis.
* `TauCeti.hyperbolicGram`: the Gram matrix of hyperbolic planes indexed by any type and a middle
  block `T`.
* `TauCeti.splitGram`, `TauCeti.middleGram`: the split Gram matrix attached to a middle block `T`,
  and the standard middle Gram matrix `diag(1_κ, -N)`.
* `TauCeti.splitLevel`, `TauCeti.besselFloor`, `TauCeti.splitFloor`, `TauCeti.oppositeSplitIndex`,
  `TauCeti.besselFrame`: the level, floor, floor-preserving involution, and frame functions on
  `SplitIndex ϱ μ` and `BesselIndex ϱ κ`.
* `TauCeti.extend_floor_apply_e`, `TauCeti.extend_floor_apply_eStar`: zero-extension of a vector
  supported on floors strictly above `a` vanishes at `e_a` and `e*_a`.
* `TauCeti.besselSubframe`: the indices of the subframe `e₀, …, e_{i-1}, z` in the frame.
* `TauCeti.besselSubframe_injective`, `TauCeti.besselSubframe_self`: the subframe indices are
  distinct, and at `i = ϱ` they are all the indices of the frame.
* `Matrix.frameGram`: the frame Gram matrix of a matrix `γ` for the split form of `T`.
* `TauCeti.besselU`, `TauCeti.frameFixingSubgroup`, `TauCeti.besselU0`,
  `TauCeti.floorFixingSubgroup`: the unipotent Bessel group `U` of isometries that are block
  unitriangular for the levels, the fixing subgroup of the frame, their intersection `U⁰`, and
  the group `H_l` of isometries fixing every basis vector of floor `< l`.

## Main results

* `TauCeti.card_subtype_le_splitFloor`: the number of basis vectors of floor at least `l`.
* `TauCeti.conjTranspose_hyperbolicGram`, `TauCeti.isHermitian_hyperbolicGram`: the conjugate
  transpose of the Gram matrix of hyperbolic planes and `T` is the one of `Tᴴ`; in particular it
  is hermitian, and so is the split form, when `T` is hermitian.
* `TauCeti.hyperbolicGram_mem_matrix`: the Gram matrix of hyperbolic planes is integral when `T`
  is.
* `TauCeti.star_dotProduct_splitGram_mulVec`: the value `h(v, v)` of the split form for `ϱ = 1`.
* `TauCeti.isHermitian_middleGram`: `middleGram N` is hermitian when `star N = N`.
* `TauCeti.map_middleGram`: `(middleGram N).map f = middleGram (f N)` for a ring map `f`.
* `TauCeti.isUnit_splitGram`, `TauCeti.isUnit_middleGram`: the split form of an invertible middle
  block is invertible, and `middleGram N` is invertible for a unit `N`.
* `TauCeti.val_mul_splitGram_inv_mul_conjTranspose`: `g J⁻¹ gᴴ = J⁻¹` for an isometry `g` of the
  split form `J` of an invertible middle block.
* `TauCeti.det_middleGram`: the determinant of `middleGram N` is `-N`.
* `TauCeti.isHermitian_splitGram_middleGram_one`: the split form with middle Gram matrix
  `diag(1_κ, -1)` is hermitian.
* `TauCeti.splitGram_middleGram_one_mul_self`, `TauCeti.inv_splitGram_middleGram_one`: the split
  form with middle Gram matrix `diag(1_κ, -1)` is an involution, and so its own inverse.
* `TauCeti.conjTranspose_splitGram_middleGram_one`,
  `TauCeti.splitGram_middleGram_one_mul_one_sub`, `TauCeti.one_sub_mul_splitGram_middleGram_one`:
  the split form `J` with middle Gram matrix `diag(1_κ, -1)` satisfies `Jᴴ = J` and
  `J (1 - J) = (1 - J) J = -(1 - J)`.
* `TauCeti.splitGram_middleGram_one_mem_unitary`: the split form with middle Gram matrix
  `diag(1_κ, -1)` is unitary.
* `TauCeti.splitGram_middleGram_one_mulVec_eq_self_iff`: the vectors fixed by this split form,
  by the equations at the frame indices.
* `Matrix.frameGram_map`: the frame Gram matrix commutes with applying a ring homomorphism
  entrywise to the middle form and to the matrix.
* `Matrix.frameGram_one`: the frame Gram matrix of `1` has the single entry `T z z`.
* `Matrix.submatrix_castSucc_frameGram`: the first `ϱ` rows of `frameGram T γ` are the
  `e*`-coordinates of the image frame, for every `T`; `Matrix.frameGram_middleGram_apply_last`: for
  `T = diag(1_κ, -N)` its last row is `-N` times the `z`-coordinates.
* `Matrix.frameColumns_gram`, `Matrix.frameColumns_gram_self`: the frame Gram matrices as
  pairings of selected columns of the identity and their translates.
* `Matrix.frameColumns_submatrix_gram`: the same for the frame vectors picked by any `ι`.
* `Matrix.conjTranspose_submatrix_one_besselFrame_mul`: multiplying by the conjugate transpose of
  the standard frame selects the rows at the frame indices.
* `TauCeti.besselFrame_selfGram`: for the split form of `middleGram N`, the Gram matrix of the
  standard frame has the single entry `-N`.
* `TauCeti.star_mulVec_dotProduct_splitGram_mulVec_besselFrame`: the value of that form at a
  combination `E x` of the frame is `-(star x_z * N * x_z)`.
* `TauCeti.frameGram_eq_conjTranspose_of_splitGram_mul_eq`: if `J γ' = γᴴ J` for hermitian `T`,
  the frame Gram matrix of `γ'` is the conjugate transpose of that of `γ`.
* `TauCeti.mem_frameFixingSubgroup_iff_mul_frameColumns`,
  `TauCeti.frameGram_mul_of_mem_frameFixingSubgroup`: the frame stabilizer fixes the frame
  columns and preserves the frame Gram matrix under left and right multiplication;
  `TauCeti.frameGram_mul_of_mem_frameFixingSubgroup_left`: under left multiplication, for any
  matrix.
* `TauCeti.det_eq_one_of_mem_besselU`: elements of the unipotent Bessel group have determinant `1`.
* `TauCeti.mem_besselU_iff_forall_le`: membership in the unipotent Bessel group, entry by entry.
* `TauCeti.besselU.map`: change of coefficients in the unipotent Bessel group along an
  involution-preserving ring map.
* `Matrix.submatrix_mul_besselFrame`: the frame block of a product `M G` is the product of the frame
  blocks, for `G` block unitriangular for the levels.
* `TauCeti.submatrix_besselFrame_mul_of_mem_frameFixingSubgroup`: left multiplication by an isometry
  fixing the frame does not change the frame block of an element of `U`.
* `TauCeti.splitGram_mul_apply_inl`, `TauCeti.splitGram_mul_apply_eStar`: the Gram matrix of the
  split form exchanges the rows `e_a` and `e*_a`; `TauCeti.splitGram_mulVec_apply_inl`,
  `TauCeti.vecMul_splitGram_apply_inl` and their `eStar` forms are the same for vectors, and
  `TauCeti.star_single_inl_dotProduct_splitGram_mulVec`,
  `TauCeti.star_single_eStar_dotProduct_splitGram_mulVec` give `h(e_a, w) = w(e*_a)` and
  `h(e*_a, w) = w(e_a)` for the split form `h`, and
  `TauCeti.star_dotProduct_splitGram_mulVec_single_inl` gives `h(w, e_a) = star w(e*_a)`;
  `TauCeti.splitGram_mulVec_apply_of_splitFloor_lt` states the exchange for vectors at any index
  of floor below `ϱ`, through `TauCeti.oppositeSplitIndex`.
* `TauCeti.vecMul_splitGram_apply_eq_zero_of_besselFloor_le`,
  `TauCeti.star_dotProduct_splitGram_mulVec_eq_zero_of_besselFloor`: for `a < ϱ`, the vectors
  supported on the floors above `a` are orthogonal to those supported on the floors at most `a`.
* `TauCeti.isLeftRegular_of_anisotropic_middleGram_neg`,
  `TauCeti.eq_zero_of_splitGram_middleGram_mulVec_eq_zero`,
  `TauCeti.mulVec_injective_of_conjTranspose_mul_splitGram_middleGram_mul_eq`: if `diag(1_κ, N)`
  is anisotropic, `N` is left-regular; then the split form of `diag(1_κ, -N)` is nondegenerate and
  its isometries are injective.
* `TauCeti.exists_eq_inl_of_splitLevel_lt`, `TauCeti.exists_besselFrame_eq_of_besselFloor_lt`: the
  basis vectors of small level, or of small floor and level, are frame vectors;
  `TauCeti.le_splitLevel_of_forall_inl`: the other basis vectors have large level.
* `TauCeti.exists_eq_eStar_of_lt_splitLevel`: the basis vectors of level above `ϱ` are the `e*_a`.
* `TauCeti.splitLevel_eq_of_le_besselFloor`: the basis vectors of floor at least `ϱ` have level `ϱ`.
* `TauCeti.besselFrameDualIndex`, `TauCeti.besselFrameDualIndex_injective`,
  `TauCeti.range_besselFrameDualIndex`: the indices `e, z, e*` of the basis vectors other than the
  `x_i`, which are distinct and are `z` and the indices of floor below `ϱ`.
* `TauCeti.splitLevel_le_of_mem_range_besselFrame`,
  `TauCeti.le_splitLevel_of_notMem_range_besselFrame`: the frame vectors have level at most `ϱ`,
  the other basis vectors level at least `ϱ`.
* `TauCeti.mem_range_besselSubframe_iff`, `TauCeti.range_besselSubframe`: the frame indices in the
  subframe `e₀, …, e_{i-1}, z` are those of the `e_b` with `b < i` and that of `z`.
* `TauCeti.apply_inl_of_mem_frameFixingSubgroup`, `TauCeti.apply_z_of_mem_frameFixingSubgroup`,
  `TauCeti.apply_middle_middle_of_mem_besselU`: the entries of an element fixed by the frame and
  by the levels.
* `TauCeti.apply_eStar_of_mem_frameFixingSubgroup`: the rows at the `e*_c` of a frame-fixing
  isometry are those of `1`.
* `TauCeti.apply_inl_row_of_forall_apply_eStar`, `TauCeti.apply_eStar_row_of_forall_apply_inl`:
  an isometry fixing `e*_a`, respectively `e_a`, has the row `e_a`, respectively `e*_a`, of `1`;
  `TauCeti.apply_inl_row_of_mem_floorFixingSubgroup`,
  `TauCeti.apply_eStar_of_mem_floorFixingSubgroup`: the rows at `e_a` and `e*_a` of an element of
  `H_l` are those of `1` for `a < l`; `TauCeti.apply_row_of_mem_floorFixingSubgroup`: for
  `l ≤ ϱ`, so are all its rows of floor below `l`;
  `TauCeti.apply_eq_zero_of_mem_floorFixingSubgroup_of_not_le`: the `(i, j)` entry vanishes when
  `splitFloor i < l ≤ splitFloor j`.
* `TauCeti.mul_apply_z_eStar_eq_zero_of_mem_frameFixingSubgroup`,
  `TauCeti.apply_z_eStar_eq_zero_of_mem_frameFixingSubgroup`: for `T = diag(1_κ, -N)`, the entry
  at `(z, e*_b)` of a frame-fixing isometry is killed by `N`, and is `0` when `N` is not a zero
  divisor.
* `TauCeti.apply_z_row_of_mem_frameFixingSubgroup`: for `T = diag(1_κ, -N)` with `N` not a zero
  divisor, the row at `z` of a frame-fixing isometry is that of `1`.

## References

`Matrix.frameGram_map` is adapted from `New.Filling.leadingMinor_frameGram_map` in
`src/New/Spanning/MainTerm/EnergyEstimate.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6`, from lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).

The definitions are adapted from the Lean project grh-lean, also called riemann-hypothesis
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Groups/BesselGroups.lean` (declarations `New.Shape.Form.splitGram`,
`New.BesselIndex.level`, `New.Shape.Form.besselU`, `New.Shape.Form.besselU0`).
The multiplicativity of the frame block follows
https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, descended from grh-lean) at
revision `bc0e48a9c6`, file `src/Lib/Adelic/Witt/WittTheorem.lean`, declarations
`New.submatrix_mul_besselFrame` and `New.frameMatrix_mul`.
For the Bessel subgroups compare
* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), Section 12.
-/

public section

open Matrix

namespace TauCeti

/-! ### The basis, the split form, levels, floors, and the frame -/

/-- The index set made of `ϱ` indices, a middle set `μ`, and `ϱ` further indices. -/
abbrev SplitIndex (ϱ : ℕ) (μ : Type*) : Type _ := Fin ϱ ⊕ μ ⊕ Fin ϱ

/-- The index set of the basis `e₀, …, e_{ϱ-1}, x_i (i ∈ κ), z, e*₀, …, e*_{ϱ-1}`. -/
abbrev BesselIndex (ϱ : ℕ) (κ : Type*) : Type _ := SplitIndex ϱ (κ ⊕ Unit)

/-- The index of the vector `z`. -/
abbrev BesselIndex.z (ϱ : ℕ) (κ : Type*) : BesselIndex ϱ κ := Sum.inr (Sum.inl (Sum.inr ()))

section HyperbolicGram

variable {R : Type*} [Zero R] [One R] (κ : Type*) [DecidableEq κ] {μ : Type*} (T : Matrix μ μ R)

/-- The Gram matrix of hyperbolic planes indexed by `κ` and a middle block with Gram matrix `T`:
identity blocks pair the first and the last `κ`, `T` is the middle block, all else is zero. -/
def hyperbolicGram : Matrix (κ ⊕ μ ⊕ κ) (κ ⊕ μ ⊕ κ) R :=
  fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (fromBlocks T 0 0 0)

/-- The matrix `hyperbolicGram κ T` as nested block matrices, with the outer identity blocks
pairing the two isotropic summands. -/
theorem hyperbolicGram_eq_fromBlocks :
    hyperbolicGram κ T = fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (fromBlocks T 0 0 0) := (rfl)

variable {κ}

@[simp] lemma hyperbolicGram_inl_inl (a b : κ) :
    hyperbolicGram κ T (.inl a) (.inl b) = 0 := (rfl)
@[simp] lemma hyperbolicGram_inl_middle (a : κ) (j : μ) :
    hyperbolicGram κ T (.inl a) (.inr (.inl j)) = 0 := (rfl)
@[simp] lemma hyperbolicGram_middle_inl (i : μ) (b : κ) :
    hyperbolicGram κ T (.inr (.inl i)) (.inl b) = 0 := (rfl)
@[simp] lemma hyperbolicGram_middle_middle (i j : μ) :
    hyperbolicGram κ T (.inr (.inl i)) (.inr (.inl j)) = T i j := (rfl)
@[simp] lemma hyperbolicGram_inl_eStar (a b : κ) :
    hyperbolicGram κ T (.inl a) (.inr (.inr b)) = (1 : Matrix κ κ R) a b := (rfl)
@[simp] lemma hyperbolicGram_eStar_inl (a b : κ) :
    hyperbolicGram κ T (.inr (.inr a)) (.inl b) = (1 : Matrix κ κ R) a b := (rfl)
@[simp] lemma hyperbolicGram_middle_eStar (i : μ) (b : κ) :
    hyperbolicGram κ T (.inr (.inl i)) (.inr (.inr b)) = 0 := (rfl)
@[simp] lemma hyperbolicGram_eStar_middle (a : κ) (j : μ) :
    hyperbolicGram κ T (.inr (.inr a)) (.inr (.inl j)) = 0 := (rfl)
@[simp] lemma hyperbolicGram_eStar_eStar (a b : κ) :
    hyperbolicGram κ T (.inr (.inr a)) (.inr (.inr b)) = 0 := (rfl)

end HyperbolicGram

/-- The conjugate transpose of the Gram matrix of hyperbolic planes is the Gram matrix of
hyperbolic planes with the conjugate transpose of the middle block. -/
theorem conjTranspose_hyperbolicGram {R : Type*} [NonAssocSemiring R] [StarRing R] (κ : Type*)
    [DecidableEq κ] {μ : Type*} (T : Matrix μ μ R) :
    (hyperbolicGram κ T)ᴴ = hyperbolicGram κ Tᴴ := by
  ext (a | i | a) (b | j | b) <;> simp [(isHermitian_one (n := κ) (α := R)).apply]

/-- The Gram matrix of hyperbolic planes and a hermitian matrix is hermitian. In particular, the
split form `splitGram ϱ T` of a hermitian matrix `T` is hermitian. -/
theorem isHermitian_hyperbolicGram {R : Type*} [NonAssocSemiring R] [StarRing R] {κ : Type*}
    [DecidableEq κ] {μ : Type*} {T : Matrix μ μ R} (hT : T.IsHermitian) :
    (hyperbolicGram κ T).IsHermitian := by
  rw [IsHermitian, conjTranspose_hyperbolicGram, hT.eq]

/-- The Gram matrix of hyperbolic planes and an integral middle block is integral. -/
theorem hyperbolicGram_mem_matrix {R : Type*} [Ring R] {𝒪 : Subring R} {κ μ : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype μ] [DecidableEq μ] {T : Matrix μ μ R} (hT : T ∈ 𝒪.matrix) :
    hyperbolicGram κ T ∈ 𝒪.matrix := by
  have h_one (a b : κ) : (1 : Matrix κ κ R) a b ∈ 𝒪 := Subring.mem_matrix.1 (one_mem _) a b
  refine Subring.mem_matrix.2 ?_
  rintro (i | i | i) (j | j | j)
  all_goals simp [h_one, Subring.mem_matrix.1 hT _ _]

/-- The Gram matrix of `ϱ` hyperbolic planes and a middle block with Gram matrix `T`: the matrix
`hyperbolicGram` for pairs indexed by `Fin ϱ`. -/
abbrev splitGram {R : Type*} [Zero R] [One R] (ϱ : ℕ) {μ : Type*} (T : Matrix μ μ R) :
    Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R := hyperbolicGram (Fin ϱ) T

/-- Mapping a split Gram matrix maps its middle block and leaves the hyperbolic pairs unchanged. -/
@[simp]
theorem map_splitGram {R A F : Type*} [Zero R] [One R] [Zero A] [One A] [FunLike F R A]
    [ZeroHomClass F R A] [OneHomClass F R A] (f : F) (ϱ : ℕ) {μ : Type*}
    (T : Matrix μ μ R) : (splitGram ϱ T).map f = splitGram ϱ (T.map f) := by
  have h (a b : Fin ϱ) : f ((1 : Matrix (Fin ϱ) (Fin ϱ) R) a b) =
      (1 : Matrix (Fin ϱ) (Fin ϱ) A) a b :=
    congrFun₂ (Matrix.map_one f (map_zero f) (map_one f)) a b
  ext (a | i | a) (b | j | b) <;> simp [Matrix.map_apply, h]

/-- The value of the split form for `ϱ = 1`, that is of a hyperbolic plane `(e, e')` plus `T`:
for `v = xe + w + te'`, `h(v, v) = star x * t + star t * x + w*Tw`. -/
theorem star_dotProduct_splitGram_mulVec {R : Type*} [Semiring R] [StarRing R] {μ : Type*}
    [Fintype μ] (T : Matrix μ μ R) (v : SplitIndex 1 μ → R) :
    star v ⬝ᵥ splitGram 1 T *ᵥ v =
      star (v (.inl 0)) * v (.inr (.inr 0)) + star (v (.inr (.inr 0))) * v (.inl 0) +
        star (fun i ↦ v (.inr (.inl i))) ⬝ᵥ T *ᵥ fun i ↦ v (.inr (.inl i)) := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type, Finset.mul_sum]
  abel

/-- The product of two split Gram matrices is the identity on the hyperbolic summands and
has middle block `A * B`. -/
theorem splitGram_mul_splitGram {R : Type*} [NonAssocSemiring R] {μ : Type*} [Fintype μ]
    (ϱ : ℕ) (A B : Matrix μ μ R) :
    splitGram ϱ A * splitGram ϱ B = fromBlocks 1 0 0 (fromBlocks (A * B) 0 0 1) := by
  ext (i | i | i) (j | j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- The split Gram matrix of an invertible middle block is invertible: its inverse is the split
Gram matrix of the inverse block. -/
theorem isUnit_splitGram {R : Type*} [Semiring R] {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ϱ : ℕ) {T : Matrix μ μ R} (hT : IsUnit T) : IsUnit (splitGram ϱ T) := by
  obtain ⟨u, rfl⟩ := hT
  exact ⟨⟨splitGram ϱ u, splitGram ϱ ↑u⁻¹, by simp [splitGram_mul_splitGram, fromBlocks_one],
    by simp [splitGram_mul_splitGram, fromBlocks_one]⟩, rfl⟩

/-- An isometry `g` of the split form `J` of an invertible middle block `T` satisfies
`g J⁻¹ gᴴ = J⁻¹`, where `J⁻¹` is the split form of `T⁻¹`. -/
theorem val_mul_splitGram_inv_mul_conjTranspose {R : Type*} [CommRing R] [StarRing R] {μ : Type*}
    [Fintype μ] [DecidableEq μ] {ϱ : ℕ} {T : Matrix μ μ R} (hT : IsUnit T)
    (g : unitaryGroupOf (splitGram ϱ T)) :
    ((g : GL (SplitIndex ϱ μ) R) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *
        (splitGram ϱ T⁻¹ *
          ((g : GL (SplitIndex ϱ μ) R) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)ᴴ) =
      splitGram ϱ T⁻¹ := by
  have hJ : (splitGram ϱ T)⁻¹ = splitGram ϱ T⁻¹ := inv_eq_right_inv <| by
    rw [splitGram_mul_splitGram, mul_nonsing_inv _ ((isUnit_iff_isUnit_det T).1 hT),
      fromBlocks_one, fromBlocks_one]
  simpa only [hJ, Matrix.mul_assoc, star_eq_conjTranspose] using
    (mem_unitaryGroupOf_iff' (isUnit_splitGram ϱ hT)).1 g.property

section MiddleGram

variable {R : Type*} [Zero R] [One R] [Neg R] {κ : Type*} [DecidableEq κ]

/-- The Gram matrix `diag(1_κ, -N)` on the middle block `κ ⊕ {z}`. -/
def middleGram (N : R) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R := fromBlocks 1 0 0 (of fun _ _ ↦ -N)

@[simp] lemma middleGram_inl_inl (N : R) (i j : κ) :
    middleGram (κ := κ) N (.inl i) (.inl j) = (1 : Matrix κ κ R) i j := (rfl)
@[simp] lemma middleGram_inl_inr (N : R) (i : κ) (u : Unit) :
    middleGram (κ := κ) N (.inl i) (.inr u) = 0 := (rfl)
@[simp] lemma middleGram_inr_inl (N : R) (u : Unit) (j : κ) :
    middleGram (κ := κ) N (.inr u) (.inl j) = 0 := (rfl)
@[simp] lemma middleGram_inr_inr (N : R) (u v : Unit) :
    middleGram (κ := κ) N (.inr u) (.inr v) = -N := (rfl)

end MiddleGram

/-- Mapping `middleGram N` entrywise along a ring map gives `middleGram (f N)`. -/
@[simp]
theorem map_middleGram {R S : Type*} [Ring R] [Ring S] {κ : Type*} [DecidableEq κ]
    (f : R →+* S) (N : R) : (middleGram (κ := κ) N).map f = middleGram (f N) := by
  ext (i | u) (j | v) <;> simp [Matrix.one_apply, apply_ite f]

/-- The middle Gram matrix `diag(1_κ, -N)` is hermitian when `N` is self-adjoint. -/
theorem isHermitian_middleGram {R : Type*} [Ring R] [StarRing R] {κ : Type*} [DecidableEq κ]
    {N : R} (hN : star N = N) : (middleGram (κ := κ) N).IsHermitian := by
  ext (i | u) (j | v) <;> simp [hN, (isHermitian_one (n := κ) (α := R)).apply]

/-- The middle Gram matrix `diag(1_κ, -N)` of a unit `N` is invertible, with inverse
`diag(1_κ, -N⁻¹)`. -/
theorem isUnit_middleGram {R : Type*} [Ring R] {κ : Type*} [Fintype κ] [DecidableEq κ] {N : R}
    (hN : IsUnit N) : IsUnit (middleGram (κ := κ) N) := by
  obtain ⟨n, rfl⟩ := hN
  exact ⟨⟨middleGram n, middleGram ↑n⁻¹,
    by ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Matrix.mul_apply, Matrix.one_apply],
    by ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Matrix.mul_apply, Matrix.one_apply]⟩, rfl⟩

/-- The determinant of `diag(1_κ, -N)` is `-N`. -/
@[simp]
theorem det_middleGram {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ] (N : R) :
    (middleGram (κ := κ) N).det = -N := by
  have h : middleGram (κ := κ) N = fromBlocks 1 0 0 (of fun _ _ ↦ -N) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp
  simp [h]

/-- The split form with middle Gram matrix `diag(1_κ, -1)` is an involution. -/
theorem splitGram_middleGram_one_mul_self {R : Type*} [Ring R] {ϱ : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] :
    splitGram ϱ (middleGram (κ := κ) (1 : R)) * splitGram ϱ (middleGram (κ := κ) (1 : R)) = 1 := by
  rw [splitGram_mul_splitGram]
  ext (a | (k | u) | a) (b | (l | v) | b) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- The split form with middle Gram matrix `diag(1_κ, -1)` is its own inverse. -/
@[simp]
theorem inv_splitGram_middleGram_one {R : Type*} [CommRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] :
    (splitGram ϱ (middleGram (κ := κ) (1 : R)))⁻¹ = splitGram ϱ (middleGram (κ := κ) (1 : R)) :=
  Matrix.inv_eq_left_inv splitGram_middleGram_one_mul_self

/-- The split form with middle Gram matrix `diag(1_κ, -1)` is hermitian. -/
theorem isHermitian_splitGram_middleGram_one {R : Type*} [Ring R] [StarRing R] {ϱ : ℕ}
    {κ : Type*} [DecidableEq κ] : (splitGram ϱ (middleGram (κ := κ) (1 : R))).IsHermitian :=
  isHermitian_hyperbolicGram (isHermitian_middleGram (star_one R))

/-- The split form with middle Gram matrix `diag(1_κ, -1)` is its own conjugate transpose. -/
@[simp]
theorem conjTranspose_splitGram_middleGram_one {R : Type*} [Ring R] [StarRing R] {ϱ : ℕ}
    {κ : Type*} [DecidableEq κ] :
    (splitGram ϱ (middleGram (κ := κ) (1 : R)))ᴴ = splitGram ϱ (middleGram (κ := κ) (1 : R)) :=
  isHermitian_splitGram_middleGram_one.eq

/-- For the split form `J` with middle Gram matrix `diag(1_κ, -1)`, `J (1 - J) = -(1 - J)`: the
columns of `1 - J` lie in the `-1` eigenspace of `J`. -/
theorem splitGram_middleGram_one_mul_one_sub {R : Type*} [Ring R] {ϱ : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] :
    splitGram ϱ (middleGram (κ := κ) (1 : R)) * (1 - splitGram ϱ (middleGram (κ := κ) (1 : R))) =
      -(1 - splitGram ϱ (middleGram (κ := κ) (1 : R))) := by
  rw [Matrix.mul_sub, Matrix.mul_one, splitGram_middleGram_one_mul_self, neg_sub]

/-- For the split form `J` with middle Gram matrix `diag(1_κ, -1)`, `(1 - J) J = -(1 - J)`. -/
theorem one_sub_mul_splitGram_middleGram_one {R : Type*} [Ring R] {ϱ : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] :
    (1 - splitGram ϱ (middleGram (κ := κ) (1 : R))) * splitGram ϱ (middleGram (κ := κ) (1 : R)) =
      -(1 - splitGram ϱ (middleGram (κ := κ) (1 : R))) := by
  rw [Matrix.sub_mul, Matrix.one_mul, splitGram_middleGram_one_mul_self, neg_sub]

/-- The split form of `diag(1_κ, -1)` is unitary: it is hermitian and squares to `1`. -/
theorem splitGram_middleGram_one_mem_unitary {R : Type*} [Ring R] [StarRing R] {ϱ : ℕ}
    {κ : Type*} [Fintype κ] [DecidableEq κ] :
    splitGram ϱ (middleGram (κ := κ) (1 : R)) ∈
      unitary (Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_splitGram_middleGram_one]
  exact ⟨splitGram_middleGram_one_mul_self, splitGram_middleGram_one_mul_self⟩

section LevelFloorFrame

variable {ϱ : ℕ} {μ κ : Type*}

/-- The level of a basis index: `a` for `e_a`, `ϱ` on the middle block, `2ϱ - a` for `e*_a`. -/
def splitLevel : SplitIndex ϱ μ → ℕ := Sum.elim (fun a ↦ a) (Sum.elim (fun _ ↦ ϱ) fun a ↦ 2 * ϱ - a)

@[simp] lemma splitLevel_inl (a : Fin ϱ) : splitLevel (μ := μ) (.inl a) = a := (rfl)
@[simp] lemma splitLevel_middle (i : μ) : splitLevel (ϱ := ϱ) (.inr (.inl i)) = ϱ := (rfl)
@[simp] lemma splitLevel_eStar (a : Fin ϱ) :
    splitLevel (μ := μ) (.inr (.inr a)) = 2 * ϱ - a := (rfl)

/-- The levels of the indices of the first block are below `ϱ`. -/
lemma splitLevel_inl_lt (a : Fin ϱ) : splitLevel (μ := μ) (.inl a) < ϱ := a.isLt

/-- The levels of the indices of the last block are above `ϱ`. -/
lemma lt_splitLevel_eStar (a : Fin ϱ) : ϱ < splitLevel (μ := μ) (.inr (.inr a)) := by
  simp only [splitLevel_eStar]; omega

/-- The floor of a basis index: `a` for `e_a` and `e*_a`, `ϱ` for `z`, `ϱ + 1` for `x_i`. -/
def besselFloor : BesselIndex ϱ κ → ℕ :=
  Sum.elim (fun a ↦ a) (Sum.elim (Sum.elim (fun _ ↦ ϱ + 1) fun _ ↦ ϱ) fun a ↦ a)

@[simp] lemma besselFloor_inl (a : Fin ϱ) : besselFloor (κ := κ) (.inl a) = a := (rfl)
@[simp] lemma besselFloor_x (i : κ) :
    besselFloor (ϱ := ϱ) (.inr (.inl (.inl i))) = ϱ + 1 := (rfl)
@[simp] lemma besselFloor_z (u : Unit) :
    besselFloor (ϱ := ϱ) (κ := κ) (.inr (.inl (.inr u))) = ϱ := (rfl)
@[simp] lemma besselFloor_eStar (a : Fin ϱ) : besselFloor (κ := κ) (.inr (.inr a)) = a := (rfl)

/-- The floor of a `SplitIndex ϱ μ` index: `a` for `e_a` and `e*_a`, and `ϱ` on the middle block. -/
def splitFloor : SplitIndex ϱ μ → ℕ := Sum.elim (fun a ↦ a) (Sum.elim (fun _ ↦ ϱ) fun a ↦ a)

@[simp] lemma splitFloor_inl (a : Fin ϱ) : splitFloor (μ := μ) (.inl a) = a := (rfl)
@[simp] lemma splitFloor_middle (i : μ) : splitFloor (ϱ := ϱ) (.inr (.inl i)) = ϱ := (rfl)
@[simp] lemma splitFloor_eStar (a : Fin ϱ) : splitFloor (μ := μ) (.inr (.inr a)) = a := (rfl)

/-- On `BesselIndex ϱ κ`, `n ≤ splitFloor i` agrees with `n ≤ besselFloor i` for every `n ≤ ϱ`. -/
theorem le_splitFloor_iff_le_besselFloor {n : ℕ} (hn : n ≤ ϱ) (i : BesselIndex ϱ κ) :
    n ≤ splitFloor i ↔ n ≤ besselFloor i := by
  rcases i with b | (k | ⟨⟩) | b
  · simp
  · simp only [splitFloor_middle, besselFloor_x]; omega
  · simp
  · simp

/-- On `BesselIndex ϱ κ`, `splitFloor i < n` agrees with `besselFloor i < n` for every `n ≤ ϱ`. -/
theorem splitFloor_lt_iff_besselFloor_lt {n : ℕ} (hn : n ≤ ϱ) (i : BesselIndex ϱ κ) :
    splitFloor i < n ↔ besselFloor i < n := by
  rw [← not_le, ← not_le, le_splitFloor_iff_le_besselFloor hn]

/-- For `l ≤ ϱ` there are `#μ + 2 (ϱ - l)` basis vectors of floor at least `l`: the vectors of the
middle block and the pairs `e_a`, `e*_a` with `l ≤ a`. -/
theorem card_subtype_le_splitFloor [Fintype μ] {l : ℕ} (hl : l ≤ ϱ) :
    Fintype.card {i : SplitIndex ϱ μ // l ≤ splitFloor i} = Fintype.card μ + 2 * (ϱ - l) := by
  have h_pairs : ∑ a : Fin ϱ, (if l ≤ (a : ℕ) then 1 else 0) = ϱ - l := by
    rw [Fin.sum_univ_eq_sum_range (fun a ↦ if l ≤ a then 1 else 0), ← Finset.card_filter,
      show (Finset.range ϱ).filter (l ≤ ·) = Finset.Ico l ϱ by ext; simp [and_comm],
      Nat.card_Ico]
  rw [Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_sum_type, splitFloor_inl, splitFloor_middle, splitFloor_eStar, h_pairs, hl,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

/-- The floor-preserving involution on `SplitIndex ϱ μ` swapping each hyperbolic pair `e_b` and
`e*_b` and fixing the middle block `μ`. -/
def oppositeSplitIndex : SplitIndex ϱ μ → SplitIndex ϱ μ
  | .inl b => .inr (.inr b)
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr b) => .inl b

@[simp] lemma oppositeSplitIndex_inl (b : Fin ϱ) :
    oppositeSplitIndex (μ := μ) (.inl b) = .inr (.inr b) := (rfl)
@[simp] lemma oppositeSplitIndex_middle (j : μ) :
    oppositeSplitIndex (ϱ := ϱ) (.inr (.inl j)) = .inr (.inl j) := (rfl)
@[simp] lemma oppositeSplitIndex_eStar (b : Fin ϱ) :
    oppositeSplitIndex (μ := μ) (.inr (.inr b)) = .inl b := (rfl)

/-- `TauCeti.oppositeSplitIndex` is an involution. -/
theorem oppositeSplitIndex_involutive : Function.Involutive (oppositeSplitIndex (ϱ := ϱ) (μ := μ))
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

/-- Applying `TauCeti.oppositeSplitIndex` twice returns the original index. -/
@[simp]
theorem oppositeSplitIndex_oppositeSplitIndex (i : SplitIndex ϱ μ) :
    oppositeSplitIndex (oppositeSplitIndex i) = i := oppositeSplitIndex_involutive i

/-- `TauCeti.oppositeSplitIndex` preserves `TauCeti.splitFloor`. -/
@[simp]
theorem splitFloor_oppositeSplitIndex (i : SplitIndex ϱ μ) :
    splitFloor (oppositeSplitIndex i) = splitFloor i := by
  rcases i with _ | _ | _ <;> simp

/-- Zero-extension of a vector supported on floors strictly above `a` vanishes at `e*_a`. -/
theorem extend_floor_apply_eStar {R : Type*} [Zero R] (a : Fin ϱ)
    (v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R) :
    Function.extend Subtype.val v 0 (.inr (.inr a)) = 0 := by
  rw [Function.extend_val_apply' (p := fun i : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor i) (by simp),
    Pi.zero_apply]

/-- Zero-extension of a vector supported on floors strictly above `a` vanishes at `e_a`. -/
theorem extend_floor_apply_e {R : Type*} [Zero R] (a : Fin ϱ)
    (v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → R) :
    Function.extend Subtype.val v 0 (.inl a) = 0 := by
  rw [Function.extend_val_apply' (p := fun i : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor i) (by simp),
    Pi.zero_apply]

/-- The indices of the frame `(e₀, …, e_{ϱ-1}, z)`. -/
def besselFrame : Fin (ϱ + 1) → BesselIndex ϱ κ := Fin.snoc Sum.inl (BesselIndex.z ϱ κ)

@[simp] lemma besselFrame_castSucc (a : Fin ϱ) : besselFrame (κ := κ) a.castSucc = .inl a := by
  simp [besselFrame]
@[simp] lemma besselFrame_last : besselFrame (κ := κ) (Fin.last ϱ) = BesselIndex.z ϱ κ := by
  simp [besselFrame]

end LevelFloorFrame

/-! ### Floors, levels and the frame -/

section Index

variable {ϱ : ℕ} {κ : Type*}

/-- The floor of a basis vector is at most one more than its level. -/
theorem besselFloor_le_splitLevel_add_one (i : BesselIndex ϱ κ) :
    besselFloor i ≤ splitLevel i + 1 := by
  rcases i with a | (i | ⟨⟩) | a
  · simp
  · simp
  · simp
  · simp only [besselFloor_eStar, splitLevel_eStar]; omega

/-- Every floor is at most `ϱ + 1`. -/
theorem besselFloor_le (i : BesselIndex ϱ κ) : besselFloor i ≤ ϱ + 1 := by
  rcases i with a | (i | ⟨⟩) | a
  · simp only [besselFloor_inl]; omega
  · simp
  · simp
  · simp only [besselFloor_eStar]; omega

/-- The basis vectors of floor at least `ϱ` lie in the middle block, of level `ϱ`. -/
theorem splitLevel_eq_of_le_besselFloor {i : BesselIndex ϱ κ} (hi : ϱ ≤ besselFloor i) :
    splitLevel i = ϱ := by
  rcases i with a | (i | ⟨⟩) | a
  · simp only [besselFloor_inl] at hi; omega
  · simp
  · simp
  · simp only [besselFloor_eStar] at hi; omega

/-- The frame vector `f_b` has level `b`. -/
@[simp]
theorem splitLevel_besselFrame (b : Fin (ϱ + 1)) : splitLevel (besselFrame (κ := κ) b) = b := by
  induction b using Fin.lastCases <;> simp

/-- The frame vectors `e_b`, `z` have level at most `ϱ`. -/
theorem splitLevel_le_of_mem_range_besselFrame {j : BesselIndex ϱ κ}
    (hj : j ∈ Set.range besselFrame) : splitLevel j ≤ ϱ := by
  obtain ⟨b, rfl⟩ := hj
  rw [splitLevel_besselFrame]
  exact Nat.lt_succ_iff.1 b.isLt

/-- The basis vectors off the frame, the `x_i` and the `e*_a`, have level at least `ϱ`. -/
theorem le_splitLevel_of_notMem_range_besselFrame {j : BesselIndex ϱ κ}
    (hj : j ∉ Set.range besselFrame) : ϱ ≤ splitLevel j := by
  rcases j with b | (i | ⟨⟩) | b
  · exact absurd ⟨b.castSucc, besselFrame_castSucc b⟩ hj
  · exact (splitLevel_middle _).ge
  · exact absurd ⟨Fin.last ϱ, besselFrame_last⟩ hj
  · exact (lt_splitLevel_eStar b).le

/-- The frame vector `f_b` has floor `b`. -/
@[simp]
theorem besselFloor_besselFrame (b : Fin (ϱ + 1)) : besselFloor (besselFrame (κ := κ) b) = b := by
  induction b using Fin.lastCases <;> simp

/-- Distinct indices give distinct frame vectors. -/
theorem besselFrame_injective : Function.Injective (besselFrame (ϱ := ϱ) (κ := κ)) :=
  fun b b' h ↦ Fin.ext <| by simpa using congrArg splitLevel h

/-- The indices `e_0, …, e_{ϱ-1}, z, e*_0, …, e*_{ϱ-1}` of the basis vectors other than the `x_i`,
in this order. -/
def besselFrameDualIndex : Fin (ϱ + 1 + ϱ) → BesselIndex ϱ κ :=
  Fin.append besselFrame fun a ↦ .inr (.inr a)

/-- The first `ϱ + 1` indices of `besselFrameDualIndex` are the frame `e, z`. -/
@[simp] theorem besselFrameDualIndex_castAdd (i : Fin (ϱ + 1)) :
    besselFrameDualIndex (κ := κ) (Fin.castAdd ϱ i) = besselFrame i := Fin.append_left _ _ i

/-- The last `ϱ` indices of `besselFrameDualIndex` are the `e*_a`. -/
@[simp] theorem besselFrameDualIndex_natAdd (a : Fin ϱ) :
    besselFrameDualIndex (κ := κ) (Fin.natAdd (ϱ + 1) a) = .inr (.inr a) := Fin.append_right _ _ a

/-- The indices `e, z, e*` are distinct. -/
theorem besselFrameDualIndex_injective :
    Function.Injective (besselFrameDualIndex (ϱ := ϱ) (κ := κ)) := by
  refine Fin.append_injective_iff.2 ⟨besselFrame_injective, fun a b h ↦ by simpa using h,
    fun i a ↦ ?_⟩
  induction i using Fin.lastCases <;> simp

/-- The indices `e_a`, `z`, `e*_a` are `z` and the indices of floor below `ϱ`. -/
theorem range_besselFrameDualIndex : Set.range (besselFrameDualIndex (ϱ := ϱ) (κ := κ)) =
    insert (BesselIndex.z ϱ κ) {i | splitFloor i < ϱ} := by
  have h : Set.range (besselFrameDualIndex (ϱ := ϱ) (κ := κ)) =
      Set.range besselFrame ∪ Set.range fun a : Fin ϱ ↦ (.inr (.inr a) : BesselIndex ϱ κ) := by
    ext j
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.addCases <;> simp
    · rintro (⟨i, rfl⟩ | ⟨a, rfl⟩)
      exacts [⟨_, besselFrameDualIndex_castAdd i⟩, ⟨_, besselFrameDualIndex_natAdd a⟩]
  rw [h]
  ext (a | (i | ⟨⟩) | a) <;> simp [Fin.exists_fin_succ']

/-- A frame vector of index below `ϱ` is `e_b`. -/
theorem besselFrame_eq_inl {b : Fin (ϱ + 1)} (hb : (b : ℕ) < ϱ) :
    besselFrame (κ := κ) b = .inl ⟨b, hb⟩ := besselFrame_castSucc (κ := κ) ⟨b, hb⟩

/-- A basis vector of level below `b ≤ ϱ` is one of the `e_c`. -/
theorem exists_eq_inl_of_splitLevel_lt {i : BesselIndex ϱ κ} {b : ℕ} (hi : splitLevel i < b)
    (hb : b ≤ ϱ) : ∃ c : Fin ϱ, i = .inl c := by
  rcases i with a | (i | ⟨⟩) | a
  · exact ⟨a, rfl⟩
  · simp at hi; omega
  · simp at hi; omega
  · simp only [splitLevel_eStar] at hi; omega

/-- A basis vector that is not an `e_c` with `c < b ≤ ϱ` has level at least `b`. -/
theorem le_splitLevel_of_forall_inl {i : BesselIndex ϱ κ} {b : ℕ} (hb : b ≤ ϱ)
    (hi : ∀ c : Fin ϱ, i = .inl c → b ≤ c) : b ≤ splitLevel i := by
  rcases i with a | i | a
  · exact hi a rfl
  · simpa using hb
  · simp only [splitLevel_eStar]; omega

/-- A basis vector of level above `ϱ` is one of the `e*_a`. -/
theorem exists_eq_eStar_of_lt_splitLevel {i : BesselIndex ϱ κ} (hi : ϱ < splitLevel i) :
    ∃ a : Fin ϱ, i = .inr (.inr a) := by
  rcases i with a | (i | ⟨⟩) | a
  · simp only [splitLevel_inl] at hi; omega
  · simp at hi
  · simp at hi
  · exact ⟨a, rfl⟩

/-- A basis vector of floor and level below `l ≤ ϱ + 1` is a frame vector `f_b` with `b < l`. -/
theorem exists_besselFrame_eq_of_besselFloor_lt {j : BesselIndex ϱ κ} {l : ℕ}
    (hf : besselFloor j < l) (hj : splitLevel j < l) (hl : l ≤ ϱ + 1) :
    ∃ b : Fin (ϱ + 1), (b : ℕ) < l ∧ besselFrame b = j := by
  rcases j with a | (i | ⟨⟩) | a
  · exact ⟨a.castSucc, by simpa using hf, by simp⟩
  · simp at hf; omega
  · exact ⟨Fin.last ϱ, by simpa using hj, by simp⟩
  · simp only [splitLevel_eStar] at hj; omega

end Index

/-! ### Subframes of the frame -/

section Subframe

variable {ϱ i : ℕ}

/-- The indices of the subframe `e₀, …, e_{i-1}, z` among those of the frame `e₀, …, e_{ϱ-1}, z`. -/
def besselSubframe (hi : i ≤ ϱ) : Fin (i + 1) → Fin (ϱ + 1) :=
  Fin.snoc (fun l ↦ (Fin.castLE hi l).castSucc) (Fin.last ϱ)

/-- The subframe index of `l.castSucc` is the index of `e_l` in the frame. -/
@[simp] lemma besselSubframe_castSucc (hi : i ≤ ϱ) (l : Fin i) :
    besselSubframe hi l.castSucc = (Fin.castLE hi l).castSucc := by
  simp [besselSubframe]

/-- The last subframe index is the index of `z` in the frame. -/
@[simp] lemma besselSubframe_last (hi : i ≤ ϱ) : besselSubframe hi (Fin.last i) = Fin.last ϱ := by
  simp [besselSubframe]

/-- The indices of the subframe `e₀, …, e_{i-1}, z` are those of the vectors `e_b` with `b < i`
and that of `z`. -/
lemma mem_range_besselSubframe_iff (hi : i ≤ ϱ) {b : Fin (ϱ + 1)} :
    b ∈ Set.range (besselSubframe hi) ↔ (b : ℕ) < i ∨ b = Fin.last ϱ := by
  constructor
  · rintro ⟨l, rfl⟩
    induction l using Fin.lastCases with
    | last => simp
    | cast l => simp
  · rintro (h | rfl)
    · exact ⟨(⟨b, h⟩ : Fin i).castSucc, (besselSubframe_castSucc hi _).trans (by ext; simp)⟩
    · exact ⟨Fin.last i, besselSubframe_last hi⟩

/-- The indices of the subframe `e₀, …, e_{i-1}, z`, as a set: those of the vectors `e_b` with
`b < i` and that of `z`. -/
@[simp] lemma range_besselSubframe (hi : i ≤ ϱ) :
    Set.range (besselSubframe hi) = {b : Fin (ϱ + 1) | (b : ℕ) < i ∨ b = Fin.last ϱ} :=
  Set.ext fun _ ↦ mem_range_besselSubframe_iff hi

/-- The indices of the subframe `e₀, …, e_{i-1}, z` in the frame are distinct. -/
lemma besselSubframe_injective (hi : i ≤ ϱ) : Function.Injective (besselSubframe hi) :=
  Fin.snoc_injective_of_injective ((Fin.castSucc_injective _).comp (Fin.castLE_injective hi))
    (by simpa using hi)

/-- At `i = ϱ` the subframe `e₀, …, e_{i-1}, z` is the whole frame. -/
@[simp] lemma besselSubframe_self (hi : ϱ ≤ ϱ) : besselSubframe hi = id := by
  ext l
  induction l using Fin.lastCases <;> simp

end Subframe

/-! ### Rows of the split form -/

section SplitGramRows

variable {R : Type*} [CommRing R] {ϱ : ℕ} {μ : Type*} (T : Matrix μ μ R)

/-- The row `e_a` of the Gram matrix of the split form is the basis row `e*_a`. -/
theorem splitGram_apply_inl [DecidableEq μ] (a : Fin ϱ) (k : SplitIndex ϱ μ) :
    splitGram ϱ T (.inl a) k =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (.inr (.inr a)) k := by
  rcases k with b | j | b <;> simp [Matrix.one_apply]

/-- The row `e*_a` of the Gram matrix of the split form is the basis row `e_a`. -/
theorem splitGram_apply_eStar [DecidableEq μ] (a : Fin ϱ) (k : SplitIndex ϱ μ) :
    splitGram ϱ T (.inr (.inr a)) k =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (.inl a) k := by
  rcases k with b | j | b <;> simp [Matrix.one_apply]

end SplitGramRows

section SplitGramMulRows

variable {R : Type*} [NonAssocSemiring R] {ϱ : ℕ} {μ : Type*} [Fintype μ] (T : Matrix μ μ R)

/-- The row `e_a` of `J M` is the row `e*_a` of `M`, for the Gram matrix `J` of the split form. -/
theorem splitGram_mul_apply_inl {ν : Type*} (M : Matrix (SplitIndex ϱ μ) ν R) (a : Fin ϱ)
    (k : ν) : (splitGram ϱ T * M) (.inl a) k = M (.inr (.inr a)) k := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- The row `e*_a` of `J M` is the row `e_a` of `M`, for the Gram matrix `J` of the split form. -/
theorem splitGram_mul_apply_eStar {ν : Type*} (M : Matrix (SplitIndex ϱ μ) ν R) (a : Fin ϱ)
    (k : ν) : (splitGram ϱ T * M) (.inr (.inr a)) k = M (.inl a) k := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- A row of the middle block of `J M` is the corresponding combination, by `T`, of the rows of the
middle block of `M`, for the Gram matrix `J` of the split form. -/
theorem splitGram_mul_apply_middle {ν : Type*} (M : Matrix (SplitIndex ϱ μ) ν R) (i : μ) (k : ν) :
    (splitGram ϱ T * M) (.inr (.inl i)) k = ∑ j, T i j * M (.inr (.inl j)) k := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

end SplitGramMulRows

/-! ### Entries of vectors under the split form -/

section SplitGramVec

variable {R : Type*} [NonAssocSemiring R] {ϱ : ℕ} {μ : Type*} [Fintype μ] (T : Matrix μ μ R)

/-- The entry `e_a` of `J w` is the entry `e*_a` of `w`, for the Gram matrix `J` of the split
form. -/
@[simp]
theorem splitGram_mulVec_apply_inl (a : Fin ϱ) (w : SplitIndex ϱ μ → R) :
    (splitGram ϱ T *ᵥ w) (.inl a) = w (.inr (.inr a)) := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- The entry `e*_a` of `J w` is the entry `e_a` of `w`, for the Gram matrix `J` of the split
form. -/
@[simp]
theorem splitGram_mulVec_apply_eStar (a : Fin ϱ) (w : SplitIndex ϱ μ → R) :
    (splitGram ϱ T *ᵥ w) (.inr (.inr a)) = w (.inl a) := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Away from the middle block, that is, at an index `i` of floor below `ϱ`, the entry of `J w` is
the entry of `w` at the opposite index, for the Gram matrix `J` of the split form. -/
theorem splitGram_mulVec_apply_of_splitFloor_lt {i : SplitIndex ϱ μ} (hi : splitFloor i < ϱ)
    (w : SplitIndex ϱ μ → R) : (splitGram ϱ T *ᵥ w) i = w (oppositeSplitIndex i) := by
  rcases i with a | j | a
  · simp
  · simp at hi
  · simp

/-- The entry `e_a` of `x J` is the entry `e*_a` of `x`, for the Gram matrix `J` of the split
form. -/
@[simp]
theorem vecMul_splitGram_apply_inl (x : SplitIndex ϱ μ → R) (a : Fin ϱ) :
    (x ᵥ* splitGram ϱ T) (.inl a) = x (.inr (.inr a)) := by
  simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- The entry `e*_a` of `x J` is the entry `e_a` of `x`, for the Gram matrix `J` of the split
form. -/
@[simp]
theorem vecMul_splitGram_apply_eStar (x : SplitIndex ϱ μ → R) (a : Fin ϱ) :
    (x ᵥ* splitGram ϱ T) (.inr (.inr a)) = x (.inl a) := by
  simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- For `x` in the span of the `e_a`, the entry `j` of `x J` vanishes unless `j` is some `e*_a`, for
the Gram matrix `J` of the split form. -/
theorem vecMul_splitGram_apply_eq_zero_of_apply_inr_eq_zero {x : SplitIndex ϱ μ → R}
    (hx : ∀ i, x (.inr i) = 0) {j : SplitIndex ϱ μ} (hj : ∀ a : Fin ϱ, j ≠ .inr (.inr a)) :
    (x ᵥ* splitGram ϱ T) j = 0 := by
  rcases j with a | k | a
  · simp [hx]
  · simp [vecMul, dotProduct, Fintype.sum_sum_type, hx]
  · exact absurd rfl (hj a)

variable [StarRing R] [DecidableEq μ]

/-- The split form pairs `e_a` with a vector `w` to the entry `e*_a` of `w`: `h(e_a, w) = w(e*_a)`.
-/
theorem star_single_inl_dotProduct_splitGram_mulVec (a : Fin ϱ) (w : SplitIndex ϱ μ → R) :
    star (Pi.single (.inl a) 1 : SplitIndex ϱ μ → R) ⬝ᵥ splitGram ϱ T *ᵥ w = w (.inr (.inr a)) := by
  rw [Pi.star_single, star_one, single_one_dotProduct, splitGram_mulVec_apply_inl]

/-- The split form pairs a vector `w` with `e_a` to the star of the entry `e*_a` of `w`:
`h(w, e_a) = star w(e*_a)`. -/
theorem star_dotProduct_splitGram_mulVec_single_inl (w : SplitIndex ϱ μ → R) (a : Fin ϱ) :
    star w ⬝ᵥ splitGram ϱ T *ᵥ Pi.single (.inl a) 1 = star (w (.inr (.inr a))) := by
  simp [dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- The split form pairs `e*_a` with a vector `w` to the entry `e_a` of `w`: `h(e*_a, w) = w(e_a)`.
-/
theorem star_single_eStar_dotProduct_splitGram_mulVec (a : Fin ϱ) (w : SplitIndex ϱ μ → R) :
    star (Pi.single (.inr (.inr a)) 1 : SplitIndex ϱ μ → R) ⬝ᵥ splitGram ϱ T *ᵥ w = w (.inl a) := by
  rw [Pi.star_single, star_one, single_one_dotProduct, splitGram_mulVec_apply_eStar]

end SplitGramVec

/-- The split form of `diag(1_κ, -1)` fixes a vector `w` if and only if `w - J w` vanishes at the
frame indices `e_a` and `z`, for the Gram matrix `J` of the form. These equations are enough because
the entries of `w - J w` at `e_a` and `e*_a` are opposite, and those at the `x_i` are zero. -/
theorem splitGram_middleGram_one_mulVec_eq_self_iff {R : Type*} [Ring R] {ϱ : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] {w : BesselIndex ϱ κ → R} :
    splitGram ϱ (middleGram (κ := κ) 1) *ᵥ w = w ↔
      ∀ i, ((1 - splitGram ϱ (middleGram (κ := κ) 1)) *ᵥ w) (besselFrame i) = 0 := by
  refine ⟨fun h i ↦ by simp [sub_mulVec, h], fun h ↦ ?_⟩
  have hE (i : Fin ϱ) := h i.castSucc
  have hZ := h (Fin.last ϱ)
  simp only [besselFrame_castSucc, besselFrame_last, sub_mulVec, one_mulVec, Pi.sub_apply,
    sub_eq_zero, splitGram_mulVec_apply_inl] at hE hZ
  ext (i | (i | ⟨⟩) | i)
  · rw [splitGram_mulVec_apply_inl, hE i]
  · simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  · exact hZ.symm
  · rw [splitGram_mulVec_apply_eStar, hE i]

/-! ### Orthogonality of the floors -/

section FloorOrthogonality

variable {R : Type*} {ϱ : ℕ} {κ : Type*} [Fintype κ] {a : ℕ}

/-- If `x` vanishes on the floors at most `a < ϱ`, then so does `x J`, for the Gram matrix `J` of
the split form: the split form pairs each `e_b` only with `e*_b`, of the same floor, and the middle
block only with itself. -/
theorem vecMul_splitGram_apply_eq_zero_of_besselFloor_le [NonAssocSemiring R]
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) (ha : a < ϱ) {x : BesselIndex ϱ κ → R}
    (hx : ∀ i, besselFloor i ≤ a → x i = 0) {j : BesselIndex ϱ κ} (hj : besselFloor j ≤ a) :
    (x ᵥ* splitGram ϱ T) j = 0 := by
  rcases j with b | (i | ⟨⟩) | b
  · rw [vecMul_splitGram_apply_inl]
    exact hx _ (by simpa using hj)
  · simp at hj; omega
  · simp at hj; omega
  · rw [vecMul_splitGram_apply_eStar]
    exact hx _ (by simpa using hj)

/-- **The floors are orthogonal.** For `a < ϱ`, the split form vanishes on a vector `v` supported
on the floors above `a` and a vector `w` supported on the floors at most `a`. -/
theorem star_dotProduct_splitGram_mulVec_eq_zero_of_besselFloor [Semiring R] [StarRing R]
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) (ha : a < ϱ)
    {v w : BesselIndex ϱ κ → R} (hv : ∀ i, besselFloor i ≤ a → v i = 0)
    (hw : ∀ i, a < besselFloor i → w i = 0) : star v ⬝ᵥ splitGram ϱ T *ᵥ w = 0 := by
  rw [dotProduct_mulVec]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases le_or_gt (besselFloor j) a with hj | hj
  · rw [vecMul_splitGram_apply_eq_zero_of_besselFloor_le T ha
      (fun i hi ↦ by rw [Pi.star_apply, hv i hi, star_zero]) hj, zero_mul]
  · rw [hw j hj, mul_zero]

end FloorOrthogonality

/-! ### Anisotropy of the middle block and nondegeneracy of the split form -/

section MiddleGramAnisotropy

variable {K : Type*} [CommRing K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- If the form `diag(1_κ, N)` is anisotropic, then `N` is left-regular: if `N * m = 0`, the
vector `m z⁺` is isotropic, so `m = 0`. -/
theorem isLeftRegular_of_anisotropic_middleGram_neg {N : K}
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0) :
    IsLeftRegular N := by
  refine isLeftRegular_iff_right_eq_zero_of_mul.2 fun m hm ↦ ?_
  have h := congr_fun (hpos (Pi.single (.inr ()) m) (by simp [mulVec, dotProduct,
    Fintype.sum_sum_type, hm])) (.inr ())
  simpa using h

omit [StarRing K] in
/-- The split form of `diag(1_κ, -N)` is nondegenerate when `N` is left-regular. -/
theorem eq_zero_of_splitGram_middleGram_mulVec_eq_zero {N : K} (hN : IsLeftRegular N)
    {v : BesselIndex ϱ κ → K} (hv : splitGram ϱ (middleGram N) *ᵥ v = 0) : v = 0 := by
  ext (a | (i | ⟨⟩) | a)
  · simpa [splitGram_mulVec_apply_eStar] using congr_fun hv (.inr (.inr a))
  · simpa [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply] using
      congr_fun hv (.inr (.inl (.inl i)))
  · refine hN ?_
    simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congr_fun hv (.inr (.inl (.inr ())))
  · simpa [splitGram_mulVec_apply_inl] using congr_fun hv (.inl a)

/-- An isometry `γ` of the split form of `diag(1_κ, -N)`, `N` left-regular, is injective: if
`γ v = 0`, then `J v = γᴴ J γ v = 0`. -/
theorem mulVec_injective_of_conjTranspose_mul_splitGram_middleGram_mul_eq {N : K}
    (hN : IsLeftRegular N) {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) :
    Function.Injective γ.mulVec := by
  refine (injective_iff_map_eq_zero γ.mulVecLin).2 fun v hv ↦
    eq_zero_of_splitGram_middleGram_mulVec_eq_zero hN ?_
  rw [mulVecLin_apply] at hv
  rw [← hγ, ← mulVec_mulVec, hv, mulVec_zero]

end MiddleGramAnisotropy

end TauCeti

namespace Matrix

open TauCeti

section FrameGram

variable {R : Type*} [NonAssocSemiring R] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)
  (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)

/-- The matrix of the products of the frame with its image under `γ`, for the split form of `T`. -/
def frameGram : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) R :=
  (splitGram ϱ T * γ).submatrix besselFrame besselFrame

@[simp] lemma frameGram_apply (a b : Fin (ϱ + 1)) :
    frameGram T γ a b = (splitGram ϱ T * γ) (besselFrame a) (besselFrame b) := (rfl)

/-- A frame Gram matrix commutes with applying a ring homomorphism entrywise. -/
@[simp] theorem frameGram_map {R' : Type*} [NonAssocSemiring R'] (f : R →+* R') :
    frameGram (T.map f) (γ.map f) = (frameGram T γ).map f := by
  ext a b
  simp only [frameGram_apply, ← map_splitGram f ϱ T, ← Matrix.map_mul, Matrix.map_apply]

/-- The frame Gram matrix of `1` has the single entry `T z z`, at the corner of `z`. -/
@[simp] theorem frameGram_one [DecidableEq κ] :
    frameGram T 1 = single (Fin.last ϱ) (Fin.last ϱ) (T (.inr ()) (.inr ())) := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [fun i : Fin ϱ ↦ (Fin.castSucc_lt_last i).ne']

/-- The row of `frameGram T γ` indexed by `e_j` reads off the `e*_j` coordinate of each image
column. -/
@[simp high] lemma frameGram_apply_castSucc (j : Fin ϱ) (a : Fin (ϱ + 1)) :
    frameGram T γ j.castSucc a = γ (.inr (.inr j)) (besselFrame a) := by
  rw [frameGram_apply, besselFrame_castSucc, splitGram_mul_apply_inl]

/-- The row of `frameGram T γ` indexed by `z` pairs the middle coordinates of the image column
with the `z` row of `T`. -/
@[simp high] lemma frameGram_apply_last (a : Fin (ϱ + 1)) :
    frameGram T γ (Fin.last ϱ) a = ∑ i, T (.inr ()) i * γ (.inr (.inl i)) (besselFrame a) := by
  rw [frameGram_apply, besselFrame_last, BesselIndex.z, splitGram_mul_apply_middle]

/-- Agreement outside the first isotropic block of a frame column implies agreement of the
corresponding column of `frameGram`, for any middle form `T`. -/
theorem frameGram_col_congr {δ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (a : Fin (ϱ + 1)) (h : ∀ i, γ (.inr i) (besselFrame a) = δ (.inr i) (besselFrame a))
    (b : Fin (ϱ + 1)) : frameGram T γ b a = frameGram T δ b a := by
  induction b using Fin.lastCases with
  | last => simp only [frameGram_apply_last, h]
  | cast j => simp only [frameGram_apply_castSucc, h]

/-- The first `ϱ` rows of `frameGram T γ` are the coordinates of the image frame at
`e*₀, …, e*_{ϱ-1}`; they do not depend on `T`. -/
@[simp] theorem submatrix_castSucc_frameGram :
    (frameGram T γ).submatrix Fin.castSucc id =
      γ.submatrix (fun b : Fin ϱ ↦ .inr (.inr b)) besselFrame := by
  ext b a
  exact frameGram_apply_castSucc T γ b a

end FrameGram

section MiddleFrameGram

variable {R : Type*} [NonAssocRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- For the split form of `diag(1_κ, -N)`, the row of `frameGram` indexed by `z` is `-N` times
the `z`-coordinates of the image frame. -/
theorem frameGram_middleGram_apply_last (N : R)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (a : Fin (ϱ + 1)) :
    frameGram (middleGram N) γ (Fin.last ϱ) a = -(N * γ (BesselIndex.z ϱ κ) (besselFrame a)) := by
  simp [Fintype.sum_sum_type, BesselIndex.z]

end MiddleFrameGram

section FrameColumns

variable {R : Type*} [Semiring R] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)
  (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)

local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  (Equiv.refl _) (besselFrame (ϱ := ϱ) (κ := κ))

variable [DecidableEq κ] [StarRing R]

/-- The pairing of the frame columns picked by `ι` with their images under `γ` is the block
`ι × ι` of the frame Gram matrix. -/
theorem frameColumns_submatrix_gram {μ : Type*} (ι : μ → Fin (ϱ + 1)) :
    ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id (besselFrame ∘ ι))ᴴ *
        splitGram ϱ T * (γ * (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id
          (besselFrame ∘ ι)) = (frameGram T γ).submatrix ι ι := by
  ext a b
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- The frame Gram matrix is the pairing of the selected identity columns with their images
under `γ`. -/
theorem frameColumns_gram : Eᴴ * splitGram ϱ T * (γ * E) = frameGram T γ := by
  simpa using frameColumns_submatrix_gram T γ id

/-- The Gram matrix of the standard frame has only the last entry `T z z`. -/
theorem frameColumns_gram_self :
    Eᴴ * splitGram ϱ T * E = single (Fin.last ϱ) (Fin.last ϱ) (T (.inr ()) (.inr ())) := by
  simpa only [Matrix.one_mul, frameGram_one] using frameColumns_gram (ϱ := ϱ) T 1

/-- Multiplying by the conjugate transpose of the standard frame `E` selects the rows at the
frame indices: `Eᴴ M` is the matrix of rows of `M` at `besselFrame`. -/
theorem conjTranspose_submatrix_one_besselFrame_mul {n : Type*} (M : Matrix (BesselIndex ϱ κ) n R) :
    Eᴴ * M = M.submatrix besselFrame id := by
  rw [conjTranspose_submatrix, conjTranspose_one]
  simpa using one_submatrix_mul besselFrame (Equiv.refl _) M

end FrameColumns

/-- On columns orthogonal to the standard Bessel frame `(e₀, …, e_{ϱ-1}, z)`, the split
form reduces to the ordinary Gram form of their positive middle coordinates, even when
`N` is zero or is not self-adjoint.

Adapted from `New.RealPlace.gram_definiteCols_mul_eq` in
`grh/src/New/Spanning/RemainingTerms/OneRealPlace.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`). -/
theorem conjTranspose_mul_splitGram_mul_of_besselFrame_orthogonal
    {R : Type*} [Ring R] [StarAddMonoid R] {ϱ : ℕ} {k m : Type*} [Fintype k] [DecidableEq k]
    {N : R} (D : Matrix (BesselIndex ϱ k) m R)
    (hD : (splitGram ϱ (middleGram N) * D).submatrix besselFrame id = 0) :
    let X := D.submatrix (fun i : k ↦ Sum.inr (Sum.inl (Sum.inl i))) id
    Dᴴ * splitGram ϱ (middleGram N) * D = Xᴴ * X := by
  intro X
  let A := D.toRows₁
  let Z := D.toRows₂.toRows₁.toRows₂
  let Y := D.toRows₂.toRows₂
  let M : Matrix Unit Unit R := of fun _ _ ↦ -N
  have hX : X = D.toRows₂.toRows₁.toRows₁ := by
    ext i j
    simp only [X, submatrix_apply, id_eq, toRows₁_apply, toRows₂_apply]
  have hrows : D = fromRows A (fromRows (fromRows X Z) Y) := by
    rw [hX]
    simp only [A, Z, Y, fromRows_toRows]
  have hJD : splitGram ϱ (middleGram N) * D = fromRows Y (fromRows (fromRows X (M * Z)) A) := by
    rw [hrows, splitGram, hyperbolicGram_eq_fromBlocks, middleGram]
    simp [fromBlocks_mul_fromRows, fromCols_mul_fromRows, M]
  have hY : Y = 0 := by
    ext a j
    simpa [hJD] using congrFun (congrFun hD a.castSucc) j
  have hZ : M * Z = 0 := by
    ext ⟨⟩ j
    simpa [hJD, BesselIndex.z] using congrFun (congrFun hD (Fin.last ϱ)) j
  rw [Matrix.mul_assoc, hJD, hrows, hY, hZ]
  simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

end Matrix

namespace TauCeti

section FrameSelfGram

variable {R : Type*} [Ring R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  (Equiv.refl _) (besselFrame (ϱ := ϱ) (κ := κ))

/-- The self-Gram `Eᴴ J E` of the standard frame `E` for the split form `J` of `middleGram N`:
its last diagonal entry is `-N` and all others are zero. -/
theorem besselFrame_selfGram {N : R} :
    Eᴴ * splitGram ϱ (middleGram N) * E = single (Fin.last ϱ) (Fin.last ϱ) (-N) := by
  simpa only [middleGram_inr_inr] using frameColumns_gram_self (ϱ := ϱ) (middleGram (κ := κ) N)

/-- The value of the split form of `middleGram N` at a combination `E x` of the frame is
`-(star x_z * N * x_z)`. -/
theorem star_mulVec_dotProduct_splitGram_mulVec_besselFrame {N : R} (x : Fin (ϱ + 1) → R) :
    star (E *ᵥ x) ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ E *ᵥ x =
      -(star (x (Fin.last ϱ)) * N * x (Fin.last ϱ)) := by
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, besselFrame_selfGram, single_mulVec_eq,
    Pi.smul_single_one, dotProduct_single]
  simp [mul_assoc]

end FrameSelfGram

section FrameGramConjTranspose

variable {R : Type*} [NonAssocSemiring R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ]

/-- If `J γ' = γᴴ J` for the split form `J` of a hermitian `T` (for instance `γ' = γ⁻¹` for an
isometry `γ`), the frame Gram matrix of `γ'` is the conjugate transpose of that of `γ`. -/
theorem frameGram_eq_conjTranspose_of_splitGram_mul_eq {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}
    (hT : T.IsHermitian) {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (h : splitGram ϱ T * γ' = γᴴ * splitGram ϱ T) :
    frameGram T γ' = (frameGram T γ)ᴴ := by
  have hJ : (splitGram ϱ T)ᴴ = splitGram ϱ T := (isHermitian_hyperbolicGram hT).eq
  ext a b
  rw [frameGram_apply, conjTranspose_apply, frameGram_apply, h, ← hJ, ← conjTranspose_mul,
    conjTranspose_apply, hJ]

end FrameGramConjTranspose

section InclusionMatrix

variable {K : Type*} {ϱ : ℕ} {κ : Type*} [DecidableEq κ]

/-- The standard inclusion of `X₀ = K^κ`: its column at `i` is the basis vector `x_i`. -/
def besselInclusionMatrix [Zero K] [One K] : Matrix (BesselIndex ϱ κ) κ K :=
  (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix (Equiv.refl _)
    fun i ↦ Sum.inr (Sum.inl (Sum.inl i))

/-- The column of the inclusion matrix at `i` is the coordinate vector at `x_i`. -/
@[simp] theorem besselInclusionMatrix_apply [Zero K] [One K] (a : BesselIndex ϱ κ) (i : κ) :
    besselInclusionMatrix (K := K) a i = if a = Sum.inr (Sum.inl (Sum.inl i)) then 1 else 0 := by
  simp [besselInclusionMatrix, Matrix.one_apply]

/-- The inclusion places a vector of `K^κ` in the `x` coordinates and zeros elsewhere: it is the
zero extension along `i ↦ x_i` (`Matrix.mulVec_extend_zero`). -/
@[simp] theorem besselInclusionMatrix_mulVec [NonAssocSemiring K] [Fintype κ] (a : κ → K) :
    besselInclusionMatrix *ᵥ a =
      (Sum.elim 0 (Sum.elim (Sum.elim a 0) 0) : BesselIndex ϱ κ → K) := by
  have hc : Function.Injective fun i : κ ↦ (Sum.inr (Sum.inl (Sum.inl i)) : BesselIndex ϱ κ) :=
    fun _ _ h ↦ by simpa using h
  rw [besselInclusionMatrix, Equiv.coe_refl, ← mulVec_extend_zero hc, one_mulVec]
  ext (i | (i | ⟨⟩) | i) <;> simp [hc.extend_apply, Function.extend_apply']

end InclusionMatrix

/-- The self-pairing of a vector orthogonal to the standard Bessel frame is the ordinary
star dot product of its positive middle coordinates. No nonvanishing or self-adjointness
assumption on `N` is needed. -/
theorem star_dotProduct_splitGram_mulVec_of_besselFrame_orthogonal
    {R κ : Type*} [Ring R] [StarAddMonoid R] [Fintype κ] [DecidableEq κ] {ϱ : ℕ} {N : R}
    (v : BesselIndex ϱ κ → R)
    (hv : ∀ b, (splitGram ϱ (middleGram N) *ᵥ v) (besselFrame b) = 0) :
    let w : κ → R := fun k ↦ v (.inr (.inl (.inl k)))
    star v ⬝ᵥ (splitGram ϱ (middleGram N) *ᵥ v) = star w ⬝ᵥ w := by
  intro w
  let J := splitGram ϱ (middleGram (κ := κ) N)
  let D := replicateCol Unit v
  have hD : (J * D).submatrix besselFrame id = 0 := by
    ext b _
    simpa only [D, ← replicateCol_mulVec, submatrix_apply, replicateCol_apply, Matrix.zero_apply]
      using hv b
  have hX : D.submatrix (fun k : κ ↦ .inr (.inl (.inl k))) id = replicateCol Unit w := by
    ext k _
    simp only [D, w, submatrix_apply, replicateCol_apply]
  have hGram := conjTranspose_mul_splitGram_mul_of_besselFrame_orthogonal D hD
  rw [hX, Matrix.mul_assoc] at hGram
  simp only [D] at hGram
  rw [← replicateCol_mulVec] at hGram
  simpa only [conjTranspose_replicateCol, replicateRow_mul_replicateCol_apply] using
    congr_fun₂ hGram () ()

/-! ### The Bessel subgroups -/

section BesselSubgroups

variable {R : Type*} [CommRing R] [StarRing R] (ϱ : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
  (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)

/-- The unipotent Bessel group `U`: the isometries of the split form of `T` that are block
upper unitriangular for the levels. -/
def besselU : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  (unitriangularSubgroup splitLevel R).subgroupOf _

@[simp] theorem mem_besselU {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ besselU ϱ T ↔ ((g : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).BlockUnitriangular splitLevel := by
  simp only [besselU, Subgroup.mem_subgroupOf, mem_unitriangularSubgroup]

/-- An isometry lies in the unipotent Bessel group exactly when it agrees with the identity matrix
at every entry `(i, j)` with `level j ≤ level i`. -/
theorem mem_besselU_iff_forall_le {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ besselU ϱ T ↔ ∀ i j : BesselIndex ϱ κ, splitLevel j ≤ splitLevel i →
      ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j := by
  rw [mem_besselU, blockUnitriangular_iff_forall_le]

section Map

variable {ϱ T} {S : Type*} [CommRing S] [StarRing S]

/-- Change coefficients in the unipotent Bessel group along an involution-preserving ring map `f`,
for middle blocks `T` and `T'` with `T.map f = T'`. -/
def besselU.map (f : R →+* S) (hf : ∀ a, f (star a) = star (f a))
    {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) S} (hT : T.map f = T') : besselU ϱ T →* besselU ϱ T' where
  toFun g := ⟨⟨GeneralLinearGroup.map f g.val.val, by
    simpa only [← hT, map_splitGram] using map_mem_unitaryGroupOf hf g.val.property⟩,
    (mem_besselU ϱ T').2 <| by
      rw [GeneralLinearGroup.val_map_apply]
      exact ((mem_besselU ϱ T).1 g.property).map f⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul _ _ _))

/-- On matrices, base change in the unipotent Bessel group acts entrywise. -/
@[simp]
theorem besselU.val_map_apply (f : R →+* S) (hf : ∀ a, f (star a) = star (f a))
    {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) S} (hT : T.map f = T') (g : besselU ϱ T) :
    ((besselU.map f hf hT g).val.val : Matrix _ _ S) = g.val.val.val.map f :=
  GeneralLinearGroup.val_map_apply _ _

end Map

/-- The isometries of the split form of `T` that fix each vector of the frame. -/
def frameFixingSubgroup : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  (columnRowFixingSubgroup R (Set.range besselFrame) ∅).subgroupOf _

@[simp] theorem mem_frameFixingSubgroup {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ frameFixingSubgroup ϱ T ↔ ∀ i j : BesselIndex ϱ κ, j ∈ Set.range besselFrame →
        ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j := by
  simp only [frameFixingSubgroup, Subgroup.mem_subgroupOf, mem_columnRowFixingSubgroup_iff,
    Set.notMem_empty, false_implies, implies_true, and_true]
  exact ⟨fun h i j hj ↦ h j hj i, fun h j hj i ↦ h i j hj⟩

section FrameColumns

variable {ϱ T}

local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  (Equiv.refl _) (besselFrame (ϱ := ϱ) (κ := κ))
local notation "mat" => fun g : unitaryGroupOf (splitGram ϱ T) ↦
  (g.val : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)

/-- An isometry fixes the frame pointwise exactly when it fixes the matrix of frame columns. -/
theorem mem_frameFixingSubgroup_iff_mul_frameColumns {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ frameFixingSubgroup ϱ T ↔ mat g * E = E := by
  rw [Matrix.mul_submatrix_one (Equiv.refl (BesselIndex ϱ κ)) besselFrame (mat g),
    mem_frameFixingSubgroup, ← Matrix.ext_iff]
  simp only [Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp, id_eq]
  refine ⟨fun h i j ↦ h i (besselFrame j) ⟨j, rfl⟩, ?_⟩
  rintro h i _ ⟨j, rfl⟩
  exact h i j

/-- Left multiplication by an isometry fixing the frame preserves the frame Gram matrix of any
matrix `γ`. -/
theorem frameGram_mul_of_mem_frameFixingSubgroup_left {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ frameFixingSubgroup ϱ T) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :
    frameGram T ((u.val : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * γ) = frameGram T γ := by
  have hue := mem_frameFixingSubgroup_iff_mul_frameColumns.1 hu
  have hleft : Eᴴ * splitGram ϱ T * mat u = Eᴴ * splitGram ϱ T := by
    calc Eᴴ * splitGram ϱ T * mat u = (mat u * E)ᴴ * splitGram ϱ T * mat u := by rw [hue]
      _ = Eᴴ * splitGram ϱ T := by
        simp only [conjTranspose_mul, ← star_eq_conjTranspose (mat u), Matrix.mul_assoc Eᴴ,
          mem_unitaryGroupOf_iff.1 u.property]
  rw [← frameColumns_gram, ← frameColumns_gram, Matrix.mul_assoc (mat u),
    ← Matrix.mul_assoc _ (mat u), hleft]

/-- Multiplication on either side by an isometry fixing the frame preserves the frame Gram
matrix. -/
theorem frameGram_mul_of_mem_frameFixingSubgroup {a b : unitaryGroupOf (splitGram ϱ T)}
    (ha : a ∈ frameFixingSubgroup ϱ T) (hb : b ∈ frameFixingSubgroup ϱ T)
    (g : unitaryGroupOf (splitGram ϱ T)) : frameGram T (mat (a * g * b)) = frameGram T (mat g) := by
  have hbe := mem_frameFixingSubgroup_iff_mul_frameColumns.1 hb
  simp only [Subgroup.coe_mul, Units.val_mul]
  rw [Matrix.mul_assoc, frameGram_mul_of_mem_frameFixingSubgroup_left ha, ← frameColumns_gram,
    ← frameColumns_gram, Matrix.mul_assoc (mat g), hbe, Matrix.mul_assoc]

end FrameColumns

/-- The elements of the unipotent Bessel group `U` that fix each vector of the frame. -/
def besselU0 : Subgroup (unitaryGroupOf (splitGram ϱ T)) := besselU ϱ T ⊓ frameFixingSubgroup ϱ T

@[simp] theorem mem_besselU0 {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ besselU0 ϱ T ↔ g ∈ besselU ϱ T ∧ g ∈ frameFixingSubgroup ϱ T := (Iff.rfl)

/-- The group `H_l` of the isometries of the split form of `T` that fix every basis vector of
floor `< l`. -/
def floorFixingSubgroup (l : ℕ) : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  (columnRowFixingSubgroup R {j | besselFloor j < l} ∅).subgroupOf _

@[simp] theorem mem_floorFixingSubgroup {l : ℕ} {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ floorFixingSubgroup ϱ T l ↔ ∀ i j : BesselIndex ϱ κ, besselFloor j < l →
        ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j := by
  simp only [floorFixingSubgroup, Subgroup.mem_subgroupOf, mem_columnRowFixingSubgroup_iff,
    Set.mem_ofPred_eq, Set.notMem_empty, false_implies, implies_true, and_true]
  exact ⟨fun h i j hj ↦ h j hj i, fun h j hj i ↦ h i j hj⟩

variable {ϱ T} in
/-- The vector `σ⁻¹ f_b` for a vector `f_b` of the frame `(e_0, …, e_{ϱ-1}, z)`. -/
def frameOrbitPoint (b : Fin (ϱ + 1)) (σ : unitaryGroupOf (splitGram ϱ T)) : BesselIndex ϱ κ → R :=
  ((σ⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R).val *ᵥ
    Pi.single (besselFrame b) 1

variable {ϱ T} in
/-- `frameOrbitPoint b σ` is `σ⁻¹ f_b`. -/
theorem frameOrbitPoint_def (b : Fin (ϱ + 1)) (σ : unitaryGroupOf (splitGram ϱ T)) :
    frameOrbitPoint b σ = ((σ⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R).val *ᵥ
        Pi.single (besselFrame b) 1 := (rfl)

variable {ϱ T} in
@[simp]
theorem frameOrbitPoint_one (b : Fin (ϱ + 1)) :
    frameOrbitPoint b (1 : unitaryGroupOf (splitGram ϱ T)) = Pi.single (besselFrame b) 1 := by
  rw [frameOrbitPoint_def, inv_one, Subgroup.coe_one, Units.val_one, one_mulVec]

variable {ϱ T} in
/-- `(σ τ)⁻¹ f_b = τ⁻¹ (σ⁻¹ f_b)`. -/
@[simp]
theorem frameOrbitPoint_mul (b : Fin (ϱ + 1)) (σ τ : unitaryGroupOf (splitGram ϱ T)) :
    frameOrbitPoint b (σ * τ) =
      ((τ⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R).val *ᵥ
        frameOrbitPoint b σ := by
  rw [frameOrbitPoint_def, frameOrbitPoint_def, _root_.mul_inv_rev, Subgroup.coe_mul,
    Units.val_mul, ← mulVec_mulVec]

variable {ϱ T} in
/-- An element `s` of `H_l` fixes the frame vector `f_b` of floor below `l`: `s⁻¹ f_b = f_b`. -/
theorem frameOrbitPoint_of_mem_floorFixingSubgroup {l : ℕ} {b : Fin (ϱ + 1)}
    (hb : besselFloor (besselFrame (κ := κ) b) < l) {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T l) : frameOrbitPoint b s = Pi.single (besselFrame b) 1 :=
  mulVec_single_one_eq_single_one_iff.2 fun i ↦ (mem_floorFixingSubgroup ϱ T).1 (inv_mem hs) i _ hb

variable {ϱ T} in
/-- For `s ∈ H_l` and a frame vector `f_b` of floor below `l`, `(s σ)⁻¹ f_b = σ⁻¹ f_b`. -/
theorem frameOrbitPoint_mul_of_mem_floorFixingSubgroup {l : ℕ} {b : Fin (ϱ + 1)}
    (hb : besselFloor (besselFrame (κ := κ) b) < l) {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T l) (σ : unitaryGroupOf (splitGram ϱ T)) :
    frameOrbitPoint b (s * σ) = frameOrbitPoint b σ := by
  rw [frameOrbitPoint_mul, frameOrbitPoint_of_mem_floorFixingSubgroup hb hs, frameOrbitPoint_def]

variable {ϱ T} in
/-- An isometry `s` fixing the frame fixes each frame vector: `s⁻¹ f_b = f_b`. -/
theorem frameOrbitPoint_of_mem_frameFixingSubgroup (b : Fin (ϱ + 1))
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ frameFixingSubgroup ϱ T) :
    frameOrbitPoint b s = Pi.single (besselFrame b) 1 :=
  mulVec_single_one_eq_single_one_iff.2 fun i ↦
    (mem_frameFixingSubgroup ϱ T).1 (inv_mem hs) i _ ⟨b, rfl⟩

variable {ϱ T} in
/-- For an isometry `s` fixing the frame, `(s σ)⁻¹ f_b = σ⁻¹ f_b`. -/
theorem frameOrbitPoint_mul_of_mem_frameFixingSubgroup (b : Fin (ϱ + 1))
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ frameFixingSubgroup ϱ T)
    (σ : unitaryGroupOf (splitGram ϱ T)) : frameOrbitPoint b (s * σ) = frameOrbitPoint b σ := by
  rw [frameOrbitPoint_mul, frameOrbitPoint_of_mem_frameFixingSubgroup b hs, frameOrbitPoint_def]

theorem besselU0_le_besselU : besselU0 ϱ T ≤ besselU ϱ T := inf_le_left

theorem besselU0_le_frameFixingSubgroup : besselU0 ϱ T ≤ frameFixingSubgroup ϱ T := inf_le_right

theorem det_eq_one_of_mem_besselU {g : unitaryGroupOf (splitGram ϱ T)} (hg : g ∈ besselU ϱ T) :
    ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).det = 1 :=
  ((mem_besselU ϱ T).mp hg).det_eq_one

/-- **The frame block is multiplicative.** If `G` is block unitriangular for the levels, it maps the
frame `e_0, …, e_{ϱ-1}, z` into its span, so the frame columns of `M G` are those of `M` times the
block of `G` on the frame. The map `e` selects rows of `M`. -/
theorem _root_.Matrix.submatrix_mul_besselFrame {ϱ : ℕ} {S m n : Type*} [NonAssocSemiring S]
    (M : Matrix m (BesselIndex ϱ κ) S) (e : n → m)
    {G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S} (hG : G.BlockUnitriangular splitLevel) :
    (M * G).submatrix e besselFrame =
      M.submatrix e besselFrame * G.submatrix besselFrame besselFrame :=
  submatrix_mul_of_apply_eq_one_apply M G e besselFrame_injective fun k b hk ↦ by
    refine blockUnitriangular_iff_forall_le.1 hG k _ ?_
    by_cases h : k ∈ Set.range (besselFrame (ϱ := ϱ) (κ := κ))
    · obtain ⟨a, rfl⟩ := h
      simpa only [splitLevel_besselFrame, Fin.val_fin_le] using hk a rfl
    · exact (splitLevel_le_of_mem_range_besselFrame ⟨b, rfl⟩).trans
        (le_splitLevel_of_notMem_range_besselFrame h)

variable {ϱ T} in
/-- Left multiplication by an isometry fixing the frame does not change the frame block of an
element of `U`. -/
theorem submatrix_besselFrame_mul_of_mem_frameFixingSubgroup {u g : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ frameFixingSubgroup ϱ T) (hg : g ∈ besselU ϱ T) :
    (((u * g : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix besselFrame besselFrame =
      ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix
        besselFrame besselFrame := by
  have hu1 : ((u : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix besselFrame besselFrame = 1 := by
    rw [← submatrix_one besselFrame (besselFrame_injective (ϱ := ϱ) (κ := κ))]
    ext a b
    exact (mem_frameFixingSubgroup ϱ T).1 hu _ _ ⟨b, rfl⟩
  rw [Subgroup.coe_mul, Units.val_mul, submatrix_mul_besselFrame _ _ ((mem_besselU ϱ T).1 hg), hu1,
    one_mul]

section Entries

variable {ϱ T} {u : unitaryGroupOf (splitGram ϱ T)}

/-- The columns at the `e_a` of a frame-fixing matrix are those of `1`. -/
theorem apply_inl_of_mem_frameFixingSubgroup (hu : u ∈ frameFixingSubgroup ϱ T)
    (i : BesselIndex ϱ κ) (a : Fin ϱ) :
    ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a) :=
  (mem_frameFixingSubgroup ϱ T).mp hu i _ ⟨a.castSucc, besselFrame_castSucc a⟩

/-- The column at `z` of a frame-fixing matrix is that of `1`. -/
theorem apply_z_of_mem_frameFixingSubgroup (hu : u ∈ frameFixingSubgroup ϱ T)
    (i : BesselIndex ϱ κ) :
    ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
        (BesselIndex.z ϱ κ) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (BesselIndex.z ϱ κ) :=
  (mem_frameFixingSubgroup ϱ T).mp hu i _ ⟨Fin.last ϱ, besselFrame_last⟩

/-- On the middle block, an element of `U` agrees with `1`: the middle indices share the level
`ϱ`. -/
theorem apply_middle_middle_of_mem_besselU (hu : u ∈ besselU ϱ T) (m m' : κ ⊕ Unit) :
    ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (.inr (.inl m)) (.inr (.inl m')) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inr (.inl m)) (.inr (.inl m')) :=
  ((mem_besselU ϱ T).mp hu).apply_of_eq (by simp only [splitLevel_middle])

/-- **The rows at the `e*_c` of a frame-fixing isometry.** For an isometry `u` of the split form
fixing the frame, the row of `u` at `e*_c` is that of `1`. In particular the column of `u` at
`e*_b` has the entry `δ_{cb}` at `e*_c`. -/
theorem apply_eStar_of_mem_frameFixingSubgroup (hu : u ∈ frameFixingSubgroup ϱ T) (c : Fin ϱ)
    (j : BesselIndex ϱ κ) :
    ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (.inr (.inr c)) j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inr (.inr c)) j := by
  -- the entry `(e_c, j)` of `uᴴ G u = G`, where the column of `u` at `e_c` is that of `1`
  have h := congrFun (congrFun (unitaryGroupOf.conjTranspose_mul_mul_cancel u) (.inl c)) j
  rcases j with b | m | b
  · exact apply_inl_of_mem_frameFixingSubgroup hu _ b
  all_goals simpa [Matrix.mul_apply, Fintype.sum_sum_type, apply_inl_of_mem_frameFixingSubgroup hu,
      Matrix.one_apply, apply_ite (star : R → R)] using h

/-- If an isometry `s` of the split form fixes `e_a`, then its row `e*_a` is that of `1`. -/
theorem apply_eStar_row_of_forall_apply_inl {s : unitaryGroupOf (splitGram ϱ T)} {a : Fin ϱ}
    (hs : ∀ m, ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) m
      (.inl a) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) m (.inl a))
    (k : BesselIndex ϱ κ) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (.inr (.inr a)) k =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inr (.inr a)) k :=
  ((splitGram_mul_apply_inl T _ a k).symm.trans
    (mul_val_apply_eq_apply_of_mem_unitaryGroupOf s.property hs k)).trans
    (splitGram_apply_inl T a k)

/-- If an isometry `s` of the split form fixes `e*_a`, then its row `e_a` is that of `1`. -/
theorem apply_inl_row_of_forall_apply_eStar {s : unitaryGroupOf (splitGram ϱ T)} {a : Fin ϱ}
    (hs : ∀ m, ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) m
      (.inr (.inr a)) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) m (.inr (.inr a)))
    (k : BesselIndex ϱ κ) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inl a) k =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inl a) k :=
  ((splitGram_mul_apply_eStar T _ a k).symm.trans
    (mul_val_apply_eq_apply_of_mem_unitaryGroupOf s.property hs k)).trans
    (splitGram_apply_eStar T a k)

/-- The row `e*_a` of an element of `H_l` is that of `1` for `a < l`. -/
theorem apply_eStar_of_mem_floorFixingSubgroup {l : ℕ} {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T l) {a : Fin ϱ} (ha : (a : ℕ) < l) (k : BesselIndex ϱ κ) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (.inr (.inr a)) k =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inr (.inr a)) k :=
  apply_eStar_row_of_forall_apply_inl
    (fun m ↦ (mem_floorFixingSubgroup ϱ T).1 hs m _ (by simpa using ha)) k

/-- The row `e_a` of an element of `H_l` is that of `1` for `a < l`. -/
theorem apply_inl_row_of_mem_floorFixingSubgroup {l : ℕ} {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T l) {a : Fin ϱ} (ha : (a : ℕ) < l) (k : BesselIndex ϱ κ) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inl a) k =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inl a) k :=
  apply_inl_row_of_forall_apply_eStar
    (fun m ↦ (mem_floorFixingSubgroup ϱ T).1 hs m _ (by simpa using ha)) k

/-- For `l ≤ ϱ`, the rows of floor below `l` of an element of `H_l` are those of `1`. -/
theorem apply_row_of_mem_floorFixingSubgroup {l : ℕ} (hl : l ≤ ϱ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T l)
    {k : BesselIndex ϱ κ} (hk : besselFloor k < l) (j : BesselIndex ϱ κ) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k j := by
  rcases k with c | (r | ⟨⟩) | c
  · exact apply_inl_row_of_mem_floorFixingSubgroup hs (by simpa using hk) j
  · simp only [besselFloor_x] at hk; omega
  · simp only [besselFloor_z] at hk; omega
  · exact apply_eStar_of_mem_floorFixingSubgroup hs (by simpa using hk) j

/-- For an element of `H_l`, the `(i, j)` entry vanishes whenever `¬ l ≤ splitFloor i` and
`l ≤ splitFloor j`. -/
theorem apply_eq_zero_of_mem_floorFixingSubgroup_of_not_le {l : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T l)
    {i j : BesselIndex ϱ κ} (hi : ¬ l ≤ splitFloor i) (hj : l ≤ splitFloor j) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j = 0 := by
  have hl : l ≤ ϱ := hj.trans <| by
    rcases j with a | _ | a
    · exact a.isLt.le
    · exact le_rfl
    · exact a.isLt.le
  have hbf : besselFloor i < l := (splitFloor_lt_iff_besselFloor_lt hl i).1 (not_le.1 hi)
  have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
  rw [apply_row_of_mem_floorFixingSubgroup hl hs hbf j, Matrix.one_apply_ne hne]

end Entries

section MiddleGramEntries

variable {ϱ} {N : R} {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}

/-- For an isometry `u` of the split form of `diag(1_κ, -N)` fixing the frame, the entry of `u` at
`(z, e*_b)` is killed by `N`. -/
theorem mul_apply_z_eStar_eq_zero_of_mem_frameFixingSubgroup
    (hu : u ∈ frameFixingSubgroup ϱ (middleGram N)) (b : Fin ϱ) :
    N * ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (BesselIndex.z ϱ κ) (.inr (.inr b)) = 0 := by
  -- the entry `(z, e*_b)` of `uᴴ G u = G`, where the column of `u` at `z` is that of `1`
  have h := congrFun (congrFun (unitaryGroupOf.conjTranspose_mul_mul_cancel u)
    (BesselIndex.z ϱ κ)) (.inr (.inr b))
  simpa [Matrix.mul_apply, Fintype.sum_sum_type, apply_z_of_mem_frameFixingSubgroup hu,
    Matrix.one_apply, apply_ite (star : R → R)] using h

/-- **The row at `z` of a frame-fixing isometry.** For an isometry `u` of the split form of
`diag(1_κ, -N)` fixing the frame, the row of `u` at `z` is that of `1`, when `N` is not a zero
divisor: the entry `(z, j)` of `uᴴ G u = G` reads `-N * u z j = -N * δ z j`. -/
theorem apply_z_row_of_mem_frameFixingSubgroup (hN : IsLeftRegular N)
    (hu : u ∈ frameFixingSubgroup ϱ (middleGram N)) (j : BesselIndex ϱ κ) :
    ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (BesselIndex.z ϱ κ) j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (BesselIndex.z ϱ κ) j := by
  have h := congrFun (congrFun (unitaryGroupOf.conjTranspose_mul_mul_cancel u)
    (BesselIndex.z ϱ κ)) j
  apply hN
  rcases j with b | (k | ⟨⟩) | b
  · simpa [Matrix.mul_apply, Fintype.sum_sum_type, apply_z_of_mem_frameFixingSubgroup hu,
      Matrix.one_apply, apply_ite (star : R → R)] using h
  · simpa [Matrix.mul_apply, Fintype.sum_sum_type, apply_z_of_mem_frameFixingSubgroup hu,
      Matrix.one_apply, apply_ite (star : R → R)] using h
  · simp [apply_z_of_mem_frameFixingSubgroup hu]
  · simpa [Matrix.mul_apply, Fintype.sum_sum_type, apply_z_of_mem_frameFixingSubgroup hu,
      Matrix.one_apply, apply_ite (star : R → R)] using h

/-- For an isometry `u` of the split form of `diag(1_κ, -N)` fixing the frame, the column of `u`
at `e*_b` has the entry `0` at `z`, when `N` is not a zero divisor. -/
theorem apply_z_eStar_eq_zero_of_mem_frameFixingSubgroup (hN : IsLeftRegular N)
    (hu : u ∈ frameFixingSubgroup ϱ (middleGram N)) (b : Fin ϱ) :
    ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (BesselIndex.z ϱ κ) (.inr (.inr b)) = 0 := by
  rw [apply_z_row_of_mem_frameFixingSubgroup hN hu, one_apply_ne (by simp)]

end MiddleGramEntries

end BesselSubgroups

end TauCeti
