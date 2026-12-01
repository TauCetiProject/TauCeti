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
* `TauCeti.splitGram`, `TauCeti.middleGram`: the split Gram matrix attached to a middle block `T`,
  and the standard middle Gram matrix `diag(1_κ, -N)`.
* `TauCeti.splitLevel`, `TauCeti.besselFloor`, `TauCeti.besselFrame`: the level, floor, and frame
  functions on `BesselIndex ϱ κ`.
* `Matrix.frameGram`: the frame Gram matrix of a matrix `γ` for the split form of `T`.
* `TauCeti.besselU`, `TauCeti.frameFixingSubgroup`, `TauCeti.besselU0`,
  `TauCeti.floorFixingSubgroup`: the unipotent Bessel group `U` of isometries that are block
  unitriangular for the levels, the fixing subgroup of the frame, their intersection `U⁰`, and
  the group `H_l` of isometries fixing every basis vector of floor `< l`.

## Main results

* `TauCeti.isHermitian_splitGram`: the split form of a hermitian `T` is hermitian.
* `TauCeti.isHermitian_middleGram`: `middleGram N` is hermitian when `star N = N`.
* `TauCeti.isUnit_splitGram`, `TauCeti.isUnit_middleGram`: the split form of an invertible middle
  block is invertible, and `middleGram N` is invertible for a unit `N`.
* `Matrix.frameGram_one`: the frame Gram matrix of `1` has the single entry `T z z`.
* `TauCeti.det_eq_one_of_mem_besselU`: elements of the unipotent Bessel group have determinant `1`.
* `TauCeti.apply_inl_of_mem_frameFixingSubgroup`, `TauCeti.apply_z_of_mem_frameFixingSubgroup`,
  `TauCeti.apply_middle_middle_of_mem_besselU`: the entries of an element fixed by the frame and
  by the levels.
* `TauCeti.apply_eStar_of_mem_frameFixingSubgroup`: the rows at the `e*_c` of a frame-fixing
  isometry are those of `1`.
* `TauCeti.mul_apply_z_eStar_eq_zero_of_mem_frameFixingSubgroup`,
  `TauCeti.apply_z_eStar_eq_zero_of_mem_frameFixingSubgroup`: for `T = diag(1_κ, -N)`, the entry
  at `(z, e*_b)` of a frame-fixing isometry is killed by `N`, and is `0` when `N` is not a zero
  divisor.
* `TauCeti.apply_z_row_of_mem_frameFixingSubgroup`: for `T = diag(1_κ, -N)` with `N` not a zero
  divisor, the row at `z` of a frame-fixing isometry is that of `1`.

## References

The definitions are adapted from the Lean project grh-lean, also called riemann-hypothesis
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Groups/BesselGroups.lean` (declarations `New.Shape.Form.splitGram`,
`New.BesselIndex.level`, `New.Shape.Form.besselU`, `New.Shape.Form.besselU0`).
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

section SplitGram

variable {R : Type*} [Zero R] [One R] (ϱ : ℕ) {μ : Type*}

/-- The Gram matrix of `ϱ` hyperbolic planes and a middle block with Gram matrix `T`: identity
blocks pair the first and the last `ϱ` indices, `T` is the middle block, all else is zero. -/
def splitGram (T : Matrix μ μ R) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R :=
  fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (fromBlocks T 0 0 0)

/-- The split Gram matrix as nested block matrices, with the outer identity blocks
pairing the two isotropic summands. -/
theorem splitGram_eq_fromBlocks (r : ℕ) (T : Matrix μ μ R) :
    splitGram r T = fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (fromBlocks T 0 0 0) := (rfl)

variable {ϱ} (T : Matrix μ μ R)

@[simp] lemma splitGram_inl_inl (a b : Fin ϱ) :
    splitGram ϱ T (.inl a) (.inl b) = 0 := (rfl)
@[simp] lemma splitGram_inl_middle (a : Fin ϱ) (j : μ) :
    splitGram ϱ T (.inl a) (.inr (.inl j)) = 0 := (rfl)
@[simp] lemma splitGram_middle_inl (i : μ) (b : Fin ϱ) :
    splitGram ϱ T (.inr (.inl i)) (.inl b) = 0 := (rfl)
@[simp] lemma splitGram_middle_middle (i j : μ) :
    splitGram ϱ T (.inr (.inl i)) (.inr (.inl j)) = T i j := (rfl)
@[simp] lemma splitGram_inl_eStar (a b : Fin ϱ) :
    splitGram ϱ T (.inl a) (.inr (.inr b)) = (1 : Matrix (Fin ϱ) (Fin ϱ) R) a b := (rfl)
@[simp] lemma splitGram_eStar_inl (a b : Fin ϱ) :
    splitGram ϱ T (.inr (.inr a)) (.inl b) = (1 : Matrix (Fin ϱ) (Fin ϱ) R) a b := (rfl)
@[simp] lemma splitGram_middle_eStar (i : μ) (b : Fin ϱ) :
    splitGram ϱ T (.inr (.inl i)) (.inr (.inr b)) = 0 := (rfl)
@[simp] lemma splitGram_eStar_middle (a : Fin ϱ) (j : μ) :
    splitGram ϱ T (.inr (.inr a)) (.inr (.inl j)) = 0 := (rfl)
@[simp] lemma splitGram_eStar_eStar (a b : Fin ϱ) :
    splitGram ϱ T (.inr (.inr a)) (.inr (.inr b)) = 0 := (rfl)

end SplitGram

/-- The split form of a hermitian matrix is hermitian. -/
theorem isHermitian_splitGram {R : Type*} [NonAssocSemiring R] [StarRing R] {ϱ : ℕ} {μ : Type*}
    {T : Matrix μ μ R} (hT : T.IsHermitian) : (splitGram ϱ T).IsHermitian := by
  ext (a | i | a) (b | j | b) <;>
    simp [hT.apply, (isHermitian_one (n := Fin ϱ) (α := R)).apply]

/-- The product of two split Gram matrices is the identity on the hyperbolic summands and
has middle block `A * B`. -/
theorem splitGram_mul_splitGram {R : Type*} [NonAssocSemiring R] {μ : Type*} [Fintype μ]
    (ϱ : ℕ) (A B : Matrix μ μ R) :
    splitGram ϱ A * splitGram ϱ B =
      fromBlocks 1 0 0 (fromBlocks (A * B) 0 0 1) := by
  ext (i | i | i) (j | j | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- The split Gram matrix of an invertible middle block is invertible: its inverse is the split
Gram matrix of the inverse block. -/
theorem isUnit_splitGram {R : Type*} [Semiring R] {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ϱ : ℕ) {T : Matrix μ μ R} (hT : IsUnit T) : IsUnit (splitGram ϱ T) := by
  obtain ⟨u, rfl⟩ := hT
  exact ⟨⟨splitGram ϱ u, splitGram ϱ ↑u⁻¹, by simp [splitGram_mul_splitGram, fromBlocks_one],
    by simp [splitGram_mul_splitGram, fromBlocks_one]⟩, rfl⟩

section MiddleGram

variable {R : Type*} [Zero R] [One R] [Neg R] {κ : Type*} [DecidableEq κ]

/-- The Gram matrix `diag(1_κ, -N)` on the middle block `κ ⊕ {z}`. -/
def middleGram (N : R) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
  fromBlocks 1 0 0 (of fun _ _ ↦ -N)

@[simp] lemma middleGram_inl_inl (N : R) (i j : κ) :
    middleGram (κ := κ) N (.inl i) (.inl j) = (1 : Matrix κ κ R) i j := (rfl)
@[simp] lemma middleGram_inl_inr (N : R) (i : κ) (u : Unit) :
    middleGram (κ := κ) N (.inl i) (.inr u) = 0 := (rfl)
@[simp] lemma middleGram_inr_inl (N : R) (u : Unit) (j : κ) :
    middleGram (κ := κ) N (.inr u) (.inl j) = 0 := (rfl)
@[simp] lemma middleGram_inr_inr (N : R) (u v : Unit) :
    middleGram (κ := κ) N (.inr u) (.inr v) = -N := (rfl)

end MiddleGram

/-- The middle Gram matrix `diag(1_κ, -N)` is hermitian when `N` is self-adjoint. -/
theorem isHermitian_middleGram {R : Type*} [Ring R] [StarRing R] {κ : Type*} [DecidableEq κ]
    {N : R} (hN : star N = N) : (middleGram (κ := κ) N).IsHermitian := by
  ext (i | u) (j | v) <;>
    simp [hN, (isHermitian_one (n := κ) (α := R)).apply]

/-- The middle Gram matrix `diag(1_κ, -N)` of a unit `N` is invertible, with inverse
`diag(1_κ, -N⁻¹)`. -/
theorem isUnit_middleGram {R : Type*} [Ring R] {κ : Type*} [Fintype κ] [DecidableEq κ] {N : R}
    (hN : IsUnit N) : IsUnit (middleGram (κ := κ) N) := by
  obtain ⟨n, rfl⟩ := hN
  exact ⟨⟨middleGram n, middleGram ↑n⁻¹,
    by ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Matrix.mul_apply, Matrix.one_apply],
    by ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Matrix.mul_apply, Matrix.one_apply]⟩, rfl⟩

/-- The middle Gram matrix is an involution when the distinguished entry squares to one. -/
theorem middleGram_mul_self_of_mul_self_eq_one {R : Type*} [NonAssocRing R] {κ : Type*}
    [Fintype κ] [DecidableEq κ] {N : R} (hN : N * N = 1) :
    middleGram (κ := κ) N * middleGram (κ := κ) N = 1 := by
  have hz : (Matrix.of fun _ _ : Unit ↦ -N) * (Matrix.of fun _ _ : Unit ↦ -N) = 1 := by
    ext i j
    simp [Matrix.mul_apply, hN]
  simp [middleGram, fromBlocks_multiply, hz, fromBlocks_one]

/-- The Bessel Gram matrix with distinguished entry `-1` is itself unitary. -/
theorem splitGram_middleGram_one_mem_unitary {R κ : Type*} [Ring R] [StarRing R]
    [Fintype κ] [DecidableEq κ] (ϱ : ℕ) :
    splitGram ϱ (middleGram (κ := κ) (1 : R)) ∈ unitary (Matrix _ _ R) := by
  have hJ := isHermitian_splitGram (ϱ := ϱ) (isHermitian_middleGram (κ := κ) (star_one R))
  have hJ₂ : splitGram ϱ (middleGram (κ := κ) (1 : R)) * splitGram ϱ (middleGram 1) = 1 := by
    rw [splitGram_mul_splitGram, middleGram_mul_self_of_mul_self_eq_one (one_mul (1 : R)),
      fromBlocks_one, fromBlocks_one]
  exact Unitary.mem_iff.mpr
    (by simpa only [star_eq_conjTranspose, hJ.eq] using And.intro hJ₂ hJ₂)

section FrameDefect

variable {R κ : Type*} [DecidableEq κ]

/-- Columns of a factor for the difference between the identity and the split Gram matrix
with distinguished entry `-1`: the differences `eᵢ - eᵢ*` and two copies of `z`. -/
def splitFrameDefect [Zero R] [One R] [Sub R] (r : ℕ) :
    Matrix (BesselIndex r κ) (Fin r ⊕ (Unit ⊕ Unit)) R :=
  Matrix.of fun a j ↦ j.elim
    (fun i ↦ Pi.single (M := fun _ : BesselIndex r κ ↦ R) (Sum.inl i) 1 a -
      Pi.single (M := fun _ : BesselIndex r κ ↦ R) (Sum.inr (Sum.inr i)) 1 a)
    (fun _ ↦ (Pi.single (BesselIndex.z r κ) (1 : R) : BesselIndex r κ → R) a)

/-- The column of the split-frame defect at a hyperbolic pair is `eᵢ - eᵢ*`. -/
@[simp] theorem col_splitFrameDefect_inl [Zero R] [One R] [Sub R] {r : ℕ} (i : Fin r) :
    (splitFrameDefect (R := R) (κ := κ) r).col (.inl i) =
      Pi.single (.inl i) 1 - Pi.single (.inr (.inr i)) 1 := (rfl)

/-- Each of the two remaining columns of the split-frame defect is `z`. -/
@[simp] theorem col_splitFrameDefect_inr [Zero R] [One R] [Sub R] {r : ℕ} (u : Unit ⊕ Unit) :
    (splitFrameDefect (R := R) (κ := κ) r).col (.inr u) =
      Pi.single (BesselIndex.z r κ) 1 := (rfl)

/-- The identity minus the split Gram matrix with distinguished entry `-1` factors
as `DDᴴ`, where `D` is `splitFrameDefect`. -/
theorem one_sub_splitGram_eq_defect [NonAssocRing R] [StarRing R] (r : ℕ) :
    1 - splitGram r (middleGram (κ := κ) (1 : R)) =
      splitFrameDefect (R := R) (κ := κ) r * (splitFrameDefect r)ᴴ := by
  ext (i | (i | ⟨⟩) | i) (j | (j | ⟨⟩) | j) <;>
    simp [splitFrameDefect, Matrix.mul_apply, Fintype.sum_sum_type, Pi.single_apply,
      Matrix.one_apply, BesselIndex.z, one_add_one_eq_two, apply_ite (star : R → R), eq_comm]

variable [Fintype κ] {ι : Type*} {r : ℕ}

/-- The column of `A * splitFrameDefect r` at a hyperbolic pair is the difference of the
corresponding columns of `A`. -/
@[simp] theorem _root_.Matrix.col_mul_splitFrameDefect_inl [NonAssocRing R]
    (A : Matrix ι (BesselIndex r κ) R)
    (i : Fin r) :
    (A * splitFrameDefect r).col (.inl i) = A.col (.inl i) - A.col (.inr (.inr i)) := by
  simp only [col_mul_eq_mulVec_col, col_splitFrameDefect_inl, mulVec_sub, mulVec_single_one]

/-- Each of the two remaining columns of `A * splitFrameDefect r` is the column of `A` at `z`. -/
@[simp] theorem _root_.Matrix.col_mul_splitFrameDefect_inr [NonAssocSemiring R] [Sub R]
    (A : Matrix ι (BesselIndex r κ) R) (u : Unit ⊕ Unit) :
    (A * splitFrameDefect r).col (.inr u) = A.col (BesselIndex.z r κ) := by
  simp only [col_mul_eq_mulVec_col, col_splitFrameDefect_inr, mulVec_single_one]

end FrameDefect

section LevelFloorFrame

variable {ϱ : ℕ} {μ κ : Type*}

/-- The level of a basis index: `a` for `e_a`, `ϱ` on the middle block, `2ϱ - a` for `e*_a`. -/
def splitLevel : SplitIndex ϱ μ → ℕ :=
  Sum.elim (fun a ↦ a) (Sum.elim (fun _ ↦ ϱ) fun a ↦ 2 * ϱ - a)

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
@[simp] lemma besselFloor_z : besselFloor (BesselIndex.z ϱ κ) = ϱ := (rfl)
@[simp] lemma besselFloor_eStar (a : Fin ϱ) : besselFloor (κ := κ) (.inr (.inr a)) = a := (rfl)

/-- The indices of the frame `(e₀, …, e_{ϱ-1}, z)`. -/
def besselFrame : Fin (ϱ + 1) → BesselIndex ϱ κ := Fin.snoc Sum.inl (BesselIndex.z ϱ κ)

@[simp] lemma besselFrame_castSucc (a : Fin ϱ) : besselFrame (κ := κ) a.castSucc = .inl a := by
  simp [besselFrame]
@[simp] lemma besselFrame_last : besselFrame (κ := κ) (Fin.last ϱ) = BesselIndex.z ϱ κ := by
  simp [besselFrame]

end LevelFloorFrame

end TauCeti

namespace Matrix

open TauCeti

section FrameGram

variable {R : Type*} [Semiring R] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)
  (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)

/-- The matrix of the products of the frame with its image under `γ`, for the split form of
`T`. -/
def frameGram : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) R :=
  (splitGram ϱ T * γ).submatrix besselFrame besselFrame

@[simp] lemma frameGram_apply (a b : Fin (ϱ + 1)) :
    frameGram T γ a b = (splitGram ϱ T * γ) (besselFrame a) (besselFrame b) := (rfl)

/-- The frame Gram matrix of `1` has the single entry `T z z`, at the corner of `z`. -/
@[simp] theorem frameGram_one [DecidableEq κ] :
    frameGram T 1 = single (Fin.last ϱ) (Fin.last ϱ) (T (.inr ()) (.inr ())) := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [fun i : Fin ϱ ↦ (Fin.castSucc_lt_last i).ne']

end FrameGram

end Matrix

namespace TauCeti

/-! ### The Bessel subgroups -/

section BesselSubgroups

variable {R : Type*} [CommRing R] [StarRing R] (ϱ : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
  (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)

/-- The unipotent Bessel group `U`: the isometries of the split form of `T` that are block
upper unitriangular for the levels. -/
def besselU : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  (unitriangularSubgroup splitLevel R).subgroupOf _

@[simp] theorem mem_besselU {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ besselU ϱ T ↔
      ((g : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).BlockUnitriangular splitLevel := by
  simp only [besselU, Subgroup.mem_subgroupOf, mem_unitriangularSubgroup]

/-- The isometries of the split form of `T` that fix each vector of the frame. -/
def frameFixingSubgroup : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  (columnRowFixingSubgroup R (Set.range besselFrame) ∅).subgroupOf _

@[simp] theorem mem_frameFixingSubgroup {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ frameFixingSubgroup ϱ T ↔
      ∀ i j : BesselIndex ϱ κ, j ∈ Set.range besselFrame →
        ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j := by
  simp only [frameFixingSubgroup, Subgroup.mem_subgroupOf, mem_columnRowFixingSubgroup_iff,
    Set.notMem_empty, false_implies, implies_true, and_true]
  exact ⟨fun h i j hj ↦ h j hj i, fun h j hj i ↦ h i j hj⟩

/-- The elements of the unipotent Bessel group `U` that fix each vector of the frame. -/
def besselU0 : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  besselU ϱ T ⊓ frameFixingSubgroup ϱ T

@[simp] theorem mem_besselU0 {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ besselU0 ϱ T ↔ g ∈ besselU ϱ T ∧ g ∈ frameFixingSubgroup ϱ T := (Iff.rfl)

/-- The group `H_l` of the isometries of the split form of `T` that fix every basis vector of
floor `< l`. -/
def floorFixingSubgroup (l : ℕ) : Subgroup (unitaryGroupOf (splitGram ϱ T)) :=
  (columnRowFixingSubgroup R {j | besselFloor j < l} ∅).subgroupOf _

@[simp] theorem mem_floorFixingSubgroup {l : ℕ} {g : unitaryGroupOf (splitGram ϱ T)} :
    g ∈ floorFixingSubgroup ϱ T l ↔
      ∀ i j : BesselIndex ϱ κ, besselFloor j < l →
        ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j := by
  simp only [floorFixingSubgroup, Subgroup.mem_subgroupOf, mem_columnRowFixingSubgroup_iff,
    Set.mem_ofPred_eq, Set.notMem_empty, false_implies, implies_true, and_true]
  exact ⟨fun h i j hj ↦ h j hj i, fun h j hj i ↦ h i j hj⟩

theorem besselU0_le_besselU : besselU0 ϱ T ≤ besselU ϱ T := inf_le_left

theorem besselU0_le_frameFixingSubgroup : besselU0 ϱ T ≤ frameFixingSubgroup ϱ T := inf_le_right

theorem det_eq_one_of_mem_besselU {g : unitaryGroupOf (splitGram ϱ T)} (hg : g ∈ besselU ϱ T) :
    ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).det = 1 :=
  ((mem_besselU ϱ T).mp hg).det_eq_one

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
