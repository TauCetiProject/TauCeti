/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Hermitian.HyperbolicBasis
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Hyperbolic bases of the floors

Let `A` be a commutative ring with involution and `T` a matrix on a finite type `μ`. A
**hyperbolic basis** of `A^μ` for `T` (`TauCeti.HyperbolicBasis`) is a matrix `F` with as many
columns as rows whose columns have the Gram matrix `splitGram 1 (splitGram m 1)`: a first
hyperbolic pair, `m` more pairs and an orthonormal part indexed by `ι`. Its columns give frames
with the Gram relations of a `TauCeti.IsotropicSplitting T 1 (Fin 1 ⊕ Fin m)`, but in the order of
`TauCeti.splitGram`, the one in which the Gram matrix of `floorBasis` below comes out. An
`IsotropicSplitting` moreover assumes `T` hermitian and its core invertible; here `T` is arbitrary,
and it is then hermitian (`TauCeti.HyperbolicBasis.isHermitian`).

On `A^{SplitIndex ϱ μ}` with the split form `splitGram ϱ T`, let `V_b`, for `b ≤ ϱ`, be the span of
the middle block and the pairs `e_a`, `e*_a` with `b ≤ a`. The matrix `F.floorBasis ϱ b` has as
columns the vectors of `F`, extended by zero, and these pairs. Its Gram matrix again consists of
hyperbolic planes and the identity on `ι`. That its columns are a basis of `V_b` is not proved
here.

## Main definitions

* `TauCeti.HyperbolicBasis`: a hyperbolic basis of `A^μ` for `T`.
* `TauCeti.FloorIndex`, `TauCeti.FloorPairs`: the indices `a` of the pairs `e_a`, `e*_a` in
  `V_b`, and the indices of the hyperbolic pairs of `V_b` after the first.
* `TauCeti.HyperbolicBasis.floorIncl`, `TauCeti.HyperbolicBasis.floorOrder`: the indices of the
  coordinates of `V_b`, and the order of the columns of `F.floorBasis`.
* `TauCeti.HyperbolicBasis.middleVector`: a vector of `F`, extended by zero.
* `TauCeti.HyperbolicBasis.floorBasis`: the matrix of the vectors of `F` and the pairs `e_a`,
  `e*_a` with `b ≤ a`.
* `Fin.floorPairIncl`: the indices of `V_a`, as the pair `e_a`, `e*_a` around those of `V_{a+1}`.
* `Matrix.upperGram`: the Gram matrix of the basis vectors of floor at least `l`.

## Main results

* `TauCeti.nonempty_hyperbolicBasis_one`: the standard form of rank at least two has a hyperbolic
  basis when `-1 = star c * c` and `1 = τ + star τ`.
* `TauCeti.HyperbolicBasis.col_floorBasis`: the columns of `F.floorBasis ϱ b`, with a `simp` lemma
  for each kind of column.
* `TauCeti.HyperbolicBasis.floorBasis_apply_eq_zero`,
  `TauCeti.HyperbolicBasis.floorBasis_mulVec_apply_eq_zero`: for `b ≤ ϱ` these columns and their
  linear combinations lie in `V_b`.
* `TauCeti.HyperbolicBasis.gram_floorBasis`: the Gram matrix of `F.floorBasis ϱ b`.
* `TauCeti.HyperbolicBasis.star_middleVector_dotProduct_splitGram_mulVec_floorBasis_mulVec`:
  pairing with the first vector of `F` reads the last coordinate in the basis `F.floorBasis ϱ b`.
* `TauCeti.HyperbolicBasis.star_middleVector_vecMul_splitGram`: if the coordinate at the last frame
  vector `z` is the coefficient at the second vector of the first pair, this pairing reads the
  coordinate at `z`.
* `TauCeti.HyperbolicBasis.floorBasis_mem`: if `F` is integral, so is `F.floorBasis ϱ b`.
* `TauCeti.HyperbolicBasis.isUnit`, `TauCeti.HyperbolicBasis.isHermitian`: a matrix with a
  hyperbolic basis is invertible and hermitian.
* `TauCeti.HyperbolicBasis.exists_mul_eq_one`,
  `TauCeti.HyperbolicBasis.exists_splitGram_mul_eq_one`,
  `TauCeti.HyperbolicBasis.exists_det_eq`: over a subring stable under the involution, if the
  basis is integral, `T` and the split form have integral inverses; if `T` is integral too,
  `det T` is a unit of the subring.
* `Fin.floorPairIncl_injective`, `Fin.mem_range_floorPairIncl`: `a.floorPairIncl` enumerates the
  indices of `V_a` without repetition.
* `Fin.extend_floorPairIncl`: extension by zero along `a.floorPairIncl`, coordinate by coordinate.
* `Matrix.splitGram_submatrix_floorPairIncl`: in the order `a.floorPairIncl`, the split form on
  `V_a` is a hyperbolic plane plus the form on `V_{a+1}`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`, declarations
`New.Floors.HyperbolicBasis`, `New.Floors.FloorPairs`, `New.Floors.HyperbolicBasis.middleVector`,
`New.Floors.HyperbolicBasis.floorBasis`, `New.Floors.HyperbolicBasis.col_floorBasis` and
`New.Floors.HyperbolicBasis.gram_floorBasis`. `TauCeti.FloorIndex`,
`TauCeti.HyperbolicBasis.floorIncl` and `TauCeti.HyperbolicBasis.floorOrder` are the local
definitions of grh-lean's `floorBasis`. The first pair
of a hyperbolic basis is indexed as in `TauCeti.splitGram 1`, grh-lean's `inclMatrix A f` is
`(1 : Matrix _ _ A).submatrix id f`, and the field `modulus_det`, which concerns only volumes,
is left to the statements that need it. `Fin.floorPairIncl` and `Matrix.upperGram` are adapted from
`New.Floors.PlaceData.floorIndexEnum` and `New.Floors.PlaceData.upperGram` in
`grh/src/New/Spanning/Frames/Levels.lean`.
-/

public section

open Matrix Function

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A]

/-- A **hyperbolic basis** of `A^μ` for the Gram matrix `T`: a matrix with as many columns as
rows (`card_eq`) whose columns have Gram matrix `splitGram 1 (splitGram m 1)`, that is a first
hyperbolic pair, `m` more pairs and an orthonormal part indexed by `ι`. As this Gram matrix is
invertible, `basisMatrix` has a left inverse; as `A` is commutative and `card_eq` holds, it is
invertible, so its columns are a basis. -/
structure HyperbolicBasis {μ : Type*} [Fintype μ] (T : Matrix μ μ A) (ι : Type*) [Fintype ι]
    [DecidableEq ι] (m : ℕ) where
  /-- The matrix whose columns are the basis vectors. -/
  basisMatrix : Matrix μ (SplitIndex 1 (SplitIndex m ι)) A
  /-- The Gram matrix of the basis for `T`: `m + 1` hyperbolic planes and an orthonormal part. -/
  gram_eq : basisMatrixᴴ * T * basisMatrix = splitGram 1 (splitGram m (1 : Matrix ι ι A))
  /-- The number of basis vectors is the dimension. -/
  card_eq : Fintype.card μ = Fintype.card (SplitIndex 1 (SplitIndex m ι))

/-- When `star c * c = -1` and `τ + star τ = 1`, the standard form on `A^κ`, `#κ ≥ 2`, has a
hyperbolic basis: one hyperbolic pair and `#κ - 2` orthonormal vectors. -/
theorem nonempty_hyperbolicBasis_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : 2 ≤ Fintype.card κ) {c τ : A} (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    Nonempty (HyperbolicBasis (1 : Matrix κ κ A) (Fin (Fintype.card κ - 2)) 0) := by
  obtain ⟨B, hB⟩ := exists_conjTranspose_mul_eq_fromBlocks_hyperbolic hκ hc hτ
  -- put the two vectors of the hyperbolic pair first and last
  let col : SplitIndex 1 (SplitIndex 0 (Fin (Fintype.card κ - 2))) →
      Fin 2 ⊕ Fin (Fintype.card κ - 2) :=
    Sum.elim (fun _ ↦ .inl 0)
      (Sum.elim (Sum.elim Fin.elim0 (Sum.elim .inr Fin.elim0)) fun _ ↦ .inl 1)
  refine ⟨⟨B.submatrix id col, ?_, ?_⟩⟩
  · rw [Matrix.mul_one, conjTranspose_submatrix,
      ← submatrix_mul _ _ col id col Function.bijective_id, hB]
    ext (i | (i | i | i) | i) (j | (j | j | j) | j) <;>
      first
        | exact i.elim0
        | exact j.elim0
        | simp [col, splitGram, Matrix.one_apply, eq_iff_true_of_subsingleton]
  · simp
    omega

/-- The indices `a < ϱ` with `b ≤ a`: the hyperbolic pairs `e_a`, `e*_a` of the split form that
lie in `V_b`. -/
abbrev FloorIndex (ϱ b : ℕ) : Type := {a : Fin ϱ // b ≤ (a : ℕ)}

/-- The indices of the hyperbolic pairs of `V_b` after the first: `m` pairs of a hyperbolic basis
of the middle block, and the pairs `e_a`, `e*_a` with `b ≤ a`. -/
abbrev FloorPairs (ϱ b m : ℕ) : Type := Fin m ⊕ FloorIndex ϱ b

namespace HyperbolicBasis

/-! ### The indices of `V_b` -/

section Index

variable {μ ι : Type*} {m ϱ : ℕ} (b : ℕ)

variable (μ ϱ) in
/-- The indices of the coordinates of `V_b`: the middle block, then the `e_a` and the `e*_a` with
`b ≤ a`. -/
def floorIncl : μ ⊕ FloorIndex ϱ b ⊕ FloorIndex ϱ b → SplitIndex ϱ μ :=
  Sum.elim (fun i ↦ .inr (.inl i)) (Sum.elim (fun a ↦ .inl a.val) fun a ↦ .inr (.inr a.val))

@[simp]
theorem floorIncl_inl (i : μ) : floorIncl μ ϱ b (.inl i) = .inr (.inl i) := (rfl)

@[simp]
theorem floorIncl_inr_inl (a : FloorIndex ϱ b) : floorIncl μ ϱ b (.inr (.inl a)) = .inl a.val :=
  (rfl)

@[simp]
theorem floorIncl_inr_inr (a : FloorIndex ϱ b) :
    floorIncl μ ϱ b (.inr (.inr a)) = .inr (.inr a.val) := (rfl)

/-- `floorIncl μ ϱ b` enumerates the coordinates of `V_b` without repetition. -/
theorem floorIncl_injective : Injective (floorIncl μ ϱ b) := by
  rintro (i | a | a) (j | c | c) <;> simp [Subtype.ext_iff]

variable (ι m ϱ) in
/-- The order of the columns of `floorBasis`: the first pair of a hyperbolic basis of the middle
block encloses the first vectors of the other pairs, then the `e_a`, the orthonormal part, the
second vectors of the other pairs, and the `e*_a`. -/
def floorOrder : SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) ≃
    SplitIndex 1 (SplitIndex m ι) ⊕ FloorIndex ϱ b ⊕ FloorIndex ϱ b where
  toFun
    | .inl a => .inl (.inl a)
    | .inr (.inl (.inl (.inl c))) => .inl (.inr (.inl (.inl c)))
    | .inr (.inl (.inl (.inr a))) => .inr (.inl a)
    | .inr (.inl (.inr (.inl i))) => .inl (.inr (.inl (.inr (.inl i))))
    | .inr (.inl (.inr (.inr (.inl c)))) => .inl (.inr (.inl (.inr (.inr c))))
    | .inr (.inl (.inr (.inr (.inr a)))) => .inr (.inr a)
    | .inr (.inr a) => .inl (.inr (.inr a))
  invFun
    | .inl (.inl a) => .inl a
    | .inl (.inr (.inl (.inl c))) => .inr (.inl (.inl (.inl c)))
    | .inl (.inr (.inl (.inr (.inl i)))) => .inr (.inl (.inr (.inl i)))
    | .inl (.inr (.inl (.inr (.inr c)))) => .inr (.inl (.inr (.inr (.inl c))))
    | .inl (.inr (.inr a)) => .inr (.inr a)
    | .inr (.inl a) => .inr (.inl (.inl (.inr a)))
    | .inr (.inr a) => .inr (.inl (.inr (.inr (.inr a))))
  left_inv := by rintro (_ | ((_ | _) | _ | _ | _) | _) <;> rfl
  right_inv := by rintro ((_ | (_ | _ | _) | _) | _ | _) <;> rfl

@[simp]
theorem floorOrder_first (a : Fin 1) :
    floorOrder ι m ϱ b (.inl a) = .inl (.inl a) := (rfl)

@[simp]
theorem floorOrder_left (c : Fin m) :
    floorOrder ι m ϱ b (.inr (.inl (.inl (.inl c)))) = .inl (.inr (.inl (.inl c))) := (rfl)

@[simp]
theorem floorOrder_e (a : FloorIndex ϱ b) :
    floorOrder ι m ϱ b (.inr (.inl (.inl (.inr a)))) = .inr (.inl a) := (rfl)

@[simp]
theorem floorOrder_core (i : ι) :
    floorOrder ι m ϱ b (.inr (.inl (.inr (.inl i)))) = .inl (.inr (.inl (.inr (.inl i)))) := (rfl)

@[simp]
theorem floorOrder_right (c : Fin m) :
    floorOrder ι m ϱ b (.inr (.inl (.inr (.inr (.inl c))))) =
      .inl (.inr (.inl (.inr (.inr c)))) := (rfl)

@[simp]
theorem floorOrder_eStar (a : FloorIndex ϱ b) :
    floorOrder ι m ϱ b (.inr (.inl (.inr (.inr (.inr a))))) = .inr (.inr a) := (rfl)

@[simp]
theorem floorOrder_last (a : Fin 1) :
    floorOrder ι m ϱ b (.inr (.inr a)) = .inl (.inr (.inr a)) := (rfl)

@[simp]
theorem floorOrder_symm_first (a : Fin 1) :
    (floorOrder ι m ϱ b).symm (.inl (.inl a)) = .inl a := (rfl)

@[simp]
theorem floorOrder_symm_left (c : Fin m) :
    (floorOrder ι m ϱ b).symm (.inl (.inr (.inl (.inl c)))) = .inr (.inl (.inl (.inl c))) := (rfl)

@[simp]
theorem floorOrder_symm_e (a : FloorIndex ϱ b) :
    (floorOrder ι m ϱ b).symm (.inr (.inl a)) = .inr (.inl (.inl (.inr a))) := (rfl)

@[simp]
theorem floorOrder_symm_core (i : ι) :
    (floorOrder ι m ϱ b).symm (.inl (.inr (.inl (.inr (.inl i))))) =
      .inr (.inl (.inr (.inl i))) := (rfl)

@[simp]
theorem floorOrder_symm_right (c : Fin m) :
    (floorOrder ι m ϱ b).symm (.inl (.inr (.inl (.inr (.inr c))))) =
      .inr (.inl (.inr (.inr (.inl c)))) := (rfl)

@[simp]
theorem floorOrder_symm_eStar (a : FloorIndex ϱ b) :
    (floorOrder ι m ϱ b).symm (.inr (.inr a)) = .inr (.inl (.inr (.inr (.inr a)))) := (rfl)

@[simp]
theorem floorOrder_symm_last (a : Fin 1) :
    (floorOrder ι m ϱ b).symm (.inl (.inr (.inr a))) = .inr (.inr a) := (rfl)

end Index

/-! ### The matrix of the vectors of `V_b` -/

variable {μ ι : Type*} [Fintype μ] [Fintype ι] [DecidableEq ι] {T : Matrix μ μ A} {m ϱ : ℕ}
  (F : HyperbolicBasis T ι m) (b : ℕ)

/-- The vector of index `j` of the basis `F` of the middle block, extended by zero to the
coordinates of the `e_a` and the `e*_a`. -/
def middleVector (j : SplitIndex 1 (SplitIndex m ι)) : SplitIndex ϱ μ → A :=
  Sum.elim 0 (Sum.elim (F.basisMatrix · j) 0)

@[simp]
theorem middleVector_inl (j : SplitIndex 1 (SplitIndex m ι)) (a : Fin ϱ) :
    F.middleVector (ϱ := ϱ) j (.inl a) = 0 := (rfl)

@[simp]
theorem middleVector_inr_inl (j : SplitIndex 1 (SplitIndex m ι)) (i : μ) :
    F.middleVector (ϱ := ϱ) j (.inr (.inl i)) = F.basisMatrix i j := (rfl)

@[simp]
theorem middleVector_inr_inr (j : SplitIndex 1 (SplitIndex m ι)) (a : Fin ϱ) :
    F.middleVector (ϱ := ϱ) j (.inr (.inr a)) = 0 := (rfl)

variable [DecidableEq μ]

variable (ϱ) in
/-- The matrix whose columns are the vectors of the basis `F` of the middle block, extended by
zero, and the pairs `e_a`, `e*_a` with `b ≤ a`: the block matrix of `F.basisMatrix` and the
identity on these pairs, with its rows placed among the indices of the split form and its columns
reordered by `floorOrder`. Its Gram matrix is computed in `gram_floorBasis`. -/
def floorBasis :
    Matrix (SplitIndex ϱ μ) (SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m)) A :=
  ((1 : Matrix (SplitIndex ϱ μ) _ A).submatrix id (floorIncl μ ϱ b) *
    fromBlocks F.basisMatrix 0 0 1).submatrix id (floorOrder ι m ϱ b)

/-- The matrix `F.floorBasis ϱ b` as a product: the block matrix of `F.basisMatrix` and the identity
on the pairs `e_a`, `e*_a` with `b ≤ a`, its rows placed by `floorIncl` and its columns reordered by
`floorOrder`. -/
theorem floorBasis_def : F.floorBasis ϱ b =
    ((1 : Matrix (SplitIndex ϱ μ) _ A).submatrix id (floorIncl μ ϱ b) *
      fromBlocks F.basisMatrix 0 0 1).submatrix id (floorOrder ι m ϱ b) := (rfl)

/-- The column `j` of `F.floorBasis ϱ b` is the vector of `F` or the basis vector `e_a`, `e*_a`
that `floorOrder` puts in place `j`. The `simp` lemmas below evaluate it on each kind of index. -/
theorem col_floorBasis (j : SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m)) :
    (F.floorBasis ϱ b).col j =
      Sum.elim F.middleVector (fun a ↦ Pi.single (floorIncl μ ϱ b (.inr a)) 1)
        (floorOrder ι m ϱ b j) := by
  have h_sum (k : Fin ϱ) (a : FloorIndex ϱ b) :
      (∑ x : FloorIndex ϱ b, if k = ↑x then if (x : Fin ϱ) = ↑a then (1 : A) else 0 else 0) =
        if k = ↑a then 1 else 0 := by
    rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [Subtype.coe_ne_coe.2 hx]) (by simp)]
    simp
  ext k
  rw [floorBasis, col_apply, submatrix_apply, id]
  generalize floorOrder ι m ϱ b j = j'
  rcases j' with j' | a | a <;> rcases k with k | k | k <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, Fintype.sum_sum_type,
      Subtype.ext_iff, h_sum]

@[simp]
theorem col_floorBasis_first (a : Fin 1) :
    (F.floorBasis ϱ b).col (.inl a) = F.middleVector (.inl a) := by
  simp [col_floorBasis]

@[simp]
theorem col_floorBasis_left (c : Fin m) :
    (F.floorBasis ϱ b).col (.inr (.inl (.inl (.inl c)))) =
      F.middleVector (.inr (.inl (.inl c))) := by
  simp [col_floorBasis]

@[simp]
theorem col_floorBasis_e (a : FloorIndex ϱ b) :
    (F.floorBasis ϱ b).col (.inr (.inl (.inl (.inr a)))) = Pi.single (.inl a.val) 1 := by
  simp [col_floorBasis]

@[simp]
theorem col_floorBasis_core (i : ι) :
    (F.floorBasis ϱ b).col (.inr (.inl (.inr (.inl i)))) =
      F.middleVector (.inr (.inl (.inr (.inl i)))) := by
  simp [col_floorBasis]

@[simp]
theorem col_floorBasis_right (c : Fin m) :
    (F.floorBasis ϱ b).col (.inr (.inl (.inr (.inr (.inl c))))) =
      F.middleVector (.inr (.inl (.inr (.inr c)))) := by
  simp [col_floorBasis]

@[simp]
theorem col_floorBasis_eStar (a : FloorIndex ϱ b) :
    (F.floorBasis ϱ b).col (.inr (.inl (.inr (.inr (.inr a))))) =
      Pi.single (.inr (.inr a.val)) 1 := by
  simp [col_floorBasis]

@[simp]
theorem col_floorBasis_last (a : Fin 1) :
    (F.floorBasis ϱ b).col (.inr (.inr a)) = F.middleVector (.inr (.inr a)) := by
  simp [col_floorBasis]

/-- For `b ≤ ϱ` the columns of `F.floorBasis ϱ b` lie in `V_b`: their coordinates of floor below
`b` vanish. -/
theorem floorBasis_apply_eq_zero {b : ℕ} (hb : b ≤ ϱ) {i : SplitIndex ϱ μ}
    (hi : splitFloor i < b) (j : SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m)) :
    F.floorBasis ϱ b i j = 0 := by
  have h_ne {a : Fin ϱ} (ha : (a : ℕ) < b) (c : FloorIndex ϱ b) : a ≠ c.val := by
    rintro rfl
    exact absurd c.property ha.not_ge
  refine (Matrix.col_apply ..).symm.trans ?_
  rw [F.col_floorBasis]
  generalize floorOrder ι m ϱ b j = j'
  rcases i with a | i | a
  · have := h_ne (by simpa using hi)
    rcases j' with j' | c | c <;> simp [this]
  · exact absurd hb (by simpa using hi)
  · have := h_ne (by simpa using hi)
    rcases j' with j' | c | c <;> simp [this]

/-- For `b ≤ ϱ` the matrix `F.floorBasis ϱ b` takes values in `V_b`: the coordinates of floor below
`b` vanish. -/
theorem floorBasis_mulVec_apply_eq_zero {b : ℕ} (hb : b ≤ ϱ)
    (x : SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) → A) {i : SplitIndex ϱ μ}
    (hi : splitFloor i < b) : (F.floorBasis ϱ b *ᵥ x) i = 0 :=
  Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_left (F.floorBasis_apply_eq_zero hb hi j) _

/-- The Gram matrix of `F.floorBasis ϱ b` for the split form consists of a hyperbolic plane for
the first pair, one for each pair indexed by `FloorPairs ϱ b m`, and an orthonormal part indexed
by `ι`. -/
theorem gram_floorBasis :
    (F.floorBasis ϱ b)ᴴ * splitGram ϱ T * F.floorBasis ϱ b =
      splitGram 1 (hyperbolicGram (FloorPairs ϱ b m) (1 : Matrix ι ι A)) := by
  -- on the coordinates of `V_b` the form is `T` plus hyperbolic planes; `F.gram_eq` handles `T`
  have h_block : ((1 : Matrix (SplitIndex ϱ μ) _ A).submatrix id (floorIncl μ ϱ b))ᴴ *
      splitGram ϱ T * (1 : Matrix (SplitIndex ϱ μ) _ A).submatrix id (floorIncl μ ϱ b) =
        fromBlocks T 0 0 (fromBlocks 0 1 1 0) := by
    rw [conjTranspose_submatrix_id_mul_mul_submatrix_id, conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]
    ext (i | a | a) (j | c | c) <;> simp [Matrix.one_apply, Subtype.ext_iff]
  rw [floorBasis, conjTranspose_submatrix_id_mul_mul_submatrix_id, conjTranspose_mul,
    Matrix.mul_assoc _ _ (splitGram ϱ T), ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (submatrix _ _ _), h_block, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_zero, conjTranspose_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.one_mul, Matrix.mul_one, F.gram_eq]
  ext (a | ((c | a) | i | c | a) | a) (a' | ((c' | a') | i' | c' | a') | a') <;>
    simp [Matrix.one_apply, Subtype.ext_iff]

/-- With `G` the Gram matrix of the basis and `B` the basis matrix, `B G Bᴴ T = 1`, since
`Bᴴ T B = G` and `G² = 1`. -/
theorem basisMatrix_mul_splitGram_mul_conjTranspose_mul (F : HyperbolicBasis T ι m) :
    F.basisMatrix * (splitGram 1 (splitGram m (1 : Matrix ι ι A)) * F.basisMatrixᴴ * T) = 1 := by
  have hG : splitGram 1 (splitGram m (1 : Matrix ι ι A)) *
      splitGram 1 (splitGram m (1 : Matrix ι ι A)) = 1 := by
    simp [splitGram_mul_splitGram, fromBlocks_one]
  refine (mul_eq_one_comm_of_card_eq _ _ _ F.card_eq.symm).1 ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ T, F.gram_eq, hG]

/-- A matrix that has a hyperbolic basis is invertible. -/
theorem isUnit (F : HyperbolicBasis T ι m) : IsUnit T := by
  have h := F.basisMatrix_mul_splitGram_mul_conjTranspose_mul
  rw [← Matrix.mul_assoc] at h
  exact IsUnit.of_mul_eq_one_right _ h

omit [DecidableEq μ] in
/-- A matrix that has a hyperbolic basis is hermitian: the Gram matrix `G` of the basis squares to
`1`, which exhibits `T⁻¹` as `B G Bᴴ` for the basis matrix `B`. -/
theorem isHermitian (F : HyperbolicBasis T ι m) : T.IsHermitian := by
  classical
  have hG : (splitGram 1 (splitGram m (1 : Matrix ι ι A))).IsHermitian :=
    isHermitian_hyperbolicGram (isHermitian_hyperbolicGram isHermitian_one)
  have h : F.basisMatrix * splitGram 1 (splitGram m (1 : Matrix ι ι A)) * F.basisMatrixᴴ * T = 1 :=
    by simpa only [Matrix.mul_assoc] using F.basisMatrix_mul_splitGram_mul_conjTranspose_mul
  have hH : (F.basisMatrix * splitGram 1 (splitGram m (1 : Matrix ι ι A)) *
      F.basisMatrixᴴ).IsHermitian := by
    simpa using isHermitian_conjTranspose_mul_mul F.basisMatrixᴴ hG
  rw [← Matrix.inv_eq_right_inv h]
  exact hH.inv

/-- If `T` has a hyperbolic basis with entries in a subring `O` stable under the involution, then
`T` has an inverse with entries in `O`: `B G Bᴴ`, for the basis matrix `B` and the Gram matrix `G`
of the basis. -/
theorem exists_mul_eq_one {O : Subring A} (hO : ∀ x ∈ O, star x ∈ O) (F : HyperbolicBasis T ι m)
    (hF : ∀ i j, F.basisMatrix i j ∈ O) : ∃ N ∈ O.matrix, T * N = 1 := by
  have hG : splitGram 1 (splitGram m (1 : Matrix ι ι A)) ∈ O.matrix :=
    hyperbolicGram_mem_matrix (hyperbolicGram_mem_matrix (one_mem _))
  refine ⟨F.basisMatrix * (splitGram 1 (splitGram m (1 : Matrix ι ι A)) * F.basisMatrixᴴ),
    Subring.mem_matrix.2 (Matrix.mul_apply_mem hF (Matrix.mul_apply_mem (Subring.mem_matrix.1 hG)
      fun k l ↦ hO _ (hF l k))), mul_eq_one_comm.1 ?_⟩
  simpa only [Matrix.mul_assoc] using F.basisMatrix_mul_splitGram_mul_conjTranspose_mul

/-- If `T` has a hyperbolic basis with entries in a subring `O` stable under the involution, then
the split form `splitGram ϱ T` has an inverse with entries in `O`. -/
theorem exists_splitGram_mul_eq_one {O : Subring A} (hO : ∀ x ∈ O, star x ∈ O)
    (F : HyperbolicBasis T ι m) (hF : ∀ i j, F.basisMatrix i j ∈ O) :
    ∃ V ∈ O.matrix, splitGram ϱ T * V = 1 := by
  obtain ⟨N, hN, hTN⟩ := F.exists_mul_eq_one hO hF
  refine ⟨splitGram ϱ N, hyperbolicGram_mem_matrix hN, ?_⟩
  rw [splitGram_mul_splitGram, hTN]
  simp [fromBlocks_one]

/-- If `T` has entries in a subring `O` stable under the involution, and a hyperbolic basis with
entries in `O`, then `det T` is a unit of `O`. -/
theorem exists_det_eq {O : Subring A} (hO : ∀ x ∈ O, star x ∈ O) (F : HyperbolicBasis T ι m)
    (hF : ∀ i j, F.basisMatrix i j ∈ O) (hT : T ∈ O.matrix) : ∃ u : Oˣ, T.det = ((u : O) : A) := by
  have h_det (M : Matrix μ μ A) (hM : M ∈ O.matrix) : M.det ∈ O :=
    mem_subalgebraOfSubring.1 (Subalgebra.det_mem (S := subalgebraOfSubring O)
      (Subalgebra.mem_matrix.2 fun i j ↦ mem_subalgebraOfSubring.2 (Subring.mem_matrix.1 hM i j)))
  obtain ⟨N, hN, hTN⟩ := F.exists_mul_eq_one hO hF
  have h := congrArg det hTN
  rw [det_mul, det_one] at h
  -- `det N` is the inverse of `det T` in `O`
  exact ⟨⟨⟨T.det, h_det T hT⟩, ⟨N.det, h_det N hN⟩, Subtype.ext h,
    Subtype.ext ((mul_comm _ _).trans h)⟩, rfl⟩

/-- An integral hyperbolic basis gives integral floor bases. -/
theorem floorBasis_mem {O : Subring A} (hF : ∀ i j, F.basisMatrix i j ∈ O) (b : ℕ) (i j) :
    F.floorBasis ϱ b i j ∈ O := by
  rw [floorBasis_def, submatrix_apply]
  refine Matrix.mul_apply_mem (fun i k ↦ ?_) (fun k j ↦ ?_) _ _
  · rw [submatrix_apply]
    exact Subring.mem_matrix.1 (one_mem _) _ _
  rcases k with k | k <;> rcases j with j | j
  · rw [fromBlocks_apply₁₁]
    exact hF k j
  · rw [fromBlocks_apply₁₂, Matrix.zero_apply]
    exact O.zero_mem
  · rw [fromBlocks_apply₂₁, Matrix.zero_apply]
    exact O.zero_mem
  · rw [fromBlocks_apply₂₂]
    exact Subring.mem_matrix.1 (one_mem _) _ _

/-! ### Pairing with the first basis vector -/

section Pairing

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A}
  (B : HyperbolicBasis T ι m)

/-- If the coordinate at `z` of a vector is its coefficient at the second vector of the first pair
of `B`, then pairing with the first vector of this pair reads the coordinate at `z`. -/
theorem star_col_vecMul_eq_single
    (hz : B.basisMatrix (.inr ()) = Pi.single (.inr (.inr 0)) 1) :
    star (B.basisMatrix.col (.inl 0)) ᵥ* T = Pi.single (.inr ()) 1 := by
  -- the claim holds for the vectors `B x`, by the first row of the Gram matrix
  have h_basis (x : SplitIndex 1 (SplitIndex m ι) → A) :
      star (B.basisMatrix.col (.inl 0)) ⬝ᵥ T *ᵥ (B.basisMatrix *ᵥ x) =
        (B.basisMatrix *ᵥ x) (.inr ()) := by
    rw [← mulVec_single_one, ← star_dotProduct_conjTranspose_mul_mul_mulVec, B.gram_eq,
      star_single_inl_dotProduct_splitGram_mulVec]
    simp [mulVec, hz]
  -- every vector has this form, since the basis matrix has a right inverse
  ext i
  have h := h_basis ((splitGram 1 (splitGram m (1 : Matrix ι ι A)) * B.basisMatrixᴴ * T) *ᵥ
    Pi.single i 1)
  rw [mulVec_mulVec _ B.basisMatrix, B.basisMatrix_mul_splitGram_mul_conjTranspose_mul, one_mulVec,
    dotProduct_mulVec, dotProduct_single_one] at h
  rw [h, Pi.single_comm]

/-- If the coordinate at the last frame vector `z` of a vector of the middle block is its
coefficient at the second vector of the first pair of `B`, then pairing with the first vector of
this pair, extended by zero, reads the coordinate at `z` in the split form. -/
theorem star_middleVector_vecMul_splitGram
    (hz : B.basisMatrix (.inr ()) = Pi.single (.inr (.inr 0)) 1) :
    star (B.middleVector (ϱ := ϱ) (.inl 0)) ᵥ* splitGram ϱ T =
      Pi.single (besselFrame (Fin.last ϱ)) 1 := by
  have h := B.star_col_vecMul_eq_single hz
  ext (a | i | a)
  · rw [vecMul_splitGram_apply_inl]
    simp [BesselIndex.z]
  · have hi := congrFun h i
    simpa [vecMul, dotProduct, splitGram, Fintype.sum_sum_type, BesselIndex.z, Pi.single_apply]
      using hi
  · rw [vecMul_splitGram_apply_eStar]
    simp [BesselIndex.z]

omit [DecidableEq κ] in
/-- If the coordinate at `z` is the coefficient at the second vector of the first pair of `B`, the
first vector `u` of this pair satisfies `h(u, x) = x_z` for all `x`. -/
theorem star_middleVector_dotProduct_splitGram_mulVec
    (hz : B.basisMatrix (.inr ()) = Pi.single (.inr (.inr 0)) 1) (x : BesselIndex ϱ κ → A) :
    star (B.middleVector (ϱ := ϱ) (.inl 0)) ⬝ᵥ splitGram ϱ T *ᵥ x =
      x (besselFrame (Fin.last ϱ)) := by
  classical
  rw [dotProduct_mulVec, B.star_middleVector_vecMul_splitGram hz, single_one_dotProduct]

omit [DecidableEq κ] in
/-- If the coordinate at `z` is the coefficient at the second vector of the first pair of `B`, the
first vector of this pair has coordinate `0` at `z`. -/
theorem middleVector_besselFrame_last
    (hz : B.basisMatrix (.inr ()) = Pi.single (.inr (.inr 0)) 1) :
    B.middleVector (ϱ := ϱ) (.inl 0) (besselFrame (Fin.last ϱ)) = 0 := by
  simpa [BesselIndex.z] using congrFun hz (.inl 0)

/-- Pairing with the first vector of the floor basis reads the last coordinate in this basis. -/
theorem star_middleVector_dotProduct_splitGram_mulVec_floorBasis_mulVec (b : ℕ)
    (x : SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) → A) :
    star (B.middleVector (ϱ := ϱ) (.inl 0)) ⬝ᵥ splitGram ϱ T *ᵥ (B.floorBasis ϱ b *ᵥ x) =
      x (.inr (.inr 0)) := by
  classical
  rw [← B.col_floorBasis_first (ϱ := ϱ) b 0, ← mulVec_single_one,
    ← star_dotProduct_conjTranspose_mul_mul_mulVec, B.gram_floorBasis,
    Pi.star_single, star_one, single_one_dotProduct, splitGram_mulVec_apply_inl]

end Pairing

end HyperbolicBasis

end TauCeti

namespace Fin

open TauCeti

variable {μ : Type*} {ϱ : ℕ}

/-- The basis indices of `V_a`: the pair `e_a`, `e*_a` around the indices of `V_{a+1}`. -/
def floorPairIncl (a : Fin ϱ) :
    SplitIndex 1 {i : SplitIndex ϱ μ // (a : ℕ) + 1 ≤ splitFloor i} → SplitIndex ϱ μ :=
  Sum.elim (fun _ ↦ .inl a) (Sum.elim Subtype.val fun _ ↦ .inr (.inr a))

@[simp]
theorem floorPairIncl_inl (a : Fin ϱ) (c : Fin 1) : a.floorPairIncl (μ := μ) (.inl c) = .inl a :=
  (rfl)

@[simp]
theorem floorPairIncl_inr_inl (a : Fin ϱ)
    (i : {i : SplitIndex ϱ μ // (a : ℕ) + 1 ≤ splitFloor i}) :
    a.floorPairIncl (.inr (.inl i)) = i := (rfl)

@[simp]
theorem floorPairIncl_inr_inr (a : Fin ϱ) (c : Fin 1) :
    a.floorPairIncl (μ := μ) (.inr (.inr c)) = .inr (.inr a) := (rfl)

/-- `a.floorPairIncl` is injective: the indices of `V_{a+1}` have floor above `a`, so they are
neither `e_a` nor `e*_a`. -/
theorem floorPairIncl_injective (a : Fin ϱ) : Injective (a.floorPairIncl (μ := μ)) := by
  refine Sum.elim_injective.mpr ⟨injective_of_subsingleton _,
    Sum.elim_injective.mpr ⟨Subtype.val_injective, injective_of_subsingleton _, ?_⟩, ?_⟩
  · -- an index of `V_{a+1}` is not `e*_a`
    rintro ⟨i, hi⟩ _ rfl
    simp at hi
  · -- `e_a` is neither an index of `V_{a+1}` nor `e*_a`
    rintro _ (⟨i, hi⟩ | _) h
    · simp only [Sum.elim_inl] at h
      subst h
      simp at hi
    · simp at h

/-- The indices in the range of `a.floorPairIncl` are those of the basis vectors of `V_a`. -/
theorem mem_range_floorPairIncl (a : Fin ϱ) (i : SplitIndex ϱ μ) :
    i ∈ Set.range a.floorPairIncl ↔ (a : ℕ) ≤ splitFloor i := by
  rcases i with c | j | c <;> simp [floorPairIncl, Fin.ext_iff] <;> omega

/-- Extension by zero along `a.floorPairIncl`: the coordinate at `e*_a`, the extension of the
coordinates of `V_{a+1}`, and the coordinate at `e_a`. -/
theorem extend_floorPairIncl {A : Type*} [Semiring A] [DecidableEq μ] (a : Fin ϱ)
    (x : SplitIndex 1 {i : SplitIndex ϱ μ // (a : ℕ) + 1 ≤ splitFloor i} → A) :
    Function.extend a.floorPairIncl x 0 = x (.inr (.inr 0)) • Pi.single (.inr (.inr a)) 1 +
      Function.extend Subtype.val (fun i ↦ x (.inr (.inl i))) 0 +
        x (.inl 0) • Pi.single (.inl a) 1 := by
  ext i
  by_cases hi : i ∈ Set.range a.floorPairIncl
  · obtain ⟨k, rfl⟩ := hi
    rw [a.floorPairIncl_injective.extend_apply]
    rcases k with c | ⟨j, hj⟩ | c
    · rw [Subsingleton.elim c 0]
      simp
    · rw [floorPairIncl_inr_inl, Pi.add_apply, Pi.add_apply,
        Subtype.val_injective.extend_apply _ _ ⟨j, hj⟩]
      have h1 : (Pi.single (.inr (.inr a)) 1 : SplitIndex ϱ μ → A) j = 0 :=
        Pi.single_eq_of_ne (by rintro rfl; simp at hj) _
      have h2 : (Pi.single (.inl a) 1 : SplitIndex ϱ μ → A) j = 0 :=
        Pi.single_eq_of_ne (by rintro rfl; simp at hj) _
      simp [h1, h2]
    · rw [Subsingleton.elim c 0]
      simp
  · rw [Function.extend_apply' _ _ _ hi]
    rw [mem_range_floorPairIncl] at hi
    rw [Pi.add_apply, Pi.add_apply,
      Function.extend_val_apply' (p := fun j ↦ (a : ℕ) + 1 ≤ splitFloor j) (by omega)]
    rcases i with c | j | c <;> simp_all [Pi.single_apply, Fin.ext_iff] <;> omega

end Fin

namespace Matrix

open TauCeti

variable {A : Type*} [Zero A] [One A] {μ : Type*} (T : Matrix μ μ A)

/-- The Gram matrix of the basis vectors of floor at least `l`. -/
abbrev upperGram (ϱ l : ℕ) :
    Matrix {i : SplitIndex ϱ μ // l ≤ splitFloor i} {i : SplitIndex ϱ μ // l ≤ splitFloor i} A :=
  (splitGram ϱ T).submatrix Subtype.val Subtype.val

/-- In the order `a.floorPairIncl`, the split form on `V_a` is a hyperbolic plane plus the form on
`V_{a+1}`. -/
theorem splitGram_submatrix_floorPairIncl {ϱ : ℕ} (a : Fin ϱ) :
    (splitGram ϱ T).submatrix a.floorPairIncl a.floorPairIncl =
      splitGram 1 (T.upperGram ϱ (a + 1)) := by
  simp [Fin.floorPairIncl, ← ext_iff, Matrix.one_apply]

end Matrix
