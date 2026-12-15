/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic

/-!
# Hyperbolic bases of the floors

Let `A` be a commutative ring with involution and `T` a matrix on a finite type `μ`. A
**hyperbolic basis** of `A^μ` for `T` (`TauCeti.HyperbolicBasis`) is a matrix `F` with as many
columns as rows whose columns have the Gram matrix `splitGram 1 (splitGram m 1)`: a first
hyperbolic pair, `m` more pairs and an orthonormal part indexed by `ι`. It carries the data of a
`TauCeti.IsotropicSplitting` of `T` over
the identity, with its columns in the order of `TauCeti.splitGram`, and without assuming `T`
hermitian; this order is the one in which the Gram matrix of `floorBasis` below comes out.

On `A^{SplitIndex ϱ μ}` with the split form `splitGram ϱ T`, for `b ≤ ϱ` the basis vectors of
floor at least `b` are the middle block and the pairs `e_a`, `e*_a` with `b ≤ a`. Together with
`F` these pairs form a hyperbolic basis `F.floorBasis ϱ b` of this subspace `V_b`, whose Gram
matrix again consists of hyperbolic planes and an orthonormal part.

## Main definitions

* `TauCeti.HyperbolicBasis`: a hyperbolic basis of `A^μ` for `T`.
* `TauCeti.FloorIndex`, `TauCeti.FloorPairs`: the indices `a` of the pairs `e_a`, `e*_a` in
  `V_b`, and the indices of the hyperbolic pairs of `V_b` after the first.
* `TauCeti.HyperbolicBasis.floorIncl`, `TauCeti.HyperbolicBasis.floorOrder`: the basis indices
  of `V_b`, and the order of the vectors of `F.floorBasis`.
* `TauCeti.HyperbolicBasis.middleVector`: a vector of `F`, extended by zero.
* `TauCeti.HyperbolicBasis.floorBasis`: the hyperbolic basis of `V_b` built from `F`.

## Main results

* `TauCeti.conjTranspose_one_submatrix_mul_mul_one_submatrix`: the Gram matrix of standard basis
  vectors.
* `TauCeti.HyperbolicBasis.col_floorBasis`: the columns of `F.floorBasis ϱ b`.
* `TauCeti.HyperbolicBasis.gram_floorBasis`: the Gram matrix of `F.floorBasis ϱ b`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`, declarations
`New.Floors.HyperbolicBasis`, `New.Floors.FloorPairs`, `New.Floors.HyperbolicBasis.middleVector`,
`New.Floors.HyperbolicBasis.floorBasis`, `New.Floors.HyperbolicBasis.col_floorBasis`,
`New.Floors.HyperbolicBasis.gram_floorBasis` and `New.Floors.gram_inclMatrix`, and of
`gram_mul` in `grh/src/Lib/General/Groups/CongruenceSubgroups.lean`. `TauCeti.FloorIndex`,
`TauCeti.HyperbolicBasis.floorIncl` and `TauCeti.HyperbolicBasis.floorOrder` are the local
definitions of grh-lean's `floorBasis`. The first pair
of a hyperbolic basis is indexed as in `TauCeti.splitGram 1`, grh-lean's `inclMatrix A f` is
`(1 : Matrix _ _ A).submatrix id f`, and the field `modulus_det`, which concerns only volumes,
is left to the statements that need it.
-/

public section

open Matrix Function

namespace TauCeti

/-! ### Standard basis vectors and reindexing -/

section Gram

variable {A : Type*} [Semiring A] [StarRing A]

/-- The Gram matrix of the standard basis vectors `e_(g j)` for `J` is the submatrix of `J` on
the indices `g j`. -/
theorem conjTranspose_one_submatrix_mul_mul_one_submatrix {k n : Type*} [Fintype k] [DecidableEq k]
    (g : n → k) (J : Matrix k k A) :
    ((1 : Matrix k k A).submatrix id g)ᴴ * J * (1 : Matrix k k A).submatrix id g =
      J.submatrix g g := by
  have h₁ := one_submatrix_mul g (Equiv.refl k) J
  have h₂ := mul_submatrix_one (Equiv.refl k) g (J.submatrix g id)
  simp only [Equiv.coe_refl, Equiv.refl_symm, id_comp] at h₁ h₂
  rw [conjTranspose_submatrix, conjTranspose_one, h₁, h₂, submatrix_submatrix]
  rfl

/-- The Gram matrix of `XY` for `J` is `Yᴴ (Xᴴ J X) Y`. -/
private theorem gram_mul {k l c : Type*} [Fintype k] [Fintype l] (X : Matrix k l A)
    (J : Matrix k k A) (Y : Matrix l c A) : (X * Y)ᴴ * J * (X * Y) = Yᴴ * (Xᴴ * J * X) * Y := by
  simp [Matrix.mul_assoc]

end Gram

/-! ### Hyperbolic bases -/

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

/-- The indices `a < ϱ` with `b ≤ a`: the hyperbolic pairs `e_a`, `e*_a` of the split form that
lie in `V_b`. -/
abbrev FloorIndex (ϱ b : ℕ) : Type := {a : Fin ϱ // b ≤ (a : ℕ)}

/-- The indices of the hyperbolic pairs of `V_b` after the first: `m` pairs of a hyperbolic basis
of the middle block, and the pairs `e_a`, `e*_a` with `b ≤ a`. -/
abbrev FloorPairs (ϱ b m : ℕ) : Type := Fin m ⊕ FloorIndex ϱ b

namespace HyperbolicBasis

variable {μ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  {T : Matrix μ μ A} {m ϱ : ℕ} (F : HyperbolicBasis T ι m) (b : ℕ)

/-- The vector of index `j` of the basis `F` of the middle block, extended by zero to the
coordinates of the `e_a` and the `e*_a`. -/
def middleVector (j : SplitIndex 1 (SplitIndex m ι)) : SplitIndex ϱ μ → A :=
  Sum.elim 0 (Sum.elim (F.basisMatrix · j) 0)

variable (μ ϱ) in
/-- The basis indices of `V_b`: the middle block, then the `e_a` and the `e*_a` with `b ≤ a`. -/
def floorIncl : μ ⊕ FloorIndex ϱ b ⊕ FloorIndex ϱ b → SplitIndex ϱ μ :=
  Sum.elim (fun i ↦ .inr (.inl i)) (Sum.elim (fun a ↦ .inl a.val) fun a ↦ .inr (.inr a.val))

variable (ι m ϱ) in
/-- The order of the basis of `V_b`: the first pair of a hyperbolic basis of the middle block
encloses the first vectors of the other pairs, then the `e_a`, the orthonormal part, the second
vectors of the other pairs, and the `e*_a`. -/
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

variable (ϱ) in
/-- The basis of `V_b` (for `b ≤ ϱ`) made of the basis `F` of the middle block and the pairs
`e_a`, `e*_a` with `b ≤ a`, as the columns of a matrix: the block matrix of `F.basisMatrix` and
the identity on these pairs, with its rows placed among the basis indices and its columns
reordered. -/
def floorBasis :
    Matrix (SplitIndex ϱ μ) (SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m)) A :=
  ((1 : Matrix (SplitIndex ϱ μ) _ A).submatrix id (floorIncl μ ϱ b) *
    fromBlocks F.basisMatrix 0 0 1).submatrix id (floorOrder ι m ϱ b)

/-- The columns of `F.floorBasis ϱ b` are, in this order: the first vector of `F`; the first
vectors of the `m` other pairs of `F`, then the `e_a`; the orthonormal vectors of `F`; the second
vectors of the `m` other pairs of `F`, then the `e*_a`; the second vector of `F`. -/
theorem col_floorBasis (j : SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m)) :
    (F.floorBasis ϱ b).col j =
      match j with
      | .inl a => F.middleVector (.inl a)
      | .inr (.inl (.inl (.inl c))) => F.middleVector (.inr (.inl (.inl c)))
      | .inr (.inl (.inl (.inr a))) => Pi.single (.inl a.val) 1
      | .inr (.inl (.inr (.inl i))) => F.middleVector (.inr (.inl (.inr (.inl i))))
      | .inr (.inl (.inr (.inr (.inl c)))) => F.middleVector (.inr (.inl (.inr (.inr c))))
      | .inr (.inl (.inr (.inr (.inr a)))) => Pi.single (.inr (.inr a.val)) 1
      | .inr (.inr a) => F.middleVector (.inr (.inr a)) := by
  have h_sum (k : Fin ϱ) (a : FloorIndex ϱ b) :
      (∑ x : FloorIndex ϱ b, if k = ↑x then if (x : Fin ϱ) = ↑a then (1 : A) else 0 else 0) =
        if k = ↑a then 1 else 0 := by
    rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [Subtype.coe_ne_coe.2 hx]) (by simp)]
    simp
  rcases j with a | ((c | a) | i | c | a) | a <;>
  · ext (k | k | k) <;>
      simp [floorBasis, middleVector, floorIncl, floorOrder, Matrix.mul_apply, Matrix.one_apply,
        Pi.single_apply, Fintype.sum_sum_type, Subtype.ext_iff, h_sum]

/-- The Gram matrix of `F.floorBasis ϱ b` for the split form consists of a hyperbolic plane for
the first pair, one for each pair indexed by `FloorPairs ϱ b m`, and an orthonormal part indexed
by `ι`. The right side is `splitGram` written out over the index `FloorPairs ϱ b m` of the pairs,
since `TauCeti.splitGram` indexes its pairs by `Fin`. -/
theorem gram_floorBasis :
    (F.floorBasis ϱ b)ᴴ * splitGram ϱ T * F.floorBasis ϱ b =
      splitGram 1 (fromBlocks 0 (fromCols 0 1) (fromRows 0 1)
        (fromBlocks (1 : Matrix ι ι A) 0 0 0) :
          Matrix (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) _ A) := by
  -- on the basis vectors of `V_b` the form is `T` plus hyperbolic planes; `F.gram_eq` handles `T`
  rw [floorBasis, conjTranspose_submatrix, ← submatrix_id_id (splitGram ϱ T),
    ← submatrix_mul _ _ _ _ _ bijective_id, ← submatrix_mul _ _ _ _ _ bijective_id, gram_mul,
    conjTranspose_one_submatrix_mul_mul_one_submatrix]
  have h_block : (splitGram ϱ T).submatrix (floorIncl μ ϱ b) (floorIncl μ ϱ b) =
      fromBlocks T 0 0 (fromBlocks 0 1 1 0) := by
    ext (i | a | a) (j | c | c) <;> simp [floorIncl, Matrix.one_apply, Subtype.ext_iff]
  rw [h_block, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_zero, conjTranspose_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.one_mul, Matrix.mul_one, F.gram_eq]
  ext (a | ((c | a) | i | c | a) | a) (a' | ((c' | a') | i' | c' | a') | a') <;>
    simp [floorOrder, Matrix.one_apply, Subtype.ext_iff]

end HyperbolicBasis

end TauCeti
