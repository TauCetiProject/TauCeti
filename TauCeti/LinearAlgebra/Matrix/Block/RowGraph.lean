/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.Block.FractionalLinear
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Matrix.ColumnRowPartitioned

/-!
# Row-graph charts and the right fractional action of block matrices

A square matrix `Z` on `n` gives the **row graph** `(1, Z)`, an `n × (n ⊕ n)` matrix
(`Matrix.rowGraph`). Its row space is a complement of the span of the last `n` coordinates, and its
kernel, as a map on column vectors, is spanned by the columns of the **negative graph**
`(-Z; 1)` (`Matrix.rowGraphKernel`, `Matrix.ker_mulVecLin_rowGraph`): the vectors `(-Z y, y)`.
These are the standard affine charts of the Grassmannian of `n`-dimensional quotients of `R^{n ⊕ n}`
(or of `n`-planes complementing the first `n` coordinates), written in the row-vector convention in
which matrices act on the right.

A block matrix `γ = (A B; C D)` acts on row graphs by right multiplication:

```text
(1, Z) γ = (A + Z C, B + Z D) = J_γ(Z) (1, Z · γ),
J_γ(Z) = A + Z C,      Z · γ = (A + Z C)⁻¹ (B + Z D),
```

the second form holding whenever `det J_γ(Z)` is a unit (`Matrix.rowGraph_mul`,
`Matrix.rowGraph_mul_eq_rowGraphFactor_mul`). The **factor of automorphy** `J_γ(Z)` is
`Matrix.rowGraphFactor γ Z` and the **right fractional action** `Z · γ` is
`Matrix.rowGraphAction γ Z`. Up to transposition and the swap of the two blocks they are the
automorphy factor `C z + D` and the fractional linear map `(A z + B)(C z + D)⁻¹` of
`Matrix.blockDenom` and `Matrix.blockFractionalLinear`, applied to the transpose of `γ`
conjugated by the block swap (`Matrix.transpose_rowGraphFactor`,
`Matrix.transpose_rowGraphAction`). Transported
along this dictionary, the cocycle relation and the compatibility with products become

```text
J_{γ γ'}(Z) = J_γ(Z) J_{γ'}(Z · γ),      Z · (γ γ') = (Z · γ) · γ',
```

whenever `det J_γ(Z)` is a unit (`Matrix.rowGraphFactor_mul_of_isUnit`,
`Matrix.rowGraphAction_mul_of_isUnit`), so this is a right action.

When `det J_γ(Z)` is a unit, the block matrix `γ` maps the column space of the negative graph of
`Z · γ` into that of `Z`, through the matrix `D - C (Z · γ)` on the coordinates `y`
(`Matrix.mul_rowGraphKernel_rowGraphAction`), and the same matrix computes differences of the
action: for `Z = Z₀ + E` with `det J_γ(Z)` and `det J_γ(Z₀)` units,

```text
Z · γ - Z₀ · γ = J_γ(Z)⁻¹ E (D - C (Z₀ · γ))        (Matrix.rowGraphAction_sub_rowGraphAction).
```

For the standard alternating form `J = (0 -1; 1 0)` (`Matrix.J`) the negative graph is isotropic
exactly when `Z` is symmetric, since `(-Z; 1)ᵀ J (-Z; 1) = Zᵀ - Z`
(`Matrix.transpose_rowGraphKernel_mul_J_mul_rowGraphKernel`). Accordingly a similitude
`γ J γᵀ = c • J` maps symmetric matrices to symmetric matrices (`Matrix.IsSymm.rowGraphAction`), and
for `γᵀ J γ = c • J` the two factors are dual up to the multiplier:

```text
(D - C (Z · γ))ᵀ J_γ(Z) = c • 1        for symmetric Z with det J_γ(Z) a unit
```

(`Matrix.transpose_sub_mul_rowGraphAction_mul_rowGraphFactor`). For a symplectic similitude
`γ ∈ GSp(n ⊕ n, R)` both hypotheses hold with `c` the similitude multiplier
(`TauCeti.GSp.mul_J_mul_transpose`, `TauCeti.GSp.transpose_mul_J_mul`). In this setting `Z`
is the coordinate of the graph chart of the Siegel flag variety at the Lagrangian complementing the
first `n` coordinates, the row graph `(1, Z)` is the quotient frame of `R^{n ⊕ n}` modulo the
Lagrangian `(-Z; 1) R^n`, `J_γ(Z)` is the transformation law of that frame, and the factor
`D - C (Z · γ)` is the transformation law of the frame of the Lagrangian itself, which carries the
extra multiplier.

## Main definitions

* `Matrix.rowGraph Z`: the row graph `(1, Z)`.
* `Matrix.rowGraphKernel Z`: the negative graph `(-Z; 1)`.
* `Matrix.rowGraphFactor γ Z`: the factor of automorphy `A + Z C`.
* `Matrix.rowGraphNum γ Z`: the numerator `B + Z D`.
* `Matrix.rowGraphAction γ Z`: the right fractional action `(A + Z C)⁻¹ (B + Z D)`.

## Main results

* `Matrix.rowGraph_mul_eq_rowGraphFactor_mul`: `(1, Z) γ = J_γ(Z) (1, Z · γ)`.
* `Matrix.rowGraphFactor_mul_of_isUnit`, `Matrix.rowGraphAction_mul_of_isUnit`: the cocycle
  relation and the compatibility with products.
* `Matrix.ker_mulVecLin_rowGraph`: the kernel of `(1, Z)` consists of the vectors `(-Z y, y)`.
* `Matrix.transpose_rowGraphKernel_mul_J_mul_rowGraphKernel_eq_zero_iff`: the negative graph is
  isotropic exactly when `Z` is symmetric.
* `Matrix.IsSymm.rowGraphAction`: similitudes preserve symmetric matrices.
* `Matrix.mul_rowGraphKernel_rowGraphAction`,
  `Matrix.transpose_sub_mul_rowGraphAction_mul_rowGraphFactor`: the transformation law of the
  negative graph, and its duality with the factor of automorphy up to the multiplier.
* `Matrix.rowGraphAction_sub_rowGraphAction`: the difference formula for the action.

## References

* P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, Ann. of Math. 182
  (2015), §3.3: the Siegel flag variety and its charts.
* C. Birkbeck, B. Heuer and C. Williams, *Overconvergent Hilbert modular forms via perfectoid
  modular varieties*, arXiv:1902.03985, §2.2 (Lemma 2.4) and §3.3 (Lemma 3.19): the action on
  `ℙ¹` and its factor of automorphy in genus one, in a left-action convention.
-/

public section

namespace Matrix

variable {n R : Type*}

section Graphs

variable [DecidableEq n]

section Semiring

variable [Semiring R]

/-- The **row graph** `(1, Z)` of a square matrix `Z`, an `n × (n ⊕ n)` matrix whose row space is
the graph of `Z` in the row-vector convention. -/
def rowGraph (Z : Matrix n n R) : Matrix n (n ⊕ n) R :=
  fromCols 1 Z

theorem rowGraph_def (Z : Matrix n n R) : rowGraph Z = fromCols 1 Z :=
  (rfl)

/-- The row graph `(1, Z)` determines `Z`. -/
theorem rowGraph_injective : Function.Injective (rowGraph : Matrix n n R → Matrix n (n ⊕ n) R) :=
  fun _ _ h ↦ (fromCols_inj h).2

@[simp]
theorem rowGraph_inj {Z W : Matrix n n R} : rowGraph Z = rowGraph W ↔ Z = W :=
  rowGraph_injective.eq_iff

end Semiring

section Ring

variable [Ring R]

/-- The **negative graph** `(-Z; 1)` of a square matrix `Z`, an `(n ⊕ n) × n` matrix whose columns
span the kernel of the row graph `(1, Z)` (`Matrix.ker_mulVecLin_rowGraph`). -/
def rowGraphKernel (Z : Matrix n n R) : Matrix (n ⊕ n) n R :=
  fromRows (-Z) 1

theorem rowGraphKernel_def (Z : Matrix n n R) : rowGraphKernel Z = fromRows (-Z) 1 :=
  (rfl)

/-- The negative graph `(-Z; 1)` determines `Z`. -/
theorem rowGraphKernel_injective :
    Function.Injective (rowGraphKernel : Matrix n n R → Matrix (n ⊕ n) n R) :=
  fun _ _ h ↦ neg_injective (fromRows_inj h).1

@[simp]
theorem rowGraphKernel_inj {Z W : Matrix n n R} : rowGraphKernel Z = rowGraphKernel W ↔ Z = W :=
  rowGraphKernel_injective.eq_iff

end Ring

end Graphs

variable [Fintype n]

section Semiring

variable [Semiring R]

/-- The **factor of automorphy** `J_γ(Z) = A + Z C` of a block matrix `γ = (A B; C D)` at a square
matrix `Z`: the first block of the row-graph product `(1, Z) γ`. -/
def rowGraphFactor (γ : Matrix (n ⊕ n) (n ⊕ n) R) (Z : Matrix n n R) : Matrix n n R :=
  γ.toBlocks₁₁ + Z * γ.toBlocks₂₁

/-- The **numerator** `B + Z D` of the right fractional action of a block matrix `γ = (A B; C D)`
at a square matrix `Z`: the second block of the row-graph product `(1, Z) γ`. -/
def rowGraphNum (γ : Matrix (n ⊕ n) (n ⊕ n) R) (Z : Matrix n n R) : Matrix n n R :=
  γ.toBlocks₁₂ + Z * γ.toBlocks₂₂

theorem rowGraphFactor_def (γ : Matrix (n ⊕ n) (n ⊕ n) R) (Z : Matrix n n R) :
    rowGraphFactor γ Z = γ.toBlocks₁₁ + Z * γ.toBlocks₂₁ :=
  (rfl)

theorem rowGraphNum_def (γ : Matrix (n ⊕ n) (n ⊕ n) R) (Z : Matrix n n R) :
    rowGraphNum γ Z = γ.toBlocks₁₂ + Z * γ.toBlocks₂₂ :=
  (rfl)

@[simp]
theorem rowGraphFactor_fromBlocks (A B C D Z : Matrix n n R) :
    rowGraphFactor (fromBlocks A B C D) Z = A + Z * C := by
  simp [rowGraphFactor_def]

@[simp]
theorem rowGraphNum_fromBlocks (A B C D Z : Matrix n n R) :
    rowGraphNum (fromBlocks A B C D) Z = B + Z * D := by
  simp [rowGraphNum_def]

/-- The factor of automorphy of a product is linear in the factor and the numerator of the left
factor: `J_{γ γ'}(Z) = (A + Z C) A' + (B + Z D) C'`. -/
theorem rowGraphFactor_mul (γ γ' : Matrix (n ⊕ n) (n ⊕ n) R) (Z : Matrix n n R) :
    rowGraphFactor (γ * γ') Z =
      rowGraphFactor γ Z * γ'.toBlocks₁₁ + rowGraphNum γ Z * γ'.toBlocks₂₁ := by
  simp only [rowGraphFactor_def, rowGraphNum_def, toBlocks₁₁_mul, toBlocks₂₁_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- The numerator of a product is linear in the factor and the numerator of the left factor:
`B_{γ γ'} + Z D_{γ γ'} = (A + Z C) B' + (B + Z D) D'`. -/
theorem rowGraphNum_mul (γ γ' : Matrix (n ⊕ n) (n ⊕ n) R) (Z : Matrix n n R) :
    rowGraphNum (γ * γ') Z =
      rowGraphFactor γ Z * γ'.toBlocks₁₂ + rowGraphNum γ Z * γ'.toBlocks₂₂ := by
  simp only [rowGraphFactor_def, rowGraphNum_def, toBlocks₁₂_mul, toBlocks₂₂_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- An upper block triangular matrix `(A B; 0 D)`, such as an element of a Siegel parabolic
subgroup, has constant factor of automorphy `A`. -/
theorem rowGraphFactor_of_toBlocks₂₁_eq_zero {γ : Matrix (n ⊕ n) (n ⊕ n) R}
    (hγ : γ.toBlocks₂₁ = 0) (Z : Matrix n n R) : rowGraphFactor γ Z = γ.toBlocks₁₁ := by
  simp [rowGraphFactor_def, hγ]

variable [DecidableEq n]

@[simp]
theorem rowGraphFactor_one (Z : Matrix n n R) : rowGraphFactor 1 Z = 1 := by
  simp [← fromBlocks_one]

@[simp]
theorem rowGraphNum_one (Z : Matrix n n R) : rowGraphNum 1 Z = Z := by
  simp [← fromBlocks_one]

/-- The row graph times a block matrix: `(1, Z) γ = (A + Z C, B + Z D)`. -/
theorem rowGraph_mul (Z : Matrix n n R) (γ : Matrix (n ⊕ n) (n ⊕ n) R) :
    rowGraph Z * γ = fromCols (rowGraphFactor γ Z) (rowGraphNum γ Z) := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, γ = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks γ).symm⟩
  simp [rowGraph_def, fromCols_mul_fromBlocks]

/-- The frame equation `(1, Z) γ = F (1, W)` determines `F` as the factor of automorphy `J_γ(Z)`
and `W` through the numerator: it holds exactly when `F = J_γ(Z)` and `F W = B + Z D`. -/
theorem rowGraph_mul_eq_mul_rowGraph_iff {Z W F : Matrix n n R} {γ : Matrix (n ⊕ n) (n ⊕ n) R} :
    rowGraph Z * γ = F * rowGraph W ↔ F = rowGraphFactor γ Z ∧ F * W = rowGraphNum γ Z := by
  rw [eq_comm]
  simpa only [rowGraph_def, fromBlocks_toBlocks,
    rowGraphFactor_def, rowGraphNum_def] using
    mul_fromCols_one_eq_fromCols_one_mul_fromBlocks_iff W Z F γ.toBlocks₁₁ γ.toBlocks₁₂
      γ.toBlocks₂₁ γ.toBlocks₂₂

@[simp]
theorem rowGraph_mulVec_sumElim (Z : Matrix n n R) (u w : n → R) :
    rowGraph Z *ᵥ Sum.elim u w = u + Z *ᵥ w := by
  simp [rowGraph_def]

end Semiring

section Ring

variable [Ring R] [DecidableEq n]

/-- Pairing the row graph of `Z` with the negative graph of `W` gives `Z - W`:
`(1, Z) (-W; 1) = Z - W`. -/
@[simp]
theorem rowGraph_mul_rowGraphKernel (Z W : Matrix n n R) :
    rowGraph Z * rowGraphKernel W = Z - W := by
  simp [rowGraph_def, rowGraphKernel_def, fromCols_mul_fromRows, sub_eq_neg_add]

/-- The negative graph of `Z` lies in the kernel of its row graph: `(1, Z) (-Z; 1) = 0`. -/
theorem rowGraph_mul_rowGraphKernel_self (Z : Matrix n n R) :
    rowGraph Z * rowGraphKernel Z = 0 := by
  simp

@[simp]
theorem rowGraphKernel_mulVec (Z : Matrix n n R) (y : n → R) :
    rowGraphKernel Z *ᵥ y = Sum.elim (-(Z *ᵥ y)) y := by
  simp [rowGraphKernel_def, fromRows_mulVec, neg_mulVec]

end Ring

section CommSemiring

variable [CommSemiring R]

/-- The transpose of the factor of automorphy is the automorphy factor `Matrix.blockDenom`, at
`Zᵀ`, of the transpose of `γ` conjugated by the block swap. -/
theorem transpose_rowGraphFactor (γ : Matrix (n ⊕ n) (n ⊕ n) R) (Z : Matrix n n R) :
    (rowGraphFactor γ Z)ᵀ = blockDenom (γᵀ.submatrix Sum.swap Sum.swap) Zᵀ := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, γ = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks γ).symm⟩
  simp [fromBlocks_transpose, add_comm]

/-- The transpose of the numerator of the right fractional action is the numerator
`Matrix.blockNum`, at `Zᵀ`, of the transpose of `γ` conjugated by the block swap. -/
theorem transpose_rowGraphNum (γ : Matrix (n ⊕ n) (n ⊕ n) R) (Z : Matrix n n R) :
    (rowGraphNum γ Z)ᵀ = blockNum (γᵀ.submatrix Sum.swap Sum.swap) Zᵀ := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, γ = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks γ).symm⟩
  simp [fromBlocks_transpose, add_comm]

/-- The row graph `(1, Z)` is surjective on column vectors: it is a quotient frame. -/
theorem mulVecLin_rowGraph_surjective [DecidableEq n] (Z : Matrix n n R) :
    Function.Surjective (rowGraph Z).mulVecLin :=
  fun u ↦ ⟨Sum.elim u 0, by simp⟩

end CommSemiring

section CommRing

variable [CommRing R] [DecidableEq n]

/-- Pairing the negative graph of `Z` with the standard alternating form gives the row graph of
`Zᵀ`: `(-Z; 1)ᵀ J = (1, Zᵀ)`. -/
@[simp]
theorem transpose_rowGraphKernel_mul_J (Z : Matrix n n R) :
    (rowGraphKernel Z)ᵀ * J n R = rowGraph Zᵀ := by
  simp [rowGraphKernel_def, rowGraph_def, J, transpose_fromRows, fromCols_mul_fromBlocks]

/-- The standard alternating form restricted to the negative graph `(-Z; 1)` has Gram matrix
`Zᵀ - Z`: for `v = (-Z y, y)` and `w = (-Z y', y')`, `vᵀ J w = yᵀ (Zᵀ - Z) y'`. -/
theorem transpose_rowGraphKernel_mul_J_mul_rowGraphKernel (Z : Matrix n n R) :
    (rowGraphKernel Z)ᵀ * J n R * rowGraphKernel Z = Zᵀ - Z := by
  simp

/-- The negative graph `(-Z; 1)` is isotropic for the standard alternating form exactly when `Z`
is symmetric. -/
theorem transpose_rowGraphKernel_mul_J_mul_rowGraphKernel_eq_zero_iff {Z : Matrix n n R} :
    (rowGraphKernel Z)ᵀ * J n R * rowGraphKernel Z = 0 ↔ Z.IsSymm := by
  rw [transpose_rowGraphKernel_mul_J_mul_rowGraphKernel, sub_eq_zero, IsSymm]

/-- The standard alternating form restricted to the row space of `(1, Z)` has Gram matrix
`Z - Zᵀ`. -/
@[simp]
theorem rowGraph_mul_J_mul_transpose_rowGraph (Z : Matrix n n R) :
    rowGraph Z * J n R * (rowGraph Z)ᵀ = Z - Zᵀ := by
  simp [rowGraph_def, J, transpose_fromCols, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
    sub_eq_add_neg]

/-- The kernel of the row graph `(1, Z)`, acting on column vectors, consists of the vectors
`(-Z y, y)`: it is the column space of the negative graph `(-Z; 1)`. -/
theorem ker_mulVecLin_rowGraph (Z : Matrix n n R) :
    LinearMap.ker (rowGraph Z).mulVecLin = LinearMap.range (rowGraphKernel Z).mulVecLin := by
  ext v
  obtain ⟨u, w, rfl⟩ : ∃ u w : n → R, v = Sum.elim u w :=
    ⟨v ∘ Sum.inl, v ∘ Sum.inr, (Sum.elim_comp_inl_inr v).symm⟩
  simp only [LinearMap.mem_ker, LinearMap.mem_range, mulVecLin_apply, rowGraph_mulVec_sumElim,
    rowGraphKernel_mulVec]
  constructor
  · intro h
    exact ⟨w, by rw [eq_neg_of_add_eq_zero_left h]⟩
  · rintro ⟨y, hy⟩
    obtain rfl : -(Z *ᵥ y) = u := funext fun i ↦ congrFun hy (Sum.inl i)
    obtain rfl : y = w := funext fun i ↦ congrFun hy (Sum.inr i)
    simp

/-- The **right fractional action** `Z · γ = (A + Z C)⁻¹ (B + Z D)` of a block matrix
`γ = (A B; C D)` on square matrices, with Mathlib's matrix inverse (which is `0` when `A + Z C` is
singular). -/
noncomputable def rowGraphAction (γ : Matrix (n ⊕ n) (n ⊕ n) R) (Z : Matrix n n R) :
    Matrix n n R :=
  (rowGraphFactor γ Z)⁻¹ * rowGraphNum γ Z

theorem rowGraphAction_def (γ : Matrix (n ⊕ n) (n ⊕ n) R) (Z : Matrix n n R) :
    rowGraphAction γ Z = (rowGraphFactor γ Z)⁻¹ * rowGraphNum γ Z :=
  (rfl)

@[simp]
theorem rowGraphAction_one (Z : Matrix n n R) : rowGraphAction 1 Z = Z := by
  rw [rowGraphAction_def, rowGraphFactor_one, rowGraphNum_one, inv_one, Matrix.one_mul]

variable {γ γ' : Matrix (n ⊕ n) (n ⊕ n) R} {Z : Matrix n n R}

/-- When the factor of automorphy `J_γ(Z)` is singular, the action `Z · γ` is `0`, by the
convention for Mathlib's matrix inverse. -/
theorem rowGraphAction_of_not_isUnit (h : ¬IsUnit (rowGraphFactor γ Z).det) :
    rowGraphAction γ Z = 0 := by
  rw [rowGraphAction_def, nonsing_inv_apply_not_isUnit _ h, Matrix.zero_mul]

/-- The numerator is the factor of automorphy times the action, whenever the factor is
invertible. -/
theorem rowGraphFactor_mul_rowGraphAction (h : IsUnit (rowGraphFactor γ Z).det) :
    rowGraphFactor γ Z * rowGraphAction γ Z = rowGraphNum γ Z := by
  rw [rowGraphAction_def, mul_nonsing_inv_cancel_left _ _ h]

/-- **The transformation law of the row graph**: `(1, Z) γ = J_γ(Z) (1, Z · γ)`, whenever the
factor of automorphy `J_γ(Z)` is invertible. -/
theorem rowGraph_mul_eq_rowGraphFactor_mul (h : IsUnit (rowGraphFactor γ Z).det) :
    rowGraph Z * γ = rowGraphFactor γ Z * rowGraph (rowGraphAction γ Z) := by
  rw [rowGraph_mul, rowGraph_def (rowGraphAction γ Z), mul_fromCols, Matrix.mul_one,
    rowGraphFactor_mul_rowGraphAction h]

/-- **Uniqueness of the action**: when the factor of automorphy `J_γ(Z)` is invertible, `Z · γ` is
the only `W` with `J_γ(Z) W = B + Z D`. -/
theorem rowGraphAction_eq_iff (h : IsUnit (rowGraphFactor γ Z).det) {W : Matrix n n R} :
    rowGraphAction γ Z = W ↔ rowGraphFactor γ Z * W = rowGraphNum γ Z := by
  constructor
  · rintro rfl
    exact rowGraphFactor_mul_rowGraphAction h
  · intro hW
    rw [rowGraphAction_def, ← hW, nonsing_inv_mul_cancel_left _ _ h]

/-- **Uniqueness of the action in frame form**: if `(1, Z) γ = F (1, W)` with `F` invertible, then
`W = Z · γ` (and `F = J_γ(Z)`, `Matrix.rowGraph_mul_eq_mul_rowGraph_iff`). -/
theorem rowGraphAction_eq_of_rowGraph_mul_eq {F W : Matrix n n R} (hF : IsUnit F.det)
    (h : rowGraph Z * γ = F * rowGraph W) : rowGraphAction γ Z = W := by
  obtain ⟨rfl, hW⟩ := rowGraph_mul_eq_mul_rowGraph_iff.mp h
  exact (rowGraphAction_eq_iff hF).mpr hW

/-- The upper-right block of `γ`, eliminated through the action: `B = J_γ(Z) (Z · γ) - Z D`,
whenever `J_γ(Z)` is invertible. -/
theorem toBlocks₁₂_eq_rowGraphFactor_mul_rowGraphAction_sub
    (h : IsUnit (rowGraphFactor γ Z).det) :
    γ.toBlocks₁₂ = rowGraphFactor γ Z * rowGraphAction γ Z - Z * γ.toBlocks₂₂ :=
  eq_sub_of_add_eq (rowGraphFactor_mul_rowGraphAction h).symm

variable (γ Z) in
/-- The transpose of the right fractional action is the fractional linear map
`Matrix.blockFractionalLinear`, at `Zᵀ`, of the transpose of `γ` conjugated by the block swap. -/
theorem transpose_rowGraphAction :
    (rowGraphAction γ Z)ᵀ = blockFractionalLinear (γᵀ.submatrix Sum.swap Sum.swap) Zᵀ := by
  rw [rowGraphAction_def, transpose_mul, transpose_nonsing_inv, transpose_rowGraphFactor,
    transpose_rowGraphNum, blockFractionalLinear_def]

/-- **The cocycle relation** `J_{γ γ'}(Z) = J_γ(Z) J_{γ'}(Z · γ)` for the factor of automorphy,
whenever `J_γ(Z)` is invertible. -/
theorem rowGraphFactor_mul_of_isUnit (h : IsUnit (rowGraphFactor γ Z).det) :
    rowGraphFactor (γ * γ') Z = rowGraphFactor γ Z * rowGraphFactor γ' (rowGraphAction γ Z) := by
  rw [← det_transpose, transpose_rowGraphFactor] at h
  rw [← transpose_inj, transpose_mul, transpose_rowGraphFactor, transpose_rowGraphFactor,
    transpose_rowGraphFactor, transpose_rowGraphAction, transpose_mul,
    submatrix_mul _ _ _ _ _ Sum.swap_bijective, blockDenom_mul_of_isUnit h]

/-- **The cocycle relation for the numerator**, `B_{γ γ'} + Z D_{γ γ'} = J_γ(Z) (B' + (Z · γ) D')`,
whenever `J_γ(Z)` is invertible. -/
theorem rowGraphNum_mul_of_isUnit (h : IsUnit (rowGraphFactor γ Z).det) :
    rowGraphNum (γ * γ') Z = rowGraphFactor γ Z * rowGraphNum γ' (rowGraphAction γ Z) := by
  rw [← det_transpose, transpose_rowGraphFactor] at h
  rw [← transpose_inj, transpose_mul, transpose_rowGraphNum, transpose_rowGraphFactor,
    transpose_rowGraphNum, transpose_rowGraphAction, transpose_mul,
    submatrix_mul _ _ _ _ _ Sum.swap_bijective, blockNum_mul_of_isUnit h]

/-- **Compatibility with products**, `Z · (γ γ') = (Z · γ) · γ'`, whenever `J_γ(Z)` is invertible:
the right fractional action is a right action. -/
theorem rowGraphAction_mul_of_isUnit (h : IsUnit (rowGraphFactor γ Z).det) :
    rowGraphAction (γ * γ') Z = rowGraphAction γ' (rowGraphAction γ Z) := by
  rw [← det_transpose, transpose_rowGraphFactor] at h
  rw [← transpose_inj, transpose_rowGraphAction, transpose_rowGraphAction,
    transpose_rowGraphAction, transpose_mul, submatrix_mul _ _ _ _ _ Sum.swap_bijective,
    blockFractionalLinear_mul_of_isUnit h]

/-- When `J_γ(Z)` is invertible, `J_{γ γ'}(Z)` is invertible exactly when `J_{γ'}(Z · γ)` is. -/
theorem isUnit_det_rowGraphFactor_mul_iff (h : IsUnit (rowGraphFactor γ Z).det) :
    IsUnit (rowGraphFactor (γ * γ') Z).det ↔
      IsUnit (rowGraphFactor γ' (rowGraphAction γ Z)).det := by
  rw [rowGraphFactor_mul_of_isUnit h, det_mul, IsUnit.mul_iff, and_iff_right h]

/-- **The transformation law of the negative graph**: `γ (-(Z · γ); 1) = (-Z; 1) (D - C (Z · γ))`,
whenever `J_γ(Z)` is invertible. So `γ` maps the column space of the negative graph of `Z · γ`
into that of `Z`, by the matrix `D - C (Z · γ)` in the coordinates `y` of `(-Z y, y)`. -/
theorem mul_rowGraphKernel_rowGraphAction (h : IsUnit (rowGraphFactor γ Z).det) :
    γ * rowGraphKernel (rowGraphAction γ Z) =
      rowGraphKernel Z * (γ.toBlocks₂₂ - γ.toBlocks₂₁ * rowGraphAction γ Z) := by
  have hB := toBlocks₁₂_eq_rowGraphFactor_mul_rowGraphAction_sub h
  rw [rowGraphFactor_def] at hB
  set Z' := rowGraphAction γ Z
  conv_lhs => rw [← fromBlocks_toBlocks γ]
  rw [rowGraphKernel_def, rowGraphKernel_def, fromBlocks_mul_fromRows, fromRows_mul, hB]
  congr 1
  · simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul]
    abel

/-- **The difference formula** for the right fractional action: for invertible `J_γ(Z)` and
`J_γ(Z₀)`, `Z · γ - Z₀ · γ = J_γ(Z)⁻¹ (Z - Z₀) (D - C (Z₀ · γ))`. -/
theorem rowGraphAction_sub_rowGraphAction {Z₀ : Matrix n n R} (h : IsUnit (rowGraphFactor γ Z).det)
    (h₀ : IsUnit (rowGraphFactor γ Z₀).det) :
    rowGraphAction γ Z - rowGraphAction γ Z₀ =
      (rowGraphFactor γ Z)⁻¹ * (Z - Z₀) *
        (γ.toBlocks₂₂ - γ.toBlocks₂₁ * rowGraphAction γ Z₀) := by
  have hB := toBlocks₁₂_eq_rowGraphFactor_mul_rowGraphAction_sub h₀
  rw [rowGraphFactor_def] at hB
  calc rowGraphAction γ Z - rowGraphAction γ Z₀
      = (rowGraphFactor γ Z)⁻¹ * (rowGraphNum γ Z - rowGraphFactor γ Z * rowGraphAction γ Z₀) := by
        rw [Matrix.mul_sub, nonsing_inv_mul_cancel_left _ _ h, rowGraphAction_def γ Z]
    _ = (rowGraphFactor γ Z)⁻¹ * ((Z - Z₀) *
          (γ.toBlocks₂₂ - γ.toBlocks₂₁ * rowGraphAction γ Z₀)) := by
        congr 1
        rw [rowGraphNum_def, rowGraphFactor_def, hB]
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
    _ = _ := by rw [Matrix.mul_assoc]

/-- **Similitudes preserve symmetric matrices**: if `γ J γᵀ = c • J` for some scalar `c` and `Z`
is symmetric, then `Z · γ` is symmetric. (When `J_γ(Z)` is singular, `Z · γ` is `0`.) -/
theorem IsSymm.rowGraphAction (hZ : Z.IsSymm) {c : R} (hγ : γ * J n R * γᵀ = c • J n R) :
    (rowGraphAction γ Z).IsSymm := by
  by_cases h : IsUnit (rowGraphFactor γ Z).det
  swap
  · rw [rowGraphAction_of_not_isUnit h]
    exact isSymm_zero
  set F := rowGraphFactor γ Z
  set Z' := Matrix.rowGraphAction γ Z
  have hR := rowGraph_mul_eq_rowGraphFactor_mul h
  -- Both sides are the Gram matrix of the alternating form on the rows of `(1, Z) γ`.
  have key : F * (Z' - Z'ᵀ) * Fᵀ = 0 := by
    calc F * (Z' - Z'ᵀ) * Fᵀ = (F * rowGraph Z') * J n R * (F * rowGraph Z')ᵀ := by
          rw [← rowGraph_mul_J_mul_transpose_rowGraph, transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = rowGraph Z * (γ * J n R * γᵀ) * (rowGraph Z)ᵀ := by
          rw [← hR, transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hγ, Matrix.mul_smul, Matrix.smul_mul, rowGraph_mul_J_mul_transpose_rowGraph,
            hZ.eq, sub_self, smul_zero]
  have hsub : Z' - Z'ᵀ = 0 := by
    rw [← nonsing_inv_mul_cancel_left F (Z' - Z'ᵀ) h, ← mul_nonsing_inv_cancel_right Fᵀ
      (F * (Z' - Z'ᵀ)) (isUnit_det_transpose F h), key, Matrix.zero_mul, Matrix.mul_zero]
  exact (sub_eq_zero.mp hsub).symm

/-- **The duality of the two transformation laws**: if `γᵀ J γ = c • J` for some scalar `c`, `Z`
is symmetric and `J_γ(Z)` is invertible, then `(D - C (Z · γ))ᵀ J_γ(Z) = c • 1`. So the
transformation law `D - C (Z · γ)` of the negative graph is `c` times the inverse transpose of the
factor of automorphy. -/
theorem transpose_sub_mul_rowGraphAction_mul_rowGraphFactor (hZ : Z.IsSymm) {c : R}
    (hγ : γᵀ * J n R * γ = c • J n R) (h : IsUnit (rowGraphFactor γ Z).det) :
    (γ.toBlocks₂₂ - γ.toBlocks₂₁ * rowGraphAction γ Z)ᵀ * rowGraphFactor γ Z = c • 1 := by
  -- Pair the negative graph of `Z · γ` with the rows of `(1, Z) γ = J_γ(Z) (1, Z · γ)` in two
  -- ways, and compare the first blocks.
  have key : (c • 1 : Matrix n n R) * rowGraph (rowGraphAction γ Z)ᵀ =
      (γ.toBlocks₂₂ - γ.toBlocks₂₁ * rowGraphAction γ Z)ᵀ * rowGraphFactor γ Z *
        rowGraph (rowGraphAction γ Z) := by
    calc (c • 1 : Matrix n n R) * rowGraph (rowGraphAction γ Z)ᵀ
        = (rowGraphKernel (rowGraphAction γ Z))ᵀ * (γᵀ * J n R * γ) := by
          rw [hγ, Matrix.mul_smul, transpose_rowGraphKernel_mul_J, Matrix.smul_mul, Matrix.one_mul]
      _ = (γ * rowGraphKernel (rowGraphAction γ Z))ᵀ * J n R * γ := by
          rw [transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = (γ.toBlocks₂₂ - γ.toBlocks₂₁ * rowGraphAction γ Z)ᵀ * ((rowGraphKernel Z)ᵀ * J n R) *
            γ := by
          rw [mul_rowGraphKernel_rowGraphAction h, transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [transpose_rowGraphKernel_mul_J, hZ.eq, Matrix.mul_assoc,
            rowGraph_mul_eq_rowGraphFactor_mul h, Matrix.mul_assoc]
  rw [rowGraph_def, rowGraph_def, mul_fromCols, mul_fromCols, Matrix.mul_one,
    Matrix.mul_one] at key
  exact ((fromCols_ext_iff _ _ _ _).mp key).1.symm

end CommRing

end Matrix
