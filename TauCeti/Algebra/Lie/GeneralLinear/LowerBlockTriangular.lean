/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Character
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.Lie.GeneralLinear.UpperRightBlock.Basic
public import TauCeti.Data.Matrix.Block

/-!
# The block lower triangular subalgebra of `gl (m ⊕ n)`

The matrices of `gl (m ⊕ n) R` whose upper right `m × n` block vanishes,

`[[A, 0], [C, D]]`,

form a Lie subalgebra `𝔮` (`TauCeti.lowerBlockTriangularSubalgebra R m n`): the Lie algebra of the
parabolic subgroup stabilizing the coordinate subspace indexed by `n`. It is a complement of the
upper right block subalgebra `𝔭⁺ = {[[0, X], [0, 0]]}` (`TauCeti.upperRightBlockSubalgebra`), as
`R`-modules (`TauCeti.isCompl_upperRightBlockSubalgebra_lowerBlockTriangularSubalgebra`), and both
are free.

For `a, b : R`, the map `[[A, 0], [C, D]] ↦ a tr A + b tr D` is a character of `𝔮`
(`TauCeti.lowerBlockTriangularCharacter R m n a b`): the upper left block of a commutator in `𝔮`
is the commutator of the upper left blocks, and likewise for the lower right blocks, so both
traces vanish on it. It vanishes on the lower left block.

For the unitary group `U(p, q)` of `diag(1_p, -1_q)`, with complexified Lie algebra
`gl (p ⊕ q) ℂ` and complexified maximal compact `𝔨 = gl p ⊕ gl q` the block diagonal, the
subalgebra `𝔮 = 𝔨 ⊕ 𝔭⁻` is the stabilizer of the holomorphic structure, `𝔭⁻` being the lower left
block. Holomorphic modules are induced from finite-dimensional `𝔨`-modules on which `𝔭⁻` acts
trivially, and these characters are the one-dimensional ones.

## Main definitions

* `TauCeti.lowerBlockTriangularSubalgebra R m n`: the matrices `[[A, 0], [C, D]]`, as a Lie
  subalgebra of `gl (m ⊕ n) R`.
* `TauCeti.lowerBlockTriangularToProd R m n`: the homomorphism of Lie algebras
  `[[A, 0], [C, D]] ↦ (A, D)` onto `gl m × gl n`, with kernel the lower left block.
* `TauCeti.lowerBlockTriangularCharacter R m n a b`: the scalar character
  `[[A, 0], [C, D]] ↦ a tr A + b tr D`.

## Main results

* `TauCeti.mem_lowerBlockTriangularSubalgebra_iff_toBlocks₁₂_eq_zero`: membership is the
  vanishing of the upper right block; it is Mathlib's `Matrix.BlockTriangular` for the block map
  `Sum.isLeft` (`TauCeti.mem_lowerBlockTriangularSubalgebra_iff_blockTriangular`).
* `TauCeti.isCompl_upperRightBlockSubalgebra_lowerBlockTriangularSubalgebra`: `𝔭⁺` and `𝔮` are
  complementary submodules.
* `TauCeti.toBlocks₁₁_lie_of_mem`, `TauCeti.toBlocks₂₂_lie_of_mem`: the diagonal blocks of a
  commutator in `𝔮` are the commutators of the diagonal blocks.

## References

* A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986, §VI.4.
* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.4.1.
-/

public section

namespace TauCeti

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- The matrices `[[A, 0], [C, D]]` of `gl (m ⊕ n) R`, whose upper right `m × n` block vanishes,
as a Lie subalgebra. They are the block triangular matrices, in the sense of
`Matrix.BlockTriangular`, for the block map `Sum.isLeft`, which puts the `n` block first. -/
def lowerBlockTriangularSubalgebra : LieSubalgebra R (Matrix (m ⊕ n) (m ⊕ n) R) :=
  lieSubalgebraOfSubalgebra R (Matrix (m ⊕ n) (m ⊕ n) R)
    (blockTriangularSubalgebra R R (Sum.isLeft : m ⊕ n → Bool))

variable {R m n}

/-- Membership in the block lower triangular subalgebra is Mathlib's `Matrix.BlockTriangular` for
the block map `Sum.isLeft`. -/
theorem mem_lowerBlockTriangularSubalgebra_iff_blockTriangular {A : Matrix (m ⊕ n) (m ⊕ n) R} :
    A ∈ lowerBlockTriangularSubalgebra R m n ↔ A.BlockTriangular Sum.isLeft :=
  Iff.rfl

/-- A matrix lies in the block lower triangular subalgebra exactly when its upper right block
vanishes. -/
theorem mem_lowerBlockTriangularSubalgebra_iff_toBlocks₁₂_eq_zero
    {A : Matrix (m ⊕ n) (m ⊕ n) R} :
    A ∈ lowerBlockTriangularSubalgebra R m n ↔ A.toBlocks₁₂ = 0 := by
  rw [mem_lowerBlockTriangularSubalgebra_iff_blockTriangular]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ h (by simp), fun h i j hij ↦ ?_⟩
  -- Only `Sum.isLeft (inr j) = false < true = Sum.isLeft (inl i)` is a strict inequality.
  rcases i with i | i <;> rcases j with j | j <;>
    first | exact congrFun (congrFun h i) j | cases hij

/-- The matrix `[[A, 0], [C, D]]` lies in the block lower triangular subalgebra. -/
@[simp]
theorem fromBlocks_mem_lowerBlockTriangularSubalgebra (A : Matrix m m R) (C : Matrix n m R)
    (D : Matrix n n R) : fromBlocks A 0 C D ∈ lowerBlockTriangularSubalgebra R m n :=
  mem_lowerBlockTriangularSubalgebra_iff_toBlocks₁₂_eq_zero.mpr (toBlocks_fromBlocks₁₂ _ _ _ _)

/-- A matrix lies in the block lower triangular subalgebra exactly when it is `[[A, 0], [C, D]]`
for some `A`, `C` and `D`. -/
theorem mem_lowerBlockTriangularSubalgebra {A : Matrix (m ⊕ n) (m ⊕ n) R} :
    A ∈ lowerBlockTriangularSubalgebra R m n ↔
      ∃ (A' : Matrix m m R) (C : Matrix n m R) (D : Matrix n n R), fromBlocks A' 0 C D = A := by
  refine ⟨fun hA ↦ ⟨A.toBlocks₁₁, A.toBlocks₂₁, A.toBlocks₂₂, ?_⟩, ?_⟩
  · rw [← mem_lowerBlockTriangularSubalgebra_iff_toBlocks₁₂_eq_zero.mp hA, fromBlocks_toBlocks]
  · rintro ⟨A', C, D, rfl⟩
    exact fromBlocks_mem_lowerBlockTriangularSubalgebra A' C D

/-- An element of the block lower triangular subalgebra is the matrix of its three remaining
blocks. -/
theorem fromBlocks_toBlocks_lowerBlockTriangularSubalgebra
    (A : lowerBlockTriangularSubalgebra R m n) :
    fromBlocks (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ 0
      (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ = A := by
  rw [← mem_lowerBlockTriangularSubalgebra_iff_toBlocks₁₂_eq_zero.mp A.property,
    fromBlocks_toBlocks]

/-- **`𝔭⁺` and `𝔮` are complementary**: every matrix of `gl (m ⊕ n) R` is uniquely the sum of an
upper right block matrix `[[0, X], [0, 0]]` and a block lower triangular matrix `[[A, 0], [C, D]]`.
-/
theorem isCompl_upperRightBlockSubalgebra_lowerBlockTriangularSubalgebra :
    IsCompl (upperRightBlockSubalgebra R m n).toSubmodule
      (lowerBlockTriangularSubalgebra R m n).toSubmodule := by
  refine ⟨Submodule.disjoint_def.mpr fun A hA hA' ↦ ?_, codisjoint_iff.mpr ?_⟩
  · obtain ⟨X, rfl⟩ := mem_upperRightBlockSubalgebra.mp hA
    have hX : X = 0 := by
      simpa using mem_lowerBlockTriangularSubalgebra_iff_toBlocks₁₂_eq_zero.mp hA'
    simp [hX]
  · refine eq_top_iff.mpr fun A _ ↦ Submodule.mem_sup.mpr
      ⟨fromBlocks 0 A.toBlocks₁₂ 0 0, fromBlocks_mem_upperRightBlockSubalgebra _,
        fromBlocks A.toBlocks₁₁ 0 A.toBlocks₂₁ A.toBlocks₂₂,
        fromBlocks_mem_lowerBlockTriangularSubalgebra _ _ _, ?_⟩
    simp [fromBlocks_add, fromBlocks_toBlocks]

/-- The upper left block of a commutator of block lower triangular matrices is the commutator of
their upper left blocks. -/
theorem toBlocks₁₁_lie_of_mem {A B : Matrix (m ⊕ n) (m ⊕ n) R}
    (hA : A ∈ lowerBlockTriangularSubalgebra R m n)
    (hB : B ∈ lowerBlockTriangularSubalgebra R m n) :
    ⁅A, B⁆.toBlocks₁₁ = ⁅A.toBlocks₁₁, B.toBlocks₁₁⁆ := by
  obtain ⟨A, C, D, rfl⟩ := mem_lowerBlockTriangularSubalgebra.mp hA
  obtain ⟨A', C', D', rfl⟩ := mem_lowerBlockTriangularSubalgebra.mp hB
  simp [LieRing.of_associative_ring_bracket, fromBlocks_multiply]

/-- The lower right block of a commutator of block lower triangular matrices is the commutator of
their lower right blocks. -/
theorem toBlocks₂₂_lie_of_mem {A B : Matrix (m ⊕ n) (m ⊕ n) R}
    (hA : A ∈ lowerBlockTriangularSubalgebra R m n)
    (hB : B ∈ lowerBlockTriangularSubalgebra R m n) :
    ⁅A, B⁆.toBlocks₂₂ = ⁅A.toBlocks₂₂, B.toBlocks₂₂⁆ := by
  obtain ⟨A, C, D, rfl⟩ := mem_lowerBlockTriangularSubalgebra.mp hA
  obtain ⟨A', C', D', rfl⟩ := mem_lowerBlockTriangularSubalgebra.mp hB
  simp [LieRing.of_associative_ring_bracket, fromBlocks_multiply]

/-- The block lower triangular subalgebra is identified with the triples of its upper left, lower
left and lower right blocks. -/
private noncomputable def lowerBlockTriangularEquiv :
    lowerBlockTriangularSubalgebra R m n ≃ₗ[R] (Matrix m m R × Matrix n m R) × Matrix n n R where
  toFun A := (((A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁,
    (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁), (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂)
  invFun B := ⟨fromBlocks B.1.1 0 B.1.2 B.2, fromBlocks_mem_lowerBlockTriangularSubalgebra _ _ _⟩
  map_add' A B := by simp
  map_smul' c A := by simp
  left_inv A := Subtype.ext (fromBlocks_toBlocks_lowerBlockTriangularSubalgebra A)
  right_inv B := by simp

instance : Module.Free R (lowerBlockTriangularSubalgebra R m n) :=
  .of_equiv lowerBlockTriangularEquiv.symm

variable (R m n)

/-- **The block diagonal part** `[[A, 0], [C, D]] ↦ (A, D)` of the block lower triangular
subalgebra, a homomorphism of Lie algebras onto `𝔨 = gl m × gl n`. Its kernel is the lower left
block `𝔭⁻` (`TauCeti.lowerBlockTriangularToProd_eq_zero_iff`), so a `𝔨`-module becomes a
`𝔮`-module on which `𝔭⁻` acts trivially by composing with it. -/
def lowerBlockTriangularToProd :
    lowerBlockTriangularSubalgebra R m n →ₗ⁅R⁆ Matrix m m R × Matrix n n R where
  toFun A := ((A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁, (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂)
  map_add' A B := by simp
  map_smul' c A := by simp
  map_lie' {A B} := Prod.ext (toBlocks₁₁_lie_of_mem A.property B.property)
    (toBlocks₂₂_lie_of_mem A.property B.property)

variable {R m n}

/-- The block diagonal part of `A` is the pair of its upper left and lower right blocks. -/
theorem lowerBlockTriangularToProd_apply (A : lowerBlockTriangularSubalgebra R m n) :
    lowerBlockTriangularToProd R m n A =
      ((A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁, (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂) :=
  (rfl)

/-- The block diagonal part of `[[A, 0], [C, D]]` is `(A, D)`. -/
@[simp]
theorem lowerBlockTriangularToProd_fromBlocks (A : Matrix m m R) (C : Matrix n m R)
    (D : Matrix n n R) :
    lowerBlockTriangularToProd R m n
        ⟨fromBlocks A 0 C D, fromBlocks_mem_lowerBlockTriangularSubalgebra A C D⟩ = (A, D) := by
  simp [lowerBlockTriangularToProd_apply]

/-- **The kernel of the block diagonal part is `𝔭⁻`**: a block lower triangular matrix has zero
block diagonal part exactly when it is `[[0, 0], [C, 0]]` for some `C`. -/
theorem lowerBlockTriangularToProd_eq_zero_iff {A : lowerBlockTriangularSubalgebra R m n} :
    lowerBlockTriangularToProd R m n A = 0 ↔
      ∃ C : Matrix n m R, fromBlocks 0 0 C 0 = (A : Matrix (m ⊕ n) (m ⊕ n) R) := by
  rw [lowerBlockTriangularToProd_apply, Prod.mk_eq_zero]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁, ?_⟩, ?_⟩
  · have h := fromBlocks_toBlocks_lowerBlockTriangularSubalgebra A
    rwa [h₁, h₂] at h
  · rintro ⟨C, hC⟩
    simp [← hC]

variable (R m n)

/-- **The scalar characters of the block lower triangular subalgebra**: for `a, b : R`, the map
`[[A, 0], [C, D]] ↦ a tr A + b tr D`. It is a character because the diagonal blocks of a
commutator in `𝔮` are the commutators of the diagonal blocks, which have trace zero. -/
def lowerBlockTriangularCharacter (a b : R) :
    LieAlgebra.LieCharacter R (lowerBlockTriangularSubalgebra R m n) where
  toFun A := a * (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁.trace +
    b * (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂.trace
  map_add' A B := by
    simp [trace_add]
    ring
  map_smul' c A := by
    simp [trace_smul]
    ring
  map_lie' {A B} := by
    -- The bracket on the right is zero because `R` is commutative, and the diagonal blocks of
    -- the commutator are commutators, which have trace zero.
    rw [Commute.lie_eq (R := R) (Commute.all _ _), LieSubalgebra.coe_bracket,
      toBlocks₁₁_lie_of_mem A.property B.property, toBlocks₂₂_lie_of_mem A.property B.property]
    simp [LieRing.of_associative_ring_bracket,
      trace_mul_comm (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁,
      trace_mul_comm (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂]

variable {R m n}

/-- The character of `[[A, 0], [C, D]]` is `a tr A + b tr D`. -/
theorem lowerBlockTriangularCharacter_apply (a b : R) (A : lowerBlockTriangularSubalgebra R m n) :
    lowerBlockTriangularCharacter R m n a b A =
      a * (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁.trace +
        b * (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂.trace :=
  (rfl)

/-- The character of the matrix `[[A, 0], [C, D]]` is `a tr A + b tr D`; it does not depend on
the lower left block `C`. -/
@[simp]
theorem lowerBlockTriangularCharacter_fromBlocks (a b : R) (A : Matrix m m R) (C : Matrix n m R)
    (D : Matrix n n R) :
    lowerBlockTriangularCharacter R m n a b
        ⟨fromBlocks A 0 C D, fromBlocks_mem_lowerBlockTriangularSubalgebra A C D⟩ =
      a * A.trace + b * D.trace := by
  simp [lowerBlockTriangularCharacter_apply]

end TauCeti
