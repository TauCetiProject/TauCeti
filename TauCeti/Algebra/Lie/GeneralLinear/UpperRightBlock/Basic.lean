/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# The upper right block of `gl (m ⊕ n)`

The matrices of `gl (m ⊕ n) R` supported in the upper right `m × n` block,

`[[0, X], [0, 0]]`,

form a Lie subalgebra (`TauCeti.upperRightBlockSubalgebra R m n`) in which any two elements
multiply to zero, so in particular it is abelian. It is the unipotent radical of the Lie algebra
of the parabolic subgroup stabilizing the coordinate subspace indexed by `m`, and it is
identified with the matrices `Matrix m n R` through `X ↦ [[0, X], [0, 0]]`
(`TauCeti.upperRightBlockEquiv`), so it has the basis of the matrix units
(`TauCeti.upperRightBlockBasis`).

For the unitary group `U(p, q)` of the hermitian form `diag(1_p, -1_q)`, the complexified Lie
algebra is `gl (p ⊕ q) ℂ`, the complexified Lie algebra of the maximal compact subgroup
`U(p) × U(q)` is the block diagonal, and the subalgebra here is the holomorphic tangent space
`𝔭⁺` of the hermitian symmetric space of `U(p, q)`. It is the Lie algebra whose enveloping algebra
contains the holomorphic differential operators acting on holomorphic discrete series.

## Main definitions

* `TauCeti.upperRightBlockSubalgebra R m n`: the matrices `[[0, X], [0, 0]]`, as a Lie subalgebra
  of `gl (m ⊕ n) R`.
* `TauCeti.upperRightBlockEquiv R m n`: its identification with `Matrix m n R`.
* `TauCeti.upperRightBlockBasis R m n`: its basis of matrix units, indexed by `m × n`; so it is a
  free `R`-module.

## Main results

* `TauCeti.mem_upperRightBlockSubalgebra_iff_toBlocks_eq_zero`: a matrix lies in the subalgebra
  exactly when its three other blocks vanish.
* `TauCeti.mul_eq_zero_of_mem_upperRightBlockSubalgebra`: any two of its elements multiply to
  zero; hence the instance `IsLieAbelian`.

## References

* A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986, §VI.4 (the decomposition `𝔤 = 𝔨 ⊕ 𝔭⁺ ⊕ 𝔭⁻` for `SU(p, q)`).
-/

public section

namespace TauCeti

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- The matrices of `gl (m ⊕ n) R` supported in the upper right `m × n` block, as a Lie subalgebra.
Any two of its elements multiply to zero (`TauCeti.mul_eq_zero_of_mem_upperRightBlockSubalgebra`),
so it is abelian. -/
def upperRightBlockSubalgebra : LieSubalgebra R (Matrix (m ⊕ n) (m ⊕ n) R) where
  carrier := Set.range fun X : Matrix m n R ↦ fromBlocks 0 X 0 0
  add_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact ⟨X + Y, by rw [fromBlocks_add, add_zero, add_zero, add_zero]⟩
  zero_mem' := ⟨0, fromBlocks_zero⟩
  smul_mem' := by
    rintro c _ ⟨X, rfl⟩
    exact ⟨c • X, by rw [fromBlocks_smul, smul_zero, smul_zero, smul_zero]⟩
  lie_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact ⟨0, by simp [LieRing.of_associative_ring_bracket, fromBlocks_multiply]⟩

variable {R m n}

/-- A matrix lies in the upper right block subalgebra exactly when it is `[[0, X], [0, 0]]` for
some `X`. -/
theorem mem_upperRightBlockSubalgebra {A : Matrix (m ⊕ n) (m ⊕ n) R} :
    A ∈ upperRightBlockSubalgebra R m n ↔ ∃ X : Matrix m n R, fromBlocks 0 X 0 0 = A :=
  Iff.rfl

/-- The matrix `[[0, X], [0, 0]]` lies in the upper right block subalgebra. -/
@[simp]
theorem fromBlocks_mem_upperRightBlockSubalgebra (X : Matrix m n R) :
    fromBlocks 0 X 0 0 ∈ upperRightBlockSubalgebra R m n :=
  mem_upperRightBlockSubalgebra.mpr ⟨X, rfl⟩

/-- A matrix lies in the upper right block subalgebra exactly when its upper left, lower left and
lower right blocks vanish. -/
theorem mem_upperRightBlockSubalgebra_iff_toBlocks_eq_zero {A : Matrix (m ⊕ n) (m ⊕ n) R} :
    A ∈ upperRightBlockSubalgebra R m n ↔
      A.toBlocks₁₁ = 0 ∧ A.toBlocks₂₁ = 0 ∧ A.toBlocks₂₂ = 0 := by
  refine ⟨?_, fun ⟨h₁₁, h₂₁, h₂₂⟩ ↦ mem_upperRightBlockSubalgebra.mpr ⟨A.toBlocks₁₂, ?_⟩⟩
  · intro hA
    obtain ⟨X, rfl⟩ := mem_upperRightBlockSubalgebra.mp hA
    simp
  · calc fromBlocks 0 A.toBlocks₁₂ 0 0
        = fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ := by rw [h₁₁, h₂₁, h₂₂]
      _ = A := fromBlocks_toBlocks A

/-- **Any two elements of the upper right block subalgebra multiply to zero.** -/
theorem mul_eq_zero_of_mem_upperRightBlockSubalgebra {A B : Matrix (m ⊕ n) (m ⊕ n) R}
    (hA : A ∈ upperRightBlockSubalgebra R m n) (hB : B ∈ upperRightBlockSubalgebra R m n) :
    A * B = 0 := by
  obtain ⟨X, rfl⟩ := mem_upperRightBlockSubalgebra.mp hA
  obtain ⟨Y, rfl⟩ := mem_upperRightBlockSubalgebra.mp hB
  simp [fromBlocks_multiply]

instance : IsLieAbelian (upperRightBlockSubalgebra R m n) where
  trivial A B := Subtype.ext <| by
    have hAB := mul_eq_zero_of_mem_upperRightBlockSubalgebra A.property B.property
    have hBA := mul_eq_zero_of_mem_upperRightBlockSubalgebra B.property A.property
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, hAB, hBA]

variable (R m n)

/-- The identification of `Matrix m n R` with the upper right block subalgebra, sending `X` to
`[[0, X], [0, 0]]`. -/
noncomputable def upperRightBlockEquiv : Matrix m n R ≃ₗ[R] upperRightBlockSubalgebra R m n where
  toFun X := ⟨fromBlocks 0 X 0 0, fromBlocks_mem_upperRightBlockSubalgebra X⟩
  invFun A := (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂
  map_add' X Y := Subtype.ext <| by simp [fromBlocks_add]
  map_smul' c X := Subtype.ext <| by simp [fromBlocks_smul]
  left_inv X := toBlocks_fromBlocks₁₂ 0 X 0 0
  right_inv A := Subtype.ext <| by
    obtain ⟨X, hX⟩ := mem_upperRightBlockSubalgebra.mp A.property
    simp only [← hX, toBlocks_fromBlocks₁₂]

variable {R m n}

/-- The identification with `Matrix m n R` sends `X` to `[[0, X], [0, 0]]`. -/
@[simp]
theorem coe_upperRightBlockEquiv_apply (X : Matrix m n R) :
    (upperRightBlockEquiv R m n X : Matrix (m ⊕ n) (m ⊕ n) R) = fromBlocks 0 X 0 0 :=
  (rfl)

/-- The inverse of the identification with `Matrix m n R` reads off the upper right block. -/
@[simp]
theorem upperRightBlockEquiv_symm_apply (A : upperRightBlockSubalgebra R m n) :
    (upperRightBlockEquiv R m n).symm A = (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ :=
  (rfl)

variable (R m n)

/-- The basis of the upper right block subalgebra by the matrix units `[[0, E_{ij}], [0, 0]]`,
indexed by `m × n`. -/
noncomputable def upperRightBlockBasis : Module.Basis (m × n) R (upperRightBlockSubalgebra R m n) :=
  (stdBasis R m n).map (upperRightBlockEquiv R m n)

instance : Module.Free R (upperRightBlockSubalgebra R m n) :=
  .of_basis (upperRightBlockBasis R m n)

variable {R m n}

/-- The basis vector at `(i, j)` is the matrix unit `E_{ij}` placed in the upper right block. -/
@[simp]
theorem coe_upperRightBlockBasis_apply (i : m) (j : n) :
    (upperRightBlockBasis R m n (i, j) : Matrix (m ⊕ n) (m ⊕ n) R) =
      fromBlocks 0 (single i j 1) 0 0 := by
  rw [upperRightBlockBasis, Module.Basis.map_apply, coe_upperRightBlockEquiv_apply,
    stdBasis_eq_single]

/-- The coordinate at `(i, j)` of an element of the upper right block subalgebra in the basis of
matrix units is the `(i, j)` entry of its upper right block. -/
@[simp]
theorem upperRightBlockBasis_repr_apply (A : upperRightBlockSubalgebra R m n) (i : m) (j : n) :
    (upperRightBlockBasis R m n).repr A (i, j) = (A : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ i j := by
  simp [upperRightBlockBasis, stdBasis]

end TauCeti
