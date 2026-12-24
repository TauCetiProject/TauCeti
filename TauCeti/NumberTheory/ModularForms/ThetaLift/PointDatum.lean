/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# The point datum of a map of index types

For a map `f : a → a'` and a ring `R` (in applications the residues `Ô / 𝔪 Ô` of a
modulus `𝔪`), the matrix of `f` is `(1 : Matrix a' a' R).submatrix id f`, with entry `1` at
`(f j, j)` and `0` elsewhere. The *point datum* of `f` is the indicator function of this matrix
among the functions `a' × a → R`. Fed to `TauCeti.WeilData.modDatum` for a pair of hermitian spaces
indexed by `a` and `a'`, it is the finite datum of the lifts along the rows of the triangle of a
theta-lift chain.

## Main definitions

* `TauCeti.ThetaLift.pointDatum`: the indicator function of the matrix of `f`.

## Main results

* `TauCeti.ThetaLift.pointDatum_kronecker_mulVec`: if `u' M = M u` for the matrix `M` of `f`, the
  point datum is invariant under `x ↦ u'⁻¹ x u`, written on matrix coordinates as `u'⁻¹ ⊗ₖ uᵀ`.
  For an embedding `f`, the extension `u' = f.extendGL R u` of `u` by the identity
  (`Function.Embedding.coe_extendGL_mul_submatrix_one`) satisfies the hypothesis.

## Attribution

Adapted from `New.Exchange.pointDatum` in `src/New/Determinant/Chain/SquareLaw.lean`, with the
matrix `New.inclMatrix` of `src/Lib/General/Groups/CongruenceSubgroups.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
larger index type is `a ⊕ b` and the matrix is that of `Sum.inl`; here any map is allowed, since
the index types of the nodes of a grid are not sums of this shape.
-/

public section

noncomputable section

namespace TauCeti.ThetaLift

variable (R : Type*) [Zero R] [One R] {a a' : Type*} [DecidableEq a']

open scoped Classical in
/-- The **point datum** of a map `f : a → a'` over `R`: the indicator function
(`Pi.single`) of the matrix `(1 : Matrix a' a' R).submatrix id f` of `f`, with entry `1` at
`(f j, j)` and `0` elsewhere, among the functions `a' × a → R`. -/
def pointDatum (f : a → a') : (a' × a → R) → ℂ :=
  Pi.single (Function.uncurry ((1 : Matrix a' a' R).submatrix id f)) 1

variable {R}

/-- The point datum is `1` at the matrix of `f`. -/
@[simp] theorem pointDatum_uncurry_submatrix_one (f : a → a') :
    pointDatum R f (Function.uncurry ((1 : Matrix a' a' R).submatrix id f)) = 1 := by
  simp [pointDatum]

/-- The point datum vanishes away from the matrix of `f`. -/
@[simp] theorem pointDatum_of_ne (f : a → a') {y : a' × a → R}
    (hy : y ≠ Function.uncurry ((1 : Matrix a' a' R).submatrix id f)) : pointDatum R f y = 0 := by
  simp [pointDatum, hy]

end TauCeti.ThetaLift

namespace TauCeti.ThetaLift

open Matrix
open scoped Kronecker

variable {R : Type*} [CommSemiring R] {a a' : Type*} [Fintype a] [DecidableEq a] [Fintype a']
  [DecidableEq a']

/-- **Invariance of the point datum.** If `u' M = M u` for the matrix `M` of `f`, the point datum
of `f` is invariant under `x ↦ u'⁻¹ x u` on `a' × a` matrices, written on matrix coordinates as
`u'⁻¹ ⊗ₖ uᵀ`, the form in which `TauCeti.WeilData.pairWeilRep_ofFinite_modDatum` acts. -/
theorem pointDatum_kronecker_mulVec (f : a → a') {u : GL a R} {u' : GL a' R}
    (h : (u' : Matrix a' a' R) * (1 : Matrix a' a' R).submatrix id f =
      (1 : Matrix a' a' R).submatrix id f * (u : Matrix a a R)) (r : a' × a → R) :
    pointDatum R f (((u'⁻¹ : GL a' R) : Matrix a' a' R) ⊗ₖ (u : Matrix a a R)ᵀ *ᵥ r) =
      pointDatum R f r := by
  set M := (1 : Matrix a' a' R).submatrix id f
  -- `x ↦ u'⁻¹ x u` fixes `M` and is injective.
  have hM : ((u'⁻¹ : GL a' R) : Matrix a' a' R) * M * (u : Matrix a a R) = M := by
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, u'.inv_mul, Matrix.one_mul]
  obtain ⟨X, rfl⟩ : ∃ X : Matrix a' a R, Function.uncurry X = r := ⟨Function.curry r, rfl⟩
  rw [Matrix.kronecker_mulVec_uncurry, Matrix.transpose_transpose]
  by_cases hX : X = M
  · rw [hX, hM]
  · have hX' : ((u'⁻¹ : GL a' R) : Matrix a' a' R) * X * (u : Matrix a a R) ≠ M := by
      intro hc
      have key := Matrix.GeneralLinearGroup.coe_mul_coe_inv_mul_mul_coe_mul_coe_inv u' u X
      rw [hc, h, Matrix.mul_assoc, u.mul_inv, Matrix.mul_one] at key
      exact hX key.symm
    rw [pointDatum_of_ne f fun hc ↦ hX' (Function.uncurry_injective hc),
      pointDatum_of_ne f fun hc ↦ hX (Function.uncurry_injective hc)]

end TauCeti.ThetaLift
