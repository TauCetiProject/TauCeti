/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.PointDatum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Invertible matrices fixing the point datum

For an injection `f : a ↪ a'` with matrix `M = (1 : Matrix a' a' R).submatrix id f`, the
extension `u' = f.extendGL R u` of an invertible matrix `u` on `a` by the identity satisfies
`u' M = M u`. Whenever `u' M = M u`, the map `x ↦ u'⁻¹ x u` on `a' × a` matrices fixes `M`, so it
fixes the point datum `TauCeti.ThetaLift.pointDatum R f`, the indicator function of `M`. Written
on matrix coordinates through the Kronecker product, this is the form in which the finite Weil
representation `TauCeti.WeilData.pairWeilRep_ofFinite_modDatum` of a pair `(u', u)` acts on the
datum of a lift along a row of the triangle of a theta-lift chain.

## Main results

* `TauCeti.ThetaLift.coe_extendGL_mul_submatrix_one`: `f.extendGL R u` intertwines `M` with `u`.
* `TauCeti.ThetaLift.eq_one_of_mul_submatrix_one_eq`: a matrix fixing `M` whose columns off the
  range of `f` are those of `1` is `1`.
* `TauCeti.ThetaLift.kroneckerMap_transpose_mulVec_uncurry`: `(A ⊗ Bᵀ) vec X = vec (A X B)` on
  the coordinates `a' × a` of a matrix.
* `TauCeti.ThetaLift.pointDatum_kroneckerMap_mulVec`: the point datum is invariant under
  `u'⁻¹ ⊗ uᵀ` when `u' M = M u`.

## Attribution

Adapted from the invariance of `New.Exchange.pointDatum` in
`src/New/Determinant/Chain/SquareLaw.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), where the
larger index type is `a ⊕ b` and the extension is the block diagonal matrix `diag(u, 1)`.
-/

public section

noncomputable section

open Matrix
open scoped Kronecker

namespace TauCeti.ThetaLift

variable {R : Type*} [CommRing R] {a a' : Type*} [Fintype a] [DecidableEq a] [Fintype a']
  [DecidableEq a']

/-- The extension `f.extendGL R u` of `u` by the identity along `f : a ↪ a'` intertwines the matrix
`M` of `f` with `u`: `f.extendGL R u * M = M * u`. -/
theorem coe_extendGL_mul_submatrix_one (f : a ↪ a') (u : GL a R) :
    (f.extendGL R u : Matrix a' a' R) * (1 : Matrix a' a' R).submatrix id f =
      (1 : Matrix a' a' R).submatrix id f * (u : Matrix a a R) := by
  ext x j
  by_cases hx : x ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hx
    simp [Matrix.mul_apply, Matrix.one_apply, f.injective.eq_iff]
  · have hx' (l : a) : x ≠ f l := fun h ↦ hx ⟨l, h.symm⟩
    simp [Matrix.mul_apply, Matrix.one_apply,
      Function.Embedding.coe_extendGL_apply_of_notMem_left _ hx, hx']

omit [Fintype a] [DecidableEq a] in
/-- A matrix fixing the matrix `M` of an injection `f` (`u M = M`) whose columns off the image of
`f` are those of `1` is `1`. -/
theorem eq_one_of_mul_submatrix_one_eq (f : a ↪ a') {u : Matrix a' a' R}
    (h₁ : u * (1 : Matrix a' a' R).submatrix id f = (1 : Matrix a' a' R).submatrix id f)
    (h₂ : ∀ x y, y ∉ Set.range f → u x y = (1 : Matrix a' a' R) x y) : u = 1 := by
  ext x y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨b, rfl⟩ := hy
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h₁ x) b
  · exact h₂ x y hy

/-- **The Kronecker action on matrix coordinates**: `(A ⊗ Bᵀ) vec X = vec (A X B)`, for the
coordinates `n' × n` of a matrix `X`. -/
theorem kroneckerMap_transpose_mulVec_uncurry {n n' : Type*} [Fintype n] [Fintype n']
    (A : Matrix n' n' R) (B : Matrix n n R) (X : Matrix n' n R) :
    (A ⊗ₖ Bᵀ) *ᵥ Function.uncurry X = Function.uncurry (A * X * B) := by
  have h : Function.uncurry X = vec Xᵀ := rfl
  rw [h, kronecker_mulVec_vec, ← transpose_mul, ← transpose_mul, Matrix.mul_assoc A]
  rfl

/-- If `u' M = M u` for the matrix `M` of `f`, the point datum of `f` is invariant under
`x ↦ u'⁻¹ x u` on matrix coordinates, in the Kronecker form of
`TauCeti.WeilData.pairWeilRep_ofFinite_modDatum`. -/
theorem pointDatum_kroneckerMap_mulVec (f : a ↪ a') {u : GL a R} {u' : GL a' R}
    (h : (u' : Matrix a' a' R) * (1 : Matrix a' a' R).submatrix id f =
      (1 : Matrix a' a' R).submatrix id f * (u : Matrix a a R)) (r : a' × a → R) :
    pointDatum R f (((u'⁻¹ : GL a' R) : Matrix a' a' R) ⊗ₖ (u : Matrix a a R)ᵀ *ᵥ r) =
      pointDatum R f r := by
  set M := (1 : Matrix a' a' R).submatrix id f
  -- `x ↦ u'⁻¹ x u` fixes `M` and is injective.
  have hM : ((u'⁻¹ : GL a' R) : Matrix a' a' R) * M * (u : Matrix a a R) = M := by
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul]
  obtain ⟨X, rfl⟩ : ∃ X : Matrix a' a R, Function.uncurry X = r := ⟨Function.curry r, rfl⟩
  rw [kroneckerMap_transpose_mulVec_uncurry]
  by_cases hX : X = M
  · rw [hX, hM]
  · have hX' : ((u'⁻¹ : GL a' R) : Matrix a' a' R) * X * (u : Matrix a a R) ≠ M := by
      intro hc
      apply hX
      have h1 : (u' : Matrix a' a' R) * ((u'⁻¹ : GL a' R) : Matrix a' a' R) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : (u : Matrix a a R) * ((u⁻¹ : GL a R) : Matrix a a R) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have key : (u' : Matrix a' a' R) * (((u'⁻¹ : GL a' R) : Matrix a' a' R) * X *
          (u : Matrix a a R)) * ((u⁻¹ : GL a R) : Matrix a a R) = X := by
        simp only [Matrix.mul_assoc]
        rw [h2, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [hc, h, Matrix.mul_assoc, h2, Matrix.mul_one] at key
      exact key.symm
    have hinj {Y Z : Matrix a' a R} (hYZ : Function.uncurry Y = Function.uncurry Z) : Y = Z :=
      congrArg Function.curry hYZ
    rw [pointDatum_of_ne f fun hc ↦ hX' (hinj hc), pointDatum_of_ne f fun hc ↦ hX (hinj hc)]

end TauCeti.ThetaLift
