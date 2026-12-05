/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# Primitive vectors and integral matrices

If the image of an integral linear map contains a primitive vector, its matrix entries
have an integral linear combination equal to one. This supplies coefficients that recover
scalar multiples of the operator over every commutative value ring.

A primitive vector of `ℤⁿ` is a column, in any chosen position, of a matrix of `GL_n(ℤ)`, since it
extends to a basis of `ℤⁿ`. So `GL_n(ℤ)` carries a standard basis vector to any primitive vector.
-/

public section

namespace LinearMap

/-- The matrix entries of an integral linear map whose image contains a primitive vector
have an integral linear combination equal to one. -/
theorem exists_sum_smul_toMatrix_eq_one_of_isPrimitive
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {η κ : Type*} [Fintype η] [Fintype κ] [DecidableEq η]
    (f : M →ₗ[ℤ] N) (b : Module.Basis η ℤ M) (d : Module.Basis κ ℤ N) (m : M)
    (hm : TauCeti.IsPrimitive (f m)) :
    ∃ c : κ → η → ℤ, ∑ s, ∑ r, c r s • toMatrix b d f r s = 1 := by
  obtain ⟨ℓ, hℓ⟩ := TauCeti.isPrimitive_def.mp hm
  refine ⟨fun r s ↦ ℓ (d r) * b.repr m s, ?_⟩
  simp only [toMatrix_apply, zsmul_eq_mul, Int.cast_id]
  calc
    _ = ∑ s, b.repr m s * ∑ r, d.repr (f (b s)) r * ℓ (d r) := by
      simp_rw [Finset.mul_sum]
      congr 1
      ext s
      congr 1
      ext r
      ring
    _ = ∑ s, b.repr m s * ℓ (f (b s)) := by
      congr 1
      ext s
      simpa only [zsmul_eq_mul, Int.cast_id] using
        congrArg (b.repr m s * ·) (d.apply_eq_sum_repr_zsmul ℓ (f (b s))).symm
    _ = ℓ (f m) := by
      simpa only [LinearMap.comp_apply, zsmul_eq_mul, Int.cast_id] using
        (b.apply_eq_sum_repr_zsmul (ℓ.comp f) m).symm
    _ = 1 := hℓ

end LinearMap

namespace TauCeti

open Matrix

/-- **A primitive vector of `ℤⁿ` is a column of a matrix of `GL_n(ℤ)`, in any position.** The
vector extends to a basis of `ℤⁿ` having it as `i`-th member, and the matrix has that basis as its
columns. -/
theorem IsPrimitive.exists_mulVec_single_eq {n : ℕ} {v : Fin n → ℤ} (hv : IsPrimitive v)
    (i : Fin n) :
    ∃ U : GL (Fin n) ℤ, (U : Matrix (Fin n) (Fin n) ℤ) *ᵥ Pi.single i 1 = v := by
  classical
  have : NeZero n := ⟨i.pos.ne'⟩
  obtain ⟨f, hf⟩ := isPrimitive_def.mp hv
  obtain ⟨e, -, he⟩ := ((Pi.basisFun ℤ (Fin n)).exists_basis_eq_iff 0 v).2
    ⟨f, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hf⟩
  -- Move the vector from position `0` to position `i`.
  let e' := e.reindex (Equiv.swap 0 i)
  refine ⟨(Pi.basisFun ℤ (Fin n)).toGL e'.equivFun.symm, ?_⟩
  rw [Module.Basis.coe_toGL, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_mulVec,
    LinearEquiv.coe_toLinearMap, Basis.equivFun_symm_single]
  simp [e', he]

end TauCeti
