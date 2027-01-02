/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.Lie.Derivation.NormedExp.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.LinearAlgebra.Basis.KernelRange
import TauCeti.LinearAlgebra.Eigenspace.Split

/-!
# Fixed points of the exponential of a diagonalizable derivation

Let `D` be a derivation of a finite-dimensional real Lie algebra whose eigenspaces span. On the
`c`-eigenspace of `D` the automorphism `exp D` acts by `e ^ c`, and `c ↦ e ^ c` is injective on `ℝ`.
So the fixed points of `exp D` form the kernel of `D`, and so do the elements on which `exp D` and
its inverse agree. This can fail for a derivation that is not diagonalizable over `ℝ`: the
exponential of a nonzero derivation can be the identity.

## Main results

* `LieDerivation.normedExp_apply_eq_symm_normedExp_apply_iff`: `exp D` and its inverse agree at `x`
  exactly when `D x = 0`.
* `LieDerivation.normedExp_apply_eq_self_iff`: `exp D` fixes `x` exactly when `D x = 0`.
-/

public section

open Module

namespace LieDerivation

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {D : LieDerivation ℝ L L}
  {x : L}

/-- For a derivation `D` diagonalizable over `ℝ`, the exponential of `D` and its inverse agree at
`x` exactly when `D x = 0`. -/
theorem normedExp_apply_eq_symm_normedExp_apply_iff
    (hD : ⨆ c : ℝ, End.eigenspace (D : L →ₗ[ℝ] L) c = ⊤) :
    D.normedExp x = D.normedExp.symm x ↔ D x = 0 := by
  -- In a basis of eigenvectors, `D` has the weights `c` and `exp D - exp (-D)` the weights
  -- `e ^ c - e ^ (-c)`. These vanish for the same `c`, so the two maps have the same kernel.
  obtain ⟨b, ν, hb⟩ := End.exists_basis_apply_eq_smul hD
  let E : L →ₗ[ℝ] L := D.normedExp.toLinearEquiv - D.normedExp.symm.toLinearEquiv
  have hE (i) : E (b i) = (Real.exp (ν i) - Real.exp (-ν i)) • b i := by
    have hbi : D (b i) = ν i • b i := by simpa only [LieDerivation.coeFn_coe] using hb i
    simp [E, symm_normedExp, normedExp_apply_of_apply_eq_smul _ hbi, Real.exp_eq_exp_ℝ, sub_smul,
      normedExp_apply_of_apply_eq_smul (-D) (x := b i) (μ := -ν i) (by simp [hbi])]
  have hker : LinearMap.ker E = LinearMap.ker (D : L →ₗ[ℝ] L) := by
    rw [b.ker_eq_span_image_of_apply_eq_smul b hE fun _ ↦ mem_nonZeroDivisors_of_ne_zero,
      b.ker_eq_span_image_of_apply_eq_smul b hb fun _ ↦ mem_nonZeroDivisors_of_ne_zero]
    simp only [sub_eq_zero, Real.exp_eq_exp, self_eq_neg]
  simpa [E, sub_eq_zero] using SetLike.ext_iff.mp hker x

/-- For a derivation `D` diagonalizable over `ℝ`, the exponential of `D` fixes `x` exactly when
`D x = 0`. -/
theorem normedExp_apply_eq_self_iff (hD : ⨆ c : ℝ, End.eigenspace (D : L →ₗ[ℝ] L) c = ⊤) :
    D.normedExp x = x ↔ D x = 0 := by
  refine ⟨fun hx ↦ (normedExp_apply_eq_symm_normedExp_apply_iff hD).mp ?_,
    D.normedExp_apply_of_apply_eq_zero⟩
  rw [hx, eq_comm, LieEquiv.symm_apply_eq, hx]

end LieDerivation
