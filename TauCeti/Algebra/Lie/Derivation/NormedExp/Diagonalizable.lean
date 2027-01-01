/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.Lie.Derivation.NormedExp
import Mathlib.Analysis.SpecialFunctions.Exponential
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
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · -- In a basis of eigenvectors, compare coordinates: `e ^ c = e ^ (-c)` only for `c = 0`.
    obtain ⟨b, ν, hb⟩ := End.exists_basis_apply_eq_smul hD
    simp only [LieDerivation.coeFn_coe] at hb
    have hneg (i) : (-D) (b i) = (-ν i) • b i := by simp [hb]
    rw [symm_normedExp, ← b.sum_repr x] at hx
    simp only [map_sum, map_smul, normedExp_apply_of_apply_eq_smul _ (hb _),
      normedExp_apply_of_apply_eq_smul _ (hneg _), smul_smul] at hx
    rw [← b.sum_repr x, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congrArg (b.repr · i) hx
    simp only [b.repr_sum_self, ← Real.exp_eq_exp_ℝ, mul_eq_mul_left_iff, Real.exp_eq_exp] at hi
    rcases hi with hi | hi
    · simp [hb, self_eq_neg.mp hi]
    · simp [hi]
  · rw [symm_normedExp, normedExp_apply_of_apply_eq_zero _ hx,
      normedExp_apply_of_apply_eq_zero _ (by simp [hx])]

/-- For a derivation `D` diagonalizable over `ℝ`, the exponential of `D` fixes `x` exactly when
`D x = 0`. -/
theorem normedExp_apply_eq_self_iff (hD : ⨆ c : ℝ, End.eigenspace (D : L →ₗ[ℝ] L) c = ⊤) :
    D.normedExp x = x ↔ D x = 0 := by
  refine ⟨fun hx ↦ (normedExp_apply_eq_symm_normedExp_apply_iff hD).mp ?_,
    D.normedExp_apply_of_apply_eq_zero⟩
  rw [hx, eq_comm, LieEquiv.symm_apply_eq, hx]

end LieDerivation
