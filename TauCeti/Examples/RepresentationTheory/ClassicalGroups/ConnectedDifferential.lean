/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.SpecialOrthogonal
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Symplectic

/-!
# Fixed vectors of the standard symplectic and special orthogonal representations

For a rational representation of `Sp₂ᵣ(ℂ)` or `SOₙ(ℂ)` the fixed vectors are those killed by the Lie
algebra, so they can be found by linear algebra with a few matrices. These examples do so for the
representations on column vectors: the element `diag(1, -1)` of `𝔰𝔭₂(ℂ)` alone shows that `Sp₂(ℂ)`
fixes no nonzero vector of `ℂ²`, and the elementary skew-symmetric matrices show the same for
`SO₃(ℂ)` on `ℂ³`.
-/

open Matrix TauCeti

attribute [local instance] starRingOfComm
attribute [local instance 100] LieRing.ofAssociativeRing

-- `diag(1, -1)` lies in `𝔰𝔭₂(ℂ)`.
example : fromBlocks 1 0 0 (-1) ∈ LieAlgebra.Symplectic.sp (Fin 1) ℂ := by
  rw [LieAlgebra.Symplectic.mem_sp_iff_mul_J_add_J_mul_transpose_eq_zero]
  simp [J, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_add]

-- It acts on `ℂ²` with weights `1` and `-1`.
example (h : fromBlocks 1 0 0 (-1) ∈ LieAlgebra.Symplectic.sp (Fin 1) ℂ)
    (w : Fin 1 ⊕ Fin 1 → ℂ) :
    (Symplectic.hasCoefficientsIn_stdSymplecticRep ℂ 1).spDifferential ⟨_, h⟩ w =
      Sum.elim (w ∘ Sum.inl) (-(w ∘ Sum.inr)) := by
  simp [fromBlocks_mulVec, neg_mulVec]

-- `Sp₂(ℂ)` fixes no nonzero vector of `ℂ²`.
example : (stdSymplecticRep ℂ 1).invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ funext fun i ↦ ?_
  have hX : fromBlocks 1 0 0 (-1) ∈ LieAlgebra.Symplectic.sp (Fin 1) ℂ := by
    rw [LieAlgebra.Symplectic.mem_sp_iff_mul_J_add_J_mul_transpose_eq_zero]
    simp [J, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_add]
  have hi := congrFun (((Symplectic.hasCoefficientsIn_stdSymplecticRep ℂ
    1).mem_invariants_iff_forall_spDifferential_apply_eq_zero w).mp hw ⟨_, hX⟩) i
  rcases i with i | i <;> simpa [fromBlocks_mulVec, neg_mulVec] using hi

-- `SO₃(ℂ)` fixes no nonzero vector of `ℂ³`.
example (ρ : Representation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℂ) (Fin 3 → ℂ))
    (hρ : ∀ g, ρ g = Matrix.mulVecLin (g : Matrix (Fin 3) (Fin 3) ℂ)) : ρ.invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ funext fun j ↦ ?_
  have h := Representation.hasCoefficientsIn_polynomialFunctions_of_apply_eq_mulVecLin hρ
  have hij (i : Fin 3) (hi : i ≠ j) : w j = 0 := by
    have hX : single i j (1 : ℂ) - single j i 1 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℂ := by
      simp [LieAlgebra.Orthogonal.mem_so]
    have hw' := congrFun
      ((h.mem_invariants_iff_forall_soDifferential_apply_eq_zero w).mp hw ⟨_, hX⟩) i
    rw [h.soDifferential_of_apply_eq_mulVecLin hρ] at hw'
    simpa [sub_mulVec, single_mulVec, hi, hi.symm] using hw'
  fin_cases j
  exacts [hij 1 (by decide), hij 0 (by decide), hij 0 (by decide)]
