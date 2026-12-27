/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.LinearAlgebra.End.OrbitType.Charpoly

/-!
# Examples of orbit types of endomorphisms

* The zero endomorphism of `K²` has orbit type `(1, 1)` at `X`, while a nilpotent Jordan block of
  size `2`, multiplication by the class of `X` on `K[X] ⧸ (X ^ 2)`, has orbit type `(2)` there. The
  two have the same characteristic polynomial.
* The identity of `Kⁿ` has orbit type `(1, …, 1)`, with `n` parts, at `X - 1`.
* The quarter turn of the real plane has no eigenvector. Its orbit type is `(1)` at the
  irreducible polynomial `X ^ 2 + 1`, a part of size `1` accounting for two dimensions.
-/

open Module Module.End Polynomial TauCeti.Polynomial

example {K : Type*} [Field K] :
    (orbitType (0 : End K (Fin 2 → K)) (monicIrreducibleX K)).2.parts = {1, 1} := by
  have h : aeval (0 : End K (Fin 2 → K)) (monicIrreducibleX K).val = 0 := by simp
  rw [orbitType_parts_of_aeval_eq_zero _ h, val_monicIrreducibleX, natDegree_X, finrank_fin_fun,
    Nat.div_one]
  rfl

example {K : Type*} [Field K] (n : ℕ) :
    (orbitType (1 : End K (Fin n → K)) (monicIrreducibleXSubC 1)).2.parts =
      Multiset.replicate n 1 := by
  simpa using (eq_smul_one_iff_orbitType (1 : End K (Fin n → K)) 1).1 (one_smul K _).symm

example {K : Type*} [Field K] :
    (orbitType (Algebra.lmul K (AdjoinRoot (X ^ 2 : K[X])) (AdjoinRoot.root _))
      (monicIrreducibleX K)).2.parts = {2} := by
  classical
  have h := orbitType_lmul_root_parts (monicIrreducibleX K) two_pos (monicIrreducibleX K)
  rwa [val_monicIrreducibleX, ite_eq_left rfl] at h

example : (orbitType (Matrix.mulVecLin !![0, -1; 1, (0 : ℝ)])
    ⟨X ^ 2 + 1, by monicity!, irreducible_X_sq_add_one ℝ⟩).2.parts = {1} := by
  rw [orbitType_parts_of_aeval_eq_zero, finrank_fin_fun,
    show (X ^ 2 + 1 : ℝ[X]).natDegree = 2 by compute_degree!]
  · rfl
  · ext v i
    fin_cases v <;> fin_cases i <;> simp [pow_two]
