/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Determinant-one endomorphisms in rank two

If a rank-two endomorphism has determinant one and its difference from the identity has
determinant zero, then that difference is square-zero.
-/

public section

open Module

namespace Module.End

variable {O T : Type*} [CommRing O] [AddCommGroup T] [Module O T]

/-- On a rank-two module over a commutative ring, a determinant-one endomorphism
whose difference from the identity has determinant zero has square-zero difference. -/
theorem sub_one_sq_eq_zero_of_det_eq_one_of_det_sub_one_eq_zero
    (u : End O T) (hrank : finrank O T = 2) (hdet : LinearMap.det u = 1)
    (hd : LinearMap.det (u - 1) = 0) : (u - 1) ^ 2 = 0 := by
  nontriviality T
  have := Module.nontrivial O T
  classical
  -- In the absence of a finite basis the determinant is one.
  have hb : ∃ s : Finset T, Nonempty (Basis s O T) := by
    by_contra hb
    simp [LinearMap.det_def, hb] at hd
  obtain ⟨_, ⟨b'⟩⟩ := hb
  have : Module.Free O T := Module.Free.of_basis b'
  have : Module.Finite O T := Module.Finite.of_basis b'
  let b := Module.finBasisOfFinrankEq O T hrank
  let A := LinearMap.toMatrixAlgEquiv b u
  have hA : A.det = 1 := by
    simpa only [A, LinearMap.toMatrixAlgEquiv_eq_toMatrix, LinearMap.det_toMatrix] using hdet
  have hD : (A - 1).det = 0 := by
    rw [← map_one (LinearMap.toMatrixAlgEquiv b), ← map_sub]
    simpa only [LinearMap.toMatrixAlgEquiv_eq_toMatrix, LinearMap.det_toMatrix] using
      hd
  have hD' : (1 - A).det = 0 := by
    rw [← neg_sub A 1, Matrix.det_neg, hD, mul_zero]
  have htr : A.trace = 2 := by
    have htrace := Matrix.det_one_sub_eq_two_sub_trace_of_det_eq_one hA
    rw [hD'] at htrace
    exact (sub_eq_zero.mp htrace.symm).symm
  have hc := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two A
  rw [htr, hA, one_smul] at hc
  apply (LinearMap.toMatrixAlgEquiv b).injective
  simp only [map_pow, map_sub, map_one, map_zero]
  calc
    (A - 1) ^ 2 = A ^ 2 - (2 : O) • A + 1 := by rw [two_smul]; noncomm_ring
    _ = 0 := by rw [hc]; abel

end Module.End
