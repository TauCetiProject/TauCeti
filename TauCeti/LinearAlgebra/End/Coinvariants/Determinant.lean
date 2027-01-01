/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.End.Coinvariants
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Determinant-one endomorphisms with free rank-one coinvariants

Over a commutative ring, an endomorphism of a finite free module with free rank-one
coinvariants has determinant zero after subtracting the identity. In free rank two,
determinant one then forces this difference to be square-zero.

## Main results

* `Module.End.HasRankOneCoinvariants.det_sub_one_eq_zero`
* `Module.End.HasRankOneCoinvariants.sub_one_sq_eq_zero`
-/

public section

open Module

namespace Module.End

variable {O T : Type*} [CommRing O] [AddCommGroup T] [Module O T]

/-- Subtracting the identity from an endomorphism of a finite free module over a commutative
ring with free rank-one coinvariants gives determinant zero. -/
theorem HasRankOneCoinvariants.det_sub_one_eq_zero [Module.Free O T]
    [Module.Finite O T] {u : End O T} (h : HasRankOneCoinvariants u) :
    LinearMap.det (u - 1) = 0 := by
  obtain ⟨e⟩ := hasRankOneCoinvariants_iff.mp h
  obtain ⟨x, hx⟩ := (LinearMap.range (u - 1)).mkQ_surjective (e.symm 1)
  have hz := (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.det_smul_mem_range (u - 1) x)
  simpa only [Submodule.Quotient.mk_smul, ← Submodule.mkQ_apply, hx, map_smul,
    e.apply_symm_apply, smul_eq_mul, mul_one, map_zero] using congrArg e hz

/-- On a free rank-two module over a commutative ring, a determinant-one endomorphism
with free rank-one coinvariants has square-zero difference from the identity. -/
theorem HasRankOneCoinvariants.sub_one_sq_eq_zero [Module.Free O T]
    {u : End O T} (h : HasRankOneCoinvariants u) (hrank : finrank O T = 2)
    (hdet : LinearMap.det u = 1) : (u - 1) ^ 2 = 0 := by
  nontriviality T
  have := Module.nontrivial O T
  have : Module.Finite O T := Module.finite_of_finrank_pos (by rw [hrank]; decide)
  classical
  let b := Module.finBasisOfFinrankEq O T hrank
  let A := LinearMap.toMatrixAlgEquiv b u
  have hA : A.det = 1 := by
    simpa only [A, LinearMap.toMatrixAlgEquiv_eq_toMatrix, LinearMap.det_toMatrix] using hdet
  have hD : (A - 1).det = 0 := by
    rw [← map_one (LinearMap.toMatrixAlgEquiv b), ← map_sub]
    simpa only [LinearMap.toMatrixAlgEquiv_eq_toMatrix, LinearMap.det_toMatrix] using
      h.det_sub_one_eq_zero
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
