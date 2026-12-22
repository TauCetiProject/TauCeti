/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade
public import TauCeti.Order.Peck.Proctor

import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

/-!
# A Proctor structure on a finite chain

`TauCeti.exists_isProctorStructure_fin` gives a Proctor structure on `Fin (t + 1)` over any
commutative ring. Its commutator `U * D - D * U` acts on the basis vector at `v` by `2v - t`.
Over `ℚ`, Proctor's criterion `Module.End.IsProctorStructure.isPeck` gives the Peck property
of the chain.

The coefficients agree with the one-row case of the operators on Young diagrams in a
rectangle. For a row of length `v < t` in a rectangle of width `t`, adding the box in column
`c = v + 1` has weight `c(t - c + 1)`. Removing that box has weight one.

## References

* R. A. Proctor, *Representations of sl(2, ℂ) on posets and the Sperner property*, SIAM J.
  Algebraic Discrete Methods 3 (1982), 275–280.
* R. A. Proctor, *Solution of two difficult combinatorial problems with linear algebra*,
  Amer. Math. Monthly 89 (1982), 721–734, for the rectangular case.
-/

open Matrix

namespace TauCeti

/-- Over any commutative ring, the chain `Fin (t + 1)` has a Proctor structure of total rank
`t`. On each edge from `v` to `v + 1`, the raising coefficient is `(v + 1)(t - v)` and the
lowering coefficient is one. Raising kills the top basis vector and lowering kills the
bottom one. -/
public theorem exists_isProctorStructure_fin (K : Type*) [CommRing K] (t : ℕ) :
    ∃ U D : Module.End K (Fin (t + 1) → K),
      U.IsProctorStructure D t ∧
      ∀ v w : Fin (t + 1),
        U (Pi.single v 1) w =
          (if w.val = v.val + 1 then ((v.val : K) + 1) * (t - (v.val : K)) else 0) ∧
        D (Pi.single v 1) w = (if v.val = w.val + 1 then 1 else 0) := by
  let weight (v : Fin (t + 1)) := ((v.val : K) + 1) * (t - (v.val : K))
  let S : Matrix (Fin (t + 1)) (Fin (t + 1)) K := superdiagonalShift (t + 1)
  -- Row multiplication shifts up after weighting, while column multiplication shifts down.
  let U : Module.End K (Fin (t + 1) → K) := (diagonal weight * S).vecMulLinear
  let D : Module.End K (Fin (t + 1) → K) := S.mulVecLin
  have hU (v w : Fin (t + 1)) :
      U (Pi.single v 1) w = if w.val = v.val + 1 then weight v else 0 := by
    simp only [U, S, vecMulLinear_apply, single_one_vecMul, row_apply, diagonal_mul,
      superdiagonalShift_apply, mul_ite, mul_one, mul_zero]
  have hD (v w : Fin (t + 1)) :
      D (Pi.single v 1) w = if v.val = w.val + 1 then 1 else 0 := by
    simp only [D, S, mulVecLin_apply, mulVec_single_one, col_apply, superdiagonalShift_apply]
  refine ⟨U, D, ⟨?_, ?_, ?_⟩, fun v w ↦ ⟨hU v w, hD v w⟩⟩
  · simp +contextual [Module.End.isOrderRaising_iff, hU, Fin.covBy_iff, eq_comm]
  · simp +contextual [Module.End.isOrderLowering_iff, hD, Fin.covBy_iff, eq_comm]
  · let e := Pi.basisFun K (Fin (t + 1))
    have up (i : Fin t) : U (e i.castSucc) = weight i.castSucc • e i.succ := by
      ext w
      simp [e, hU, Pi.single_apply, Fin.ext_iff]
    have down (i : Fin t) : D (e i.succ) = e i.castSucc := by
      ext w
      simp [e, hD, Pi.single_apply, Fin.ext_iff, eq_comm]
    -- Each composition contributes the weight of the adjacent edge, or zero if absent.
    refine e.ext fun v ↦ ?_
    have hUD : U (D (e v)) = (v.val * ((t : K) + 1 - v.val)) • e v := by
      cases v using Fin.cases with
      | zero =>
        have h : D (e 0) = 0 := by ext w; simp [e, hD]
        simp [h]
      | succ i => simp [down, up, weight]
    have hDU : D (U (e v)) = weight v • e v := by
      cases v using Fin.lastCases with
      | last =>
        have h : U (e (Fin.last t)) = 0 := by ext w; simp [e, hU, weight]
        simp [h, weight]
      | cast i => rw [up, map_smul, down]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hUD, hDU, ← sub_smul]
    simp only [e, Pi.basisFun_apply, gradeOp_single, Fin.grade_eq_val, weight]
    ring_nf

end TauCeti
