/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.BallDist
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball

/-!
# `U(1, n)` preserves the distance on the unit ball

An element `g` of `U(1, q)` acts on `EuclideanSpace 𝕜 q` by the fractional linear map
`ballMap g`. By the transformation rules `Matrix.GeneralLinearGroup.one_sub_inner_ballMap` and
`Matrix.GeneralLinearGroup.one_sub_norm_ballMap_sq`, the factors `‖ballMapDenom g w‖` and
`‖ballMapDenom g w'‖` cancel in the argument of `arcosh` in `TauCeti.ballDist`, so `ballMap g`
preserves `TauCeti.ballDist`.

## Main statements

* `Matrix.GeneralLinearGroup.ballDist_ballMap`: for `g ∈ U(1, q)`,
  `ballDist (g · w) (g · w') = ballDist w w'` wherever both denominators do not vanish, in
  particular on the closed unit ball.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open TauCeti.Matrix

namespace Matrix.GeneralLinearGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {g : GL (Fin 1 ⊕ q) 𝕜} {w w' : EuclideanSpace 𝕜 q}

/-- **`U(1, q)` preserves the distance on the unit ball**: for `g ∈ U(1, q)`,
`ballDist (g · w) (g · w') = ballDist w w'` wherever both denominators do not vanish, in
particular on the closed unit ball (`Matrix.GeneralLinearGroup.ballMapDenom_ne_zero`). -/
theorem ballDist_ballMap (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (hw : ballMapDenom g w ≠ 0) (hw' : ballMapDenom g w' ≠ 0) :
    TauCeti.ballDist (ballMap g w) (ballMap g w') = TauCeti.ballDist w w' := by
  have hd : ‖ballMapDenom g w‖ * ‖ballMapDenom g w'‖ ≠ 0 := by positivity
  have hprod : (1 - ‖ballMap g w‖ ^ 2) * (1 - ‖ballMap g w'‖ ^ 2) =
      (1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2) / (‖ballMapDenom g w‖ * ‖ballMapDenom g w'‖) ^ 2 := by
    rw [one_sub_norm_ballMap_sq hg hw, one_sub_norm_ballMap_sq hg hw', mul_pow, div_mul_div_comm]
  have hinner : ‖1 - inner 𝕜 (ballMap g w) (ballMap g w')‖ =
      ‖1 - inner 𝕜 w w'‖ / (‖ballMapDenom g w‖ * ‖ballMapDenom g w'‖) := by
    rw [one_sub_inner_ballMap hg hw hw', norm_div, norm_mul, RCLike.norm_conj]
  have hd0 : 0 ≤ ‖ballMapDenom g w‖ * ‖ballMapDenom g w'‖ := by positivity
  have hsqrt : √((1 - ‖ballMap g w‖ ^ 2) * (1 - ‖ballMap g w'‖ ^ 2)) =
      √((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)) / (‖ballMapDenom g w‖ * ‖ballMapDenom g w'‖) := by
    rw [hprod, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hd0]
  -- The common factor `‖ballMapDenom g w‖ * ‖ballMapDenom g w'‖` cancels in the quotient.
  have harg : ‖1 - inner 𝕜 (ballMap g w) (ballMap g w')‖ /
        √((1 - ‖ballMap g w‖ ^ 2) * (1 - ‖ballMap g w'‖ ^ 2)) =
      ‖1 - inner 𝕜 w w'‖ / √((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)) := by
    rw [hinner, hsqrt, div_div_div_cancel_right₀ hd]
  rw [TauCeti.ballDist_def, TauCeti.ballDist_def, harg]

end Matrix.GeneralLinearGroup
