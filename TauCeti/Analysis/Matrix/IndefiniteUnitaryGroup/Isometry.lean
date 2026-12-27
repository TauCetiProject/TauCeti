/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.BallDist
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball

/-!
# `U(1, n)` preserves the distance on the unit ball, which is a metric

An element `g` of `U(1, q)` acts on `EuclideanSpace 𝕜 q` by the fractional linear map
`ballMap g`. By the transformation rules `Matrix.GeneralLinearGroup.one_sub_inner_ballMap` and
`Matrix.GeneralLinearGroup.one_sub_norm_ballMap_sq`, the factors `‖ballMapDenom g w‖` and
`‖ballMapDenom g w'‖` cancel in the argument of `arcosh` in `TauCeti.ballDist`, so `ballMap g`
preserves `TauCeti.ballDist`.

Since `U(1, q)` acts transitively on the open unit ball, one of two points may be taken to be the
origin (`TauCeti.exists_ballMap_eq_and_ballDist_eq`). From the case of the origin
(`TauCeti.ballDist_triangle_zero`, `TauCeti.ballDist_zero_left`) it follows that
`TauCeti.ballDist` is a metric on the open ball, and that any two points of the ball lie on the
image under `U(1, q)` of a geodesic line `s ↦ tanh (s / √2) • v` through the origin
(`TauCeti.ballDist_tanh_smul`).

## Main statements

* `Matrix.GeneralLinearGroup.ballDist_ballMap`: for `g ∈ U(1, q)`,
  `ballDist (g · w) (g · w') = ballDist w w'` wherever both denominators do not vanish, in
  particular on the closed unit ball.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.ballDist_smul_smul`: `PU(1, q)` preserves the
  distance on the open ball.
* `TauCeti.exists_ballMap_eq_and_ballDist_eq`: two points of the open ball are the images of `0` and
  a point `x` under some `g ∈ U(1, q)`, and their distance is `√2 * artanh ‖x‖`.
* `TauCeti.ballDist_eq_of_eq_smul_sumElim_one`: the distance in terms of the form of signature
  `(1, q)` on the lines spanned by `(1, w)` and `(1, w')`.
* `TauCeti.ballDist_triangle`: the triangle inequality.
* `TauCeti.ballDist_eq_zero_iff`: the distance of distinct points of the open ball is not `0`.
* `TauCeti.exists_ballMap_eq_tanh_smul`: any two points of the open ball lie on a geodesic line.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open LieAlgebra.Orthogonal Matrix TauCeti.Matrix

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

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

open Matrix.GeneralLinearGroup Metric

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]

/-- **`PU(1, q)` preserves the distance on the open unit ball.** -/
@[simp]
theorem ballDist_smul_smul (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)
    (w w' : ball (0 : EuclideanSpace 𝕜 q) 1) :
    ballDist (γ • w : ball (0 : EuclideanSpace 𝕜 q) 1).val (γ • w').val =
      ballDist w.val w'.val := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
  rw [coe_mk_smul_ball, coe_mk_smul_ball]
  exact ballDist_ballMap g.property
    (ballMapDenom_ne_zero g.property (mem_ball_zero_iff.1 w.property).le)
    (ballMapDenom_ne_zero g.property (mem_ball_zero_iff.1 w'.property).le)

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

namespace TauCeti

open Matrix.GeneralLinearGroup Metric Real

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] {x y z w w' : EuclideanSpace 𝕜 q}

/-- **The distance on the ball in terms of the form of signature `(1, q)`**: if the vectors `x` and
`y` span the lines of `(1, w)` and `(1, w')`, then
`ballDist w w' = √2 * arcosh (‖⟨x, y⟩‖ / √(⟨x, x⟩ ⟨y, y⟩))` for the form
`⟨x, y⟩ = star x ⬝ᵥ J *ᵥ y` with `J = diag(1, -1, …, -1)`. -/
theorem ballDist_eq_of_eq_smul_sumElim_one [DecidableEq q] {x y : Fin 1 ⊕ q → 𝕜} {c c' : 𝕜}
    (hc : c ≠ 0) (hc' : c' ≠ 0) (hx : x = c • (Sum.elim 1 w.ofLp : Fin 1 ⊕ q → 𝕜))
    (hy : y = c' • (Sum.elim 1 w'.ofLp : Fin 1 ⊕ q → 𝕜)) :
    ballDist w w' = √2 * arcosh (‖star x ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ y‖ /
      √(RCLike.re (star x ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ x) *
        RCLike.re (star y ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ y))) := by
  have hform (a a' : 𝕜) (u v : EuclideanSpace 𝕜 q) :
      star (a • (Sum.elim 1 u.ofLp : Fin 1 ⊕ q → 𝕜)) ⬝ᵥ
          indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ (a' • (Sum.elim 1 v.ofLp : Fin 1 ⊕ q → 𝕜)) =
        star a * a' * (1 - inner 𝕜 u v) := by
    rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul,
      star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one, smul_eq_mul, smul_eq_mul,
      mul_assoc]
  have hself (a : 𝕜) (u : EuclideanSpace 𝕜 q) :
      RCLike.re (star a * a * (1 - inner 𝕜 u u)) = ‖a‖ ^ 2 * (1 - ‖u‖ ^ 2) := by
    rw [RCLike.star_def, RCLike.conj_mul, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hx, hy, hform, hform, hform, hself, hself, norm_mul, norm_mul, norm_star, ballDist_def]
  have hs : ‖c‖ ^ 2 * (1 - ‖w‖ ^ 2) * (‖c'‖ ^ 2 * (1 - ‖w'‖ ^ 2)) =
      (‖c‖ * ‖c'‖) ^ 2 * ((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)) := by ring
  rw [hs, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), mul_div_mul_left _ _ (by positivity)]

/-- **The triangle inequality** for the distance on the open unit ball. The first point may lie on
the unit sphere and the third point need not lie in the ball: then their distance is the junk
value `0`. -/
theorem ballDist_triangle (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) (z : EuclideanSpace 𝕜 q) :
    ballDist x z ≤ ballDist x y + ballDist y z := by
  classical
  by_cases hxz : ‖x‖ < 1 ∧ ‖z‖ < 1
  swap
  · rw [ballDist_eq_zero_of_not_lt hx hxz]
    exact add_nonneg (ballDist_nonneg hx y) (ballDist_nonneg hy.le z)
  obtain ⟨hx, hz⟩ := hxz
  obtain ⟨g, rfl⟩ := indefiniteUnitaryGroup.exists_ballMap_zero_eq hy
  obtain ⟨x', hx', rfl⟩ := surjOn_ballMap_ball g.property (mem_ball_zero_iff.2 hx)
  obtain ⟨z', hz', rfl⟩ := surjOn_ballMap_ball g.property (mem_ball_zero_iff.2 hz)
  have hd {w : EuclideanSpace 𝕜 q} (hw : w ∈ ball 0 1) :=
    ballMapDenom_ne_zero g.property (mem_ball_zero_iff.1 hw).le
  have h0 : (0 : EuclideanSpace 𝕜 q) ∈ ball 0 1 := mem_ball_self one_pos
  rw [ballDist_ballMap g.property (hd hx') (hd hz'), ballDist_ballMap g.property (hd hx') (hd h0),
    ballDist_ballMap g.property (hd h0) (hd hz')]
  exact ballDist_triangle_zero (mem_ball_zero_iff.1 hx').le _

/-- **One of two points may be taken to be the origin**: for `w` and `w'` in the open unit ball,
some `g ∈ U(1, q)` carries `0` to `w` and a point `x` of the open ball to `w'`. As `g` preserves the
distance, `d(w, w') = d(0, x) = √2 * artanh ‖x‖`. -/
theorem exists_ballMap_eq_and_ballDist_eq [DecidableEq q] (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q 𝕜, ∃ x : EuclideanSpace 𝕜 q, ‖x‖ < 1 ∧
      ballMap (g : Matrix.GeneralLinearGroup (Fin 1 ⊕ q) 𝕜) 0 = w ∧
      ballMap (g : Matrix.GeneralLinearGroup (Fin 1 ⊕ q) 𝕜) x = w' ∧
      ballDist w w' = √2 * artanh ‖x‖ := by
  obtain ⟨g, rfl⟩ := indefiniteUnitaryGroup.exists_ballMap_zero_eq hw
  obtain ⟨x, hx, rfl⟩ := surjOn_ballMap_ball g.property (mem_ball_zero_iff.2 hw')
  rw [mem_ball_zero_iff] at hx
  refine ⟨g, x, hx, rfl, rfl, ?_⟩
  rw [ballDist_ballMap g.property (ballMapDenom_ne_zero g.property (by simp))
    (ballMapDenom_ne_zero g.property hx.le), ballDist_zero_left]

/-- **The distance on the open unit ball separates points.** -/
theorem ballDist_eq_zero_iff (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) : ballDist w w' = 0 ↔ w = w' := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ballDist_self w⟩
  obtain ⟨g, x, hx, rfl, rfl, hd⟩ := exists_ballMap_eq_and_ballDist_eq hw hw'
  by_contra hne
  -- A point `x ≠ 0` of the open ball has `artanh ‖x‖ > 0`, so `√2 * artanh ‖x‖ ≠ 0`.
  have hx0 : x ≠ 0 := fun hx0 ↦ hne (by rw [hx0])
  exact (mul_pos (by positivity) (artanh_pos ⟨norm_pos_iff.2 hx0, hx⟩)).ne' (hd.symm.trans h)

/-- Distinct points of the open unit ball have positive distance. -/
theorem ballDist_pos_iff (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) : 0 < ballDist w w' ↔ w ≠ w' := by
  rw [(ballDist_nonneg hw.le w').lt_iff_ne', ne_eq, ballDist_eq_zero_iff hw hw']

/-- **Any two points of the ball lie on a geodesic line**: for `w` and `w'` in the open unit ball
there are `g ∈ U(1, q)` and a unit vector `v` such that `w` and `w'` are the points of parameters
`0` and `d(w, w')` of the image under `g` of the geodesic line `s ↦ tanh (s / √2) • v`
(`TauCeti.ballDist_tanh_smul`). -/
theorem exists_ballMap_eq_tanh_smul [DecidableEq q] [Nonempty q] (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q 𝕜, ∃ v : EuclideanSpace 𝕜 q, ‖v‖ = 1 ∧
      ballMap (g : Matrix.GeneralLinearGroup (Fin 1 ⊕ q) 𝕜) 0 = w ∧
      ballMap (g : Matrix.GeneralLinearGroup (Fin 1 ⊕ q) 𝕜)
        ((tanh (ballDist w w' / √2) : 𝕜) • v) = w' := by
  obtain ⟨g, x, hx, hg, rfl, hd⟩ := exists_ballMap_eq_and_ballDist_eq hw hw'
  obtain ⟨v, hv, hvx⟩ : ∃ v : EuclideanSpace 𝕜 q, ‖v‖ = 1 ∧ (‖x‖ : 𝕜) • v = x := by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨EuclideanSpace.single (Classical.arbitrary q) 1, by simp, by simp⟩
    · have hn : (‖x‖ : 𝕜) ≠ 0 := by simpa using hx0
      exact ⟨(‖x‖ : 𝕜)⁻¹ • x, by simp [norm_smul, hx0], smul_inv_smul₀ hn x⟩
  refine ⟨g, v, hv, hg, ?_⟩
  rw [hd, mul_div_cancel_left₀ _ (by positivity), tanh_artanh ⟨by linarith [norm_nonneg x], hx⟩,
    hvx]

end TauCeti
