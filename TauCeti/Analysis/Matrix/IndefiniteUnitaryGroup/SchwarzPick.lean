/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.InnerProductSpace.Euclidean.BallDist
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Biholomorphism
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Isometry

/-!
# The Schwarz-Pick contraction between complex balls

A holomorphic map `f` from the open unit ball of `EuclideanSpace ℂ p` into the open unit ball of
`EuclideanSpace ℂ q` does not increase the closed-form distance `TauCeti.ballDist`:
`ballDist (f x) (f y) ≤ ballDist x y` for `x` and `y` in the open unit ball. The index types `p`
and `q` can differ.

The proof reduces to the Schwarz lemma `Complex.norm_le_norm_of_mapsTo_ball`. By transitivity of
`U(1, p)` on the ball (`TauCeti.Matrix.indefiniteUnitaryGroup.exists_ballMap_zero_eq`), choose `g`
with `g · 0 = x` and `h` with `h · 0 = f x`. The map `h⁻¹ ∘ f ∘ g` is holomorphic, maps the ball
into itself and fixes `0`, so it does not increase the norm. The distance is invariant under
`U(1, ·)` (`Matrix.GeneralLinearGroup.ballDist_ballMap`), and the distance from the origin
`ballDist 0 w = √2 * artanh ‖w‖` (`TauCeti.ballDist_zero_left`) is monotone in `‖w‖`.

## Main statements

* `TauCeti.ballDist_le_ballDist_of_mapsTo_ball`: the Schwarz-Pick contraction.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Metric Real Set Matrix.GeneralLinearGroup TauCeti.Matrix.indefiniteUnitaryGroup

namespace TauCeti

/-- **The Schwarz-Pick contraction**: a holomorphic map `f` from the open unit ball of
`EuclideanSpace ℂ p` into the open unit ball of `EuclideanSpace ℂ q` does not increase the
distance: `ballDist (f x) (f y) ≤ ballDist x y` for `x` and `y` in the open unit ball. -/
theorem ballDist_le_ballDist_of_mapsTo_ball {p q : Type*} [Fintype p] [Fintype q]
    {f : EuclideanSpace ℂ p → EuclideanSpace ℂ q} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1)) {x y : EuclideanSpace ℂ p} (hx : x ∈ ball 0 1)
    (hy : y ∈ ball 0 1) : ballDist (f x) (f y) ≤ ballDist x y := by
  classical
  obtain ⟨g, rfl⟩ := exists_ballMap_zero_eq (mem_ball_zero_iff.mp hx)
  obtain ⟨h, hh⟩ := exists_ballMap_zero_eq (mem_ball_zero_iff.mp (hmaps hx))
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ ball (0 : EuclideanSpace ℂ p) 1,
      ballMap (g : GL (Fin 1 ⊕ p) ℂ) z = y :=
    ⟨_, mapsTo_ballMap_ball (inv_mem g.property) hy,
      ballMap_ballMap_inv_of_mem g.property (mem_ball_zero_iff.mp hy).le⟩
  have hg := mapsTo_ballMap_ball g.property
  have hh' := inv_mem h.property
  have h0 : ‖(0 : EuclideanSpace ℂ p)‖ ≤ 1 := by simp
  have h0' : ‖(0 : EuclideanSpace ℂ q)‖ ≤ 1 := by simp
  -- The normalized map `h⁻¹ ∘ f ∘ g` fixes `0`.
  have hfix : ballMap (h : GL (Fin 1 ⊕ q) ℂ)⁻¹ (f (ballMap g 0)) = 0 := by
    rw [← hh, ballMap_inv_ballMap_of_mem h.property h0']
  -- The Schwarz lemma for `h⁻¹ ∘ f ∘ g`, which fixes `0`.
  have hschwarz : ‖ballMap (h : GL (Fin 1 ⊕ q) ℂ)⁻¹ (f (ballMap g z))‖ ≤ ‖z‖ := by
    simpa only [Function.comp_apply] using Complex.norm_le_norm_of_mapsTo_ball
      ((differentiableOn_ballMap_ball hh').comp
        (hf.comp (differentiableOn_ballMap_ball g.property) hg) (hmaps.comp hg))
      (((mapsTo_ballMap_ball hh').comp (hmaps.comp hg)).mono_right ball_subset_closedBall)
      (by simpa only [Function.comp_apply] using hfix)
      (mem_ball_zero_iff.mp hz)
  calc ballDist (f (ballMap g 0)) (f (ballMap g z))
      = ballDist (ballMap (h : GL (Fin 1 ⊕ q) ℂ)⁻¹ (f (ballMap g 0)))
          (ballMap (h : GL (Fin 1 ⊕ q) ℂ)⁻¹ (f (ballMap g z))) :=
        (ballDist_ballMap hh' (ballMapDenom_ne_zero hh' (mem_ball_zero_iff.mp (hmaps hx)).le)
          (ballMapDenom_ne_zero hh' (mem_ball_zero_iff.mp (hmaps (hg hz))).le)).symm
    _ = √2 * artanh ‖ballMap (h : GL (Fin 1 ⊕ q) ℂ)⁻¹ (f (ballMap g z))‖ := by
        rw [hfix, ballDist_zero_left]
    _ ≤ √2 * artanh ‖z‖ :=
        mul_le_mul_of_nonneg_left (artanh_le_artanh (neg_one_lt_zero.trans_le (norm_nonneg _))
          (mem_ball_zero_iff.mp hz) hschwarz) (sqrt_nonneg 2)
    _ = ballDist (ballMap g 0) (ballMap g z) := by
        rw [ballDist_ballMap g.property (ballMapDenom_ne_zero g.property h0)
          (ballMapDenom_ne_zero g.property (mem_ball_zero_iff.mp hz).le), ballDist_zero_left]

end TauCeti
