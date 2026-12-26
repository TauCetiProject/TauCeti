/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Distances in the `L²` product

The `L²` product `WithLp 2 (X × Y)` carries the distance with `d² = d_X² + d_Y²`. In a product of
two pseudometric spaces, every midpoint of the product is a midpoint in each coordinate.

## Main results

* `WithLp.prod_dist_sq_eq_of_L2`: `dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2`.
* `WithLp.prod_dist_eq_half_of_dist_eq_half`: a midpoint of the `L²` product is a
  midpoint in each coordinate.
-/

public section

/-- In the `L²` product, `dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2`. -/
theorem WithLp.prod_dist_sq_eq_of_L2 {X Y : Type*} [Dist X] [Dist Y] (x y : WithLp 2 (X × Y)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [prod_dist_eq_add (by norm_num), ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A midpoint `m` of `x` and `y` in the `L²` product is a midpoint of the coordinates of `x` and
`y` in each factor. -/
theorem WithLp.prod_dist_eq_half_of_dist_eq_half {x y m : WithLp 2 (X × Y)}
    (hx : dist x m = dist x y / 2) (hy : dist m y = dist x y / 2) :
    (dist x.fst m.fst = dist x.fst y.fst / 2 ∧ dist m.fst y.fst = dist x.fst y.fst / 2) ∧
      (dist x.snd m.snd = dist x.snd y.snd / 2 ∧ dist m.snd y.snd = dist x.snd y.snd / 2) := by
  have ha := WithLp.prod_dist_sq_eq_of_L2 x m
  have hb := WithLp.prod_dist_sq_eq_of_L2 m y
  have hd := WithLp.prod_dist_sq_eq_of_L2 x y
  rw [hx] at ha
  rw [hy] at hb
  have t₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle x.fst m.fst y.fst) 2
  have t₂ := pow_le_pow_left₀ dist_nonneg (dist_triangle x.snd m.snd y.snd) 2
  have s₁ := sq_nonneg (dist x.fst m.fst - dist m.fst y.fst)
  have s₂ := sq_nonneg (dist x.snd m.snd - dist m.snd y.snd)
  -- The four nonnegative defects add up to zero, so each one is zero.
  have : (dist x.fst m.fst - dist m.fst y.fst) ^ 2 +
      ((dist x.fst m.fst + dist m.fst y.fst) ^ 2 - dist x.fst y.fst ^ 2) +
      ((dist x.snd m.snd - dist m.snd y.snd) ^ 2 +
      ((dist x.snd m.snd + dist m.snd y.snd) ^ 2 - dist x.snd y.snd ^ 2)) = 0 := by
    linear_combination -2 * ha - 2 * hb + hd
  have e₁ : dist x.fst m.fst + dist m.fst y.fst = dist x.fst y.fst :=
    (sq_eq_sq₀ (by positivity) dist_nonneg).1 (by linarith)
  have e₂ : dist x.snd m.snd + dist m.snd y.snd = dist x.snd y.snd :=
    (sq_eq_sq₀ (by positivity) dist_nonneg).1 (by linarith)
  have f₁ : dist x.fst m.fst = dist m.fst y.fst :=
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have f₂ : dist x.snd m.snd = dist m.snd y.snd :=
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
