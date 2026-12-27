/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Uniform
public import TauCeti.Analysis.Normed.Group.Ultra

/-!
# Isometry from preservation of leading terms

For an additive endomorphism of an ultrametric normed division ring,
`AddMonoidHom.isometry_of_norm_div_sub_one_lt` gives an isometry when the ratio of
the image of each nonzero element to that element differs from one by norm less than one.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Lemma 21.17, p. 127.
-/

public section

/-- An additive endomorphism of an ultrametric normed division ring is an isometry if
`‖f x / x - 1‖ < 1` for every nonzero `x`. -/
theorem AddMonoidHom.isometry_of_norm_div_sub_one_lt {K : Type*} [NormedDivisionRing K]
    [IsUltrametricDist K] (f : K →+ K) (h : ∀ x, x ≠ 0 → ‖f x / x - 1‖ < 1) :
    Isometry f := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have hlt : ‖f x - x‖ < ‖x‖ := by
    have hr := h x hx
    rw [div_sub_one hx, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hx), one_mul] at hr
    exact hr
  rw [norm_sub_rev] at hlt
  exact (IsUltrametricDist.norm_eq_of_norm_sub_lt_left hlt).symm
