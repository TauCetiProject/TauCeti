/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Maps preserving distances or inner products

Mathlib knows that a *linear* isometry preserves the inner product
(`LinearIsometry.inner_map_map`), and, through the Mazur--Ulam theorem
(`IsometryEquiv.toRealLinearIsometryEquivOfMapZero`), that a *surjective* isometry of normed spaces
fixing the origin is linear. Between real inner product spaces neither hypothesis is needed, and
neither is a globally defined map: on any set `s` containing the origin, a map that fixes the
origin and preserves distances between points of `s` already preserves the inner product on `s`.

The reason is polarisation. The three quantities `‖x‖`, `‖y‖`, `‖x - y‖` determine `⟪x, y⟫_ℝ`
(`real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two`), and all three
are preserved: the two norms because `0 ∈ s` is a fixed point, so `‖g z‖ = ‖g z - g 0‖ = ‖z - 0‖`,
and the third by hypothesis. Nothing about linearity, surjectivity, or continuity enters, and the
conclusion is available point by point on `s` rather than only after an extension.

A map that preserves the real inner product of every pair of points, into a normed space, is
linear, again with no linearity, continuity or surjectivity assumed. The reason is that the
squared norm of the defect `g (a • z + b • w) - a • g z - b • g w` expands into inner products of
values of `g`, which equal the corresponding inner products in the source, where the defect is
`0`. This is what makes an isonormal process linear in `L²`
(`TauCeti.IsIsonormal.isLinearRandomField`).

## Main results

* `TauCeti.norm_map_of_dist_map_eq` — a map fixing the origin and preserving distances on `s`
  preserves norms on `s`.
* `TauCeti.real_inner_map_map_of_dist_map_eq` — such a map preserves the real inner product.
* `TauCeti.map_smul_add_smul_of_inner_map_map` — a map preserving the real inner product into a
  normed space is linear, again with no linearity or continuity assumed.

The first two feed the classification of the distance-preserving self-maps of a disc of `ℂ`
about the origin, and that of the isometries of the Poincaré disc. There the map is given only on
an open ball, and is assumed neither linear nor bijective; Mazur--Ulam asks for an isometric
equivalence of the whole space, so none of its hypotheses are on hand, and this polarisation is
what replaces it.

The argument is adapted from the original proofs of
`TauCeti.norm_map_of_pseudoHyperbolicExpr_map_eq` and
`TauCeti.real_inner_map_map_of_pseudoHyperbolicExpr_map_eq` in
`TauCeti/Analysis/Complex/Conformal/Poincare/Isometry/Classification.lean`, with the unit disc of
`ℂ` relaxed to an arbitrary set `s` containing the origin. The second of those lemmas now derives
from `TauCeti.real_inner_map_map_of_dist_map_eq`.
-/

public section

namespace TauCeti

open RealInnerProductSpace

section Seminormed

variable {E F : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F] {s : Set E} {g : E → F}

/-- **A distance-preserving map fixing the origin preserves norms.** If `0 ∈ s` is fixed by `g`
and `g` preserves distances between points of `s`, then `g` preserves the norm of every point of
`s`. -/
theorem norm_map_of_dist_map_eq (h0 : (0 : E) ∈ s) (hg0 : g 0 = 0)
    (hg : ∀ z ∈ s, ∀ w ∈ s, dist (g z) (g w) = dist z w) {z : E} (hz : z ∈ s) :
    ‖g z‖ = ‖z‖ := by
  simpa [hg0] using hg z hz 0 h0

end Seminormed

section InnerProduct

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] {s : Set E} {g : E → F}

/-- **A distance-preserving map fixing the origin preserves the real inner product.**

Neither linearity nor surjectivity of `g` is assumed, and `g` need only be distance-preserving
between points of `s`; the conclusion is correspondingly restricted to `s`. -/
theorem real_inner_map_map_of_dist_map_eq (h0 : (0 : E) ∈ s) (hg0 : g 0 = 0)
    (hg : ∀ z ∈ s, ∀ w ∈ s, dist (g z) (g w) = dist z w) {z w : E} (hz : z ∈ s) (hw : w ∈ s) :
    ⟪g z, g w⟫ = ⟪z, w⟫ := by
  simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    ← dist_eq_norm, hg z hz w hw, norm_map_of_dist_map_eq h0 hg0 hg hz,
    norm_map_of_dist_map_eq h0 hg0 hg hw]

end InnerProduct

section Linear

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : E → F}

/-- **A map preserving the real inner product is linear.** If `g` preserves the real inner product
of every pair of points and its target is a normed (Hausdorff) space, then
`g (a • z + b • w) = a • g z + b • g w`; no linearity, continuity or surjectivity is assumed. -/
theorem map_smul_add_smul_of_inner_map_map (hg : ∀ z w, ⟪g z, g w⟫ = ⟪z, w⟫) (a b : ℝ) (z w : E) :
    g (a • z + b • w) = a • g z + b • g w := by
  -- The squared norm of the defect expands into inner products of values of `g`, which are those
  -- of the defect `(a • z + b • w) - a • z - b • w = 0` in `E`.
  have h : ⟪g (a • z + b • w) - a • g z - b • g w, g (a • z + b • w) - a • g z - b • g w⟫ =
      ⟪(a • z + b • w) - a • z - b • w, (a • z + b • w) - a • z - b • w⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hg]
  simpa [sub_sub, sub_eq_zero] using h

end Linear

end TauCeti
