/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.Exactness
public import TauCeti.Examples.Dynamics.Billiard.ConvexTable.BilliardMap
public import TauCeti.Examples.Dynamics.Billiard.ConvexTable.ChordLength
public import TauCeti.Examples.Dynamics.Billiard.ConvexTable.Smooth

/-!
# Exactness of the billiard ball map on the circle: checks

Checks for `TauCeti.ConvexTable.hasDerivAt_chordLength_exitParam` and
`TauCeti.ConvexTable.hasDerivAt_chordLength_exitParam_left` on the circle of radius `R`, whose
billiard lift is `F(s, δ) = (s + 2Rδ, δ)`. Along the lift the generating function is
`S = −L(s, F₁) = −2R sin δ`, and

* `∂_δ S = −2R cos δ`, which is `g(F) ∂_δ F₁ = −cos δ · 2R` with `g = −cos δ`;
* `∂_s F₁ = 1`, so `∂_s (L(s, F₁)) = cos δ · 1 − cos δ = 0`: the chord length along the lift does
  not depend on `s`; the same value comes from the `C²` formula
  `TauCeti.ConvexTable.hasDerivAt_chordLength_exitParam_left_of_two_le`.
-/

public section

noncomputable section

open Set TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableExactness

open TauCeti.Examples.ConvexTableChordLength TauCeti.Examples.ConvexTableBilliardMap

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)]

/-- On the circle, `L(s, F₁(s, δ)) = 2R sin δ`, so `S = −2R sin δ`. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    -(circle R).chordLength s ((circle R).exitParam s δ) = -(2 * R * Real.sin δ) := by
  rw [← (circle R).billiardLift_fst hδ, chordLength_circle_billiardLift R s hδ]

/-- On the circle, `∂_δ (L(s, F₁)) = cos δ₁ ∂_δ F₁ = cos δ · 2R`, so `∂_δ S = −2R cos δ`. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun δ' => (circle R).chordLength s ((circle R).exitParam s δ'))
      (Real.cos δ * (2 * R)) δ := by
  have h := (circle R).hasDerivAt_chordLength_exitParam (s := s) hδ
  rwa [chord_div_sin_circle R s hδ, billiardLift_circle R s hδ] at h

/-- On the circle, `∂_s F₁ = 1`, so `∂_s (L(s, F₁)) = cos δ − cos δ = 0`. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun s' => (circle R).chordLength s' ((circle R).exitParam s' δ)) 0 s := by
  have hd : HasDerivAt (fun s' => (circle R).exitParam s' δ) 1 s := by
    have he : (fun s' => (circle R).exitParam s' δ) = fun s' => s' + 2 * R * δ :=
      funext fun s' => exitParam_circle R s' ⟨hδ.1.le, hδ.2.le⟩
    rw [he]
    exact (hasDerivAt_id s).add_const _
  have h := (circle R).hasDerivAt_chordLength_exitParam_left hδ hd
  rwa [billiardLift_circle R s hδ, mul_one, sub_self] at h

/-- The same derivative on the circle from the `C²` formula, without computing `∂_s F₁` by hand:
`(κL − sin δ) / sin δ₁ = 1` on the circle. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun s' => (circle R).chordLength s' ((circle R).exitParam s' δ)) 0 s := by
  have h := (circle R).hasDerivAt_chordLength_exitParam_left_of_two_le le_top (s := s) hδ
  rwa [ConvexTableSmooth.curvature_mul_norm_sub_sin_div_sin_circle R s hδ,
    billiardLift_circle R s hδ, mul_one, sub_self] at h

end TauCeti.Examples.ConvexTableExactness
