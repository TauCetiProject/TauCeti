/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Topology.Instances.Real.Strip

/-!
# Common ingredients of the normalizations of a diffeomorphism of the strip

A diffeomorphism of the closed strip `ℝ × [0, 1]` commuting with the deck translation
`(x, y) ↦ (x + 1, y)` is deformed into one equal to the identity near both boundary lines
(`TauCeti.exists_isotopy_eq_self_on_strip_collars`), and then into one equal to the identity near
the segments `ℤ × [0, 1]` too
(`TauCeti.exists_isotopy_eq_self_near_strip_segments_of_eq_self_on_collars`). This file contains
what the two deformations share.

* `TauCeti.IsStripImmersion`: the maps through which both deformations run, maps of the plane
  commuting with the deck translations, mapping the strip injectively into itself, with invertible
  differential at every point of the strip. They are closed under composition
  (`TauCeti.IsStripImmersion.comp`), and a continuous one fixing both boundary lines maps the
  strip onto itself (`TauCeti.IsStripImmersion.bijOn`).
* `TauCeti.stripProfile`: the cut-off profile of the straightenings, a smooth bump on
  `ℝ` equal to `1` on `[-1, 1]` and to `0` outside `(-2, 2)`.
-/

public section

noncomputable section

open Set Function

namespace TauCeti

/-! ### Maps of the strip -/

/-- A map of the plane commuting with the deck translations `(x, y) ↦ (x + k, y)`, `k ∈ ℤ`,
mapping the strip `ℝ × [0, 1]` injectively into itself, with invertible differential at every
point of the strip. -/
structure IsStripImmersion (f : ℝ × ℝ → ℝ × ℝ) : Prop where
  add_int : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0)
  mapsTo : MapsTo f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)
  injOn : InjOn f (univ ×ˢ Icc 0 1)
  isInvertible : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ f p).IsInvertible

theorem IsStripImmersion.comp {f g : ℝ × ℝ → ℝ × ℝ} (hf : IsStripImmersion f)
    (hg : IsStripImmersion g) (hfd : Differentiable ℝ f) (hgd : Differentiable ℝ g) :
    IsStripImmersion (f ∘ g) where
  add_int p k := by simp only [comp_apply, hg.add_int, hf.add_int]
  mapsTo := hf.mapsTo.comp hg.mapsTo
  injOn := hf.injOn.comp hg.injOn hg.mapsTo
  isInvertible p hp := by
    rw [fderiv_comp p (hfd _) (hgd p)]
    exact (hf.isInvertible _ (hg.mapsTo hp)).comp (hg.isInvertible p hp)

/-- A continuous map of the kind `IsStripImmersion` fixing both boundary lines of the strip
pointwise maps the strip onto itself. -/
theorem IsStripImmersion.bijOn {f : ℝ × ℝ → ℝ × ℝ} (hf : IsStripImmersion f)
    (hfc : Continuous f) (h₀ : ∀ x : ℝ, f (x, 0) = (x, 0)) (h₁ : ∀ x : ℝ, f (x, 1) = (x, 1)) :
    BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) :=
  bijOn_univ_prod_Icc_of_add_int_of_injOn hfc hf.add_int h₀ h₁ hf.mapsTo hf.injOn

/-! ### The cut-off profile of the straightenings -/

/-- The cut-off profile of the collar and segment straightenings: a smooth bump on `ℝ`, equal to
`1` on `[-1, 1]` and to `0` outside `(-2, 2)`. -/
def stripProfile : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

theorem stripProfile_mem_Icc (u : ℝ) :
    stripProfile u ∈ Icc (0 : ℝ) 1 :=
  ⟨stripProfile.nonneg, stripProfile.le_one⟩

theorem stripProfile_eq_one {u : ℝ} (hu : |u| ≤ 1) :
    stripProfile u = 1 :=
  stripProfile.one_of_mem_closedBall (by
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])

theorem stripProfile_eq_zero {u : ℝ} (hu : 2 ≤ |u|) :
    stripProfile u = 0 :=
  stripProfile.zero_of_le_dist (by rwa [dist_zero_right, Real.norm_eq_abs])

theorem stripProfile_div_eq_one {ε y : ℝ} (hε : 0 < ε) (hy : |y| ≤ ε) :
    stripProfile (y / ε) = 1 :=
  stripProfile_eq_one (by rwa [abs_div, abs_of_pos hε, div_le_one hε])

theorem stripProfile_div_eq_zero {ε y : ℝ} (hε : 0 < ε) (hy : 2 * ε ≤ |y|) :
    stripProfile (y / ε) = 0 :=
  stripProfile_eq_zero (by rwa [abs_div, abs_of_pos hε, le_div_iff₀ hε])

end TauCeti
