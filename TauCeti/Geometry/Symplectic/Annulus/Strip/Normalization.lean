/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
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
* `TauCeti.uniqueDiffOn_univ_prod_Icc_zero_one`: derivatives within the strip are unique.
-/

public section

noncomputable section

open Set Function

namespace TauCeti

/-! ### Maps of the strip -/

/-- The strip `ℝ × [0, 1]` is a set of unique differentiability. -/
theorem uniqueDiffOn_univ_prod_Icc_zero_one :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
  uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

/-- A map of the plane commuting with the deck translations `(x, y) ↦ (x + k, y)`, `k ∈ ℤ`,
mapping the strip `ℝ × [0, 1]` injectively into itself, with invertible differential at every
point of the strip. -/
structure IsStripImmersion (f : ℝ × ℝ → ℝ × ℝ) : Prop where
  add_int : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0)
  mapsTo : MapsTo f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)
  injOn : InjOn f (univ ×ˢ Icc 0 1)
  isInvertible : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ f p).IsInvertible

/-- Maps of the kind `IsStripImmersion` are closed under composition. -/
theorem IsStripImmersion.comp {f g : ℝ × ℝ → ℝ × ℝ} (hf : IsStripImmersion f)
    (hg : IsStripImmersion g) : IsStripImmersion (f ∘ g) where
  add_int p k := by simp only [comp_apply, hg.add_int, hf.add_int]
  mapsTo := hf.mapsTo.comp hg.mapsTo
  injOn := hf.injOn.comp hg.injOn hg.mapsTo
  isInvertible p hp := by
    have hfp := hf.isInvertible _ (hg.mapsTo hp)
    have hgp := hg.isInvertible p hp
    rw [fderiv_comp p (differentiableAt_of_isInvertible_fderiv hfp)
      (differentiableAt_of_isInvertible_fderiv hgp)]
    exact hfp.comp hgp

/-- A continuous map of the kind `IsStripImmersion` fixing both boundary lines of the strip
pointwise maps the strip onto itself. -/
theorem IsStripImmersion.bijOn {f : ℝ × ℝ → ℝ × ℝ} (hf : IsStripImmersion f)
    (hfc : Continuous f) (h₀ : ∀ x : ℝ, f (x, 0) = (x, 0)) (h₁ : ∀ x : ℝ, f (x, 1) = (x, 1)) :
    BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) :=
  bijOn_univ_prod_Icc_of_add_int_of_injOn hfc hf.add_int h₀ h₁ hf.mapsTo hf.injOn

end TauCeti
