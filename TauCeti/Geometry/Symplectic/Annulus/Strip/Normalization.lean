/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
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
* `TauCeti.stageTime m i`: the change of time running the `i`-th of `m` successive stages of a
  deformation, so that the whole deformation is smooth jointly in the time and the point.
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

/-! ### Changes of time -/

/-- The change of time of the `i`-th of `m` successive stages of a deformation, a smooth
function running from `0` to `1` while `t` runs from `i / m` to `(i + 1) / m`. -/
def stageTime (m i : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (m * t - i)

theorem stageTime_mem_Icc (m i : ℕ) (t : ℝ) : stageTime m i t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_stageTime {n : ℕ∞} (m i : ℕ) : ContDiff ℝ n (stageTime m i) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

@[simp]
theorem stageTime_zero (m i : ℕ) : stageTime m i 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by simp)

theorem stageTime_one {m i : ℕ} (hi : i < m) : stageTime m i 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
    linarith)

/-- A stage has finished once the next one has started. -/
theorem stageTime_eq_one_of_ne_zero {m i : ℕ} {t : ℝ} (h : stageTime m (i + 1) t ≠ 0) :
    stageTime m i t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  by_contra hlt
  exact h (Real.smoothTransition.zero_of_nonpos (by push_cast; linarith))

end TauCeti
