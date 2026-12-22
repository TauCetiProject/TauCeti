/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.StableVectors

/-!
# The depth of a frame vector

In the setting of `TauCeti.stableProducts` (a matrix `J` with form `⟨v, w⟩ = star v ⬝ᵥ J *ᵥ w`,
a family of vectors `e₀, e₁, …` and a set `C` of close pairs), the *depth* of `e_a` at the points
`x` and `x y` is the inverse volume `1 / μ 𝔡_a(x, y)` of the set of stable products. This is the
depth used to compare two frames of a hermitian form at one place, with the Haar measure at
the place replaced by an arbitrary measure `μ`. The short and stable vectors and the stable
products are defined in `TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.StableVectors`.

## Main definitions

* `TauCeti.stableDepth J e C μ a x y`: the depth `(μ 𝔡_a(x, y))⁻¹` of `e_a` at `x` and `x y`.

## Main results

* `TauCeti.le_stableDepth_iff`: `D ≤ depth ↔ μ 𝔡_a(x, y) ≤ D⁻¹`.
* `TauCeti.stableDepth_anti`: the depth is antitone in the set of close pairs.
* `TauCeti.stableDepth_mul_left`: an isometry `h` of the form with `h e_b - e_b ∈ ⟨e_c : c < b⟩`
  for `b ≤ a` does not change the depth.
* `TauCeti.stableDepth_le_of_isShortFrom`: if the vectors `P w`, `w ∈ W`, are short from `g` and
  `g x` and orthogonal to the `e_b`, `b < a`, then the depth of `e_a` at `g` and `g x` is at most
  the inverse volume of `{star u ⬝ᵥ w | w ∈ W}` for `u = (J P)ᴴ e_a`.
* `TauCeti.stableDepth_mul_le_of_isShortFrom`: the same at the points `σ g`, `σ g x` for any
  `σ`, with `u = (J σ P)ᴴ e_a`.

## Provenance

The depth and its bound by common vectors follow the Lean project grh-lean
(Apache 2.0, Copyright 2026 Anthropic, PBC):
* https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/Levels.lean
  (`New.Floors.PlaceData.depth`, `New.Floors.PlaceData.commonVectors`,
  `New.Floors.PlaceData.IsCommonBound`);
* https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/Depth.lean
  (`New.Floors.PlaceData.le_depth_iff`, `New.Floors.PlaceData.depth_mul_left`,
  `New.Floors.PlaceData.IsCommonBound.depth_le`).

There the measure is the Haar measure at a place and `W` is the set of common vectors; here the
measure, the matrix `P` and the set `W` are arbitrary.
-/

public section

open Matrix MeasureTheory ENNReal

namespace TauCeti

variable {ι κ A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A]
  [MeasurableSpace A] (J : Matrix ι ι A) (e : ℕ → ι → A) (C : Set ((ι → A) × (ι → A)))
  (μ : Measure A)

/-- The **depth** of the frame vector `e_a` at the points `x` and `x y`: the inverse volume
`(μ 𝔡_a(x, y))⁻¹` of the set of stable products. -/
noncomputable def stableDepth (a : ℕ) (x y : GL ι A) : ℝ≥0∞ :=
  (μ (stableProducts J e C a x y))⁻¹

variable {J e C μ}

/-- The depth of `e_a` at `x` and `x y` is the inverse volume of the stable products. -/
theorem stableDepth_def {a : ℕ} {x y : GL ι A} :
    stableDepth J e C μ a x y = (μ (stableProducts J e C a x y))⁻¹ := (rfl)

/-- A lower bound for the depth is an upper bound for the volume of the stable products. -/
theorem le_stableDepth_iff {a : ℕ} {x y : GL ι A} {D : ℝ≥0∞} :
    D ≤ stableDepth J e C μ a x y ↔ μ (stableProducts J e C a x y) ≤ D⁻¹ :=
  ENNReal.le_inv_iff_le_inv

/-- The depth is antitone in the set of close pairs. -/
theorem stableDepth_anti {C' : Set ((ι → A) × (ι → A))} (hC : C ⊆ C') (a : ℕ) (x y : GL ι A) :
    stableDepth J e C' μ a x y ≤ stableDepth J e C μ a x y :=
  ENNReal.inv_le_inv.2 (measure_mono (stableProducts_mono hC a x y))

/-- An isometry `h` of the form that is unitriangular on `e₀, …, e_a`, that is
`h e_b - e_b ∈ ⟨e_c : c < b⟩` for `b ≤ a`, does not change the depth of `e_a`. -/
theorem stableDepth_mul_left {a : ℕ} {h : GL ι A} (hh : h ∈ unitaryGroupOf J)
    (htri : ∀ b ≤ a, (h : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b))
    (x y : GL ι A) : stableDepth J e C μ a (h * x) y = stableDepth J e C μ a x y := by
  rw [stableDepth_def, stableDepth_def, stableProducts_mul_left hh htri]

/-- If the vectors `P w`, `w ∈ W`, are short from `g` and `g x` and orthogonal to the `e_b`,
`b < a`, then the depth of `e_a` at `g` and `g x` is at most the inverse volume of the set
`{star u ⬝ᵥ w | w ∈ W}` for `u = (J P)ᴴ e_a`. -/
theorem stableDepth_le_of_isShortFrom [Fintype κ] {a : ℕ} {g x : GL ι A} {P : Matrix ι κ A}
    {W : Set (κ → A)} (hshort : ∀ w ∈ W, IsShortFrom C g (g * x) (P *ᵥ w))
    (horth : ∀ w ∈ W, ∀ b < a, star (e b) ⬝ᵥ J *ᵥ (P *ᵥ w) = 0) :
    stableDepth J e C μ a g x ≤
      (μ ((fun w ↦ star ((J * P)ᴴ *ᵥ e a) ⬝ᵥ w) '' W))⁻¹ := by
  refine ENNReal.inv_le_inv.2 (measure_mono ?_)
  rintro _ ⟨w, hw, rfl⟩
  refine mem_stableProducts_iff.2 ⟨P *ᵥ w, (hshort w hw).isStableBelow (horth w hw), by
    simp only [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec, vecMul_vecMul]⟩

/-- If the vectors `P w`, `w ∈ W`, are short from `g` and `g x`, with `σ P w` orthogonal to the
`e_b`, `b < a`, then the depth of `e_a` at `σ g` and `σ g x` is at most the inverse volume of the
set `{star u ⬝ᵥ w | w ∈ W}` for `u = (J σ P)ᴴ e_a`. -/
theorem stableDepth_mul_le_of_isShortFrom [Fintype κ] {a : ℕ} {σ g x : GL ι A}
    {P : Matrix ι κ A} {W : Set (κ → A)} (hshort : ∀ w ∈ W, IsShortFrom C g (g * x) (P *ᵥ w))
    (horth : ∀ w ∈ W, ∀ b < a, star (e b) ⬝ᵥ J *ᵥ ((σ : Matrix ι ι A) *ᵥ P *ᵥ w) = 0) :
    stableDepth J e C μ a (σ * g) x ≤
      (μ ((fun w ↦ star ((J * ((σ : Matrix ι ι A) * P))ᴴ *ᵥ e a) ⬝ᵥ w) '' W))⁻¹ :=
  stableDepth_le_of_isShortFrom
    (fun w hw ↦ by rw [mul_assoc σ g x, ← mulVec_mulVec]; exact (hshort w hw).mul_left σ)
    (fun w hw b hb ↦ by rw [← mulVec_mulVec]; exact horth w hw b hb)

end TauCeti
