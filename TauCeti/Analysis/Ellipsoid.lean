/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Weighted ellipsoids

`TauCeti.ellipsoid a C` constrains the weighted sum of squares of a real family.
The weights may vanish, leaving the corresponding coordinates free.
`TauCeti.ellipsoid_mono` compares ellipsoids by their squared weights and radii.

The definition follows `CKSD.sequenceEllipsoid` in lean-CKSD (`CKSD/Nonparametric/Models.lean`).
Here the index type is arbitrary and the bound is `C²`. The Gaussian sequence model uses these
ellipsoids as parameter sets, and Hilbert basis ellipsoids use inverse semi-axes as weights.
-/

public section

open Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*}

/-- The ellipsoid `∑' j, a j² θ j² ≤ C²` in `ι → ℝ`, the sum taken in `ℝ≥0∞`, so that a
parameter with a nonsummable weighted square is outside every ellipsoid. -/
def ellipsoid (a : ι → ℝ) (C : ℝ) : Set (ι → ℝ) :=
  {θ | ∑' j, ENNReal.ofReal (a j ^ 2 * θ j ^ 2) ≤ ENNReal.ofReal (C ^ 2)}

/-- Membership in a weighted ellipsoid in terms of the extended sum. -/
@[simp]
theorem mem_ellipsoid {a θ : ι → ℝ} {C : ℝ} :
    θ ∈ ellipsoid a C ↔ ∑' j, ENNReal.ofReal (a j ^ 2 * θ j ^ 2) ≤ ENNReal.ofReal (C ^ 2) :=
  Iff.rfl

/-- A weighted ellipsoid is measurable when the index type is countable. -/
@[measurability]
theorem measurableSet_ellipsoid [Countable ι] (a : ι → ℝ) (C : ℝ) : MeasurableSet (ellipsoid a C) :=
  measurableSet_le (Measurable.tsum fun j ↦ by fun_prop) measurable_const

/-- Only `C²` enters an ellipsoid. -/
@[simp]
theorem ellipsoid_neg_right (a : ι → ℝ) (C : ℝ) : ellipsoid a (-C) = ellipsoid a C := by
  ext θ
  simp

/-- Only the squares `a j²` enter an ellipsoid. -/
@[simp]
theorem ellipsoid_neg_left (a : ι → ℝ) (C : ℝ) : ellipsoid (-a) C = ellipsoid a C := by
  ext θ
  simp

/-- With zero weights the ellipsoid is the whole space. -/
@[simp]
theorem ellipsoid_zero_left (C : ℝ) : ellipsoid (0 : ι → ℝ) C = univ := by
  ext θ
  simp

/-- **Inclusion of ellipsoids.** Lowering the squared weights and raising the squared radius
enlarges an ellipsoid. -/
theorem ellipsoid_mono {a a' : ι → ℝ} {C C' : ℝ} (ha : ∀ j, a' j ^ 2 ≤ a j ^ 2)
    (hC : C ^ 2 ≤ C' ^ 2) : ellipsoid a C ⊆ ellipsoid a' C' := fun θ hθ ↦
  calc ∑' j, ENNReal.ofReal (a' j ^ 2 * θ j ^ 2)
      ≤ ∑' j, ENNReal.ofReal (a j ^ 2 * θ j ^ 2) := tsum_le_tsum fun j ↦
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (ha j) (sq_nonneg _))
    _ ≤ ENNReal.ofReal (C ^ 2) := hθ
    _ ≤ ENNReal.ofReal (C' ^ 2) := ENNReal.ofReal_le_ofReal hC

/-- Lowering the squared weights enlarges an ellipsoid. -/
theorem ellipsoid_anti_left {a a' : ι → ℝ} (ha : ∀ j, a' j ^ 2 ≤ a j ^ 2) (C : ℝ) :
    ellipsoid a C ⊆ ellipsoid a' C :=
  ellipsoid_mono ha le_rfl

/-- Raising the squared radius enlarges an ellipsoid. -/
theorem ellipsoid_mono_right (a : ι → ℝ) {C C' : ℝ} (hC : C ^ 2 ≤ C' ^ 2) :
    ellipsoid a C ⊆ ellipsoid a C' :=
  ellipsoid_mono (fun _ ↦ le_rfl) hC

/-- The zero parameter lies in every ellipsoid. -/
theorem zero_mem_ellipsoid (a : ι → ℝ) (C : ℝ) : (0 : ι → ℝ) ∈ ellipsoid a C := by
  simp

end TauCeti
