/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.OrbitWindow
import TauCeti.Dynamics.SymbolicDynamics.Shift

/-!
# Worked example: rectangular orbit labels of the `ℤ²` shift

The group `Multiplicative (ℤ × ℤ)` acts on configurations `x : ℤ × ℤ → A` by Mathlib's
`arrowAction`, `(g • x) v = x (g⁻¹ • v) = x (v - toAdd g)`. For the coordinate label
`x ↦ x 0`, the orbit label along the window `rectangleWindow m n` of the elements
`ofAdd (-i, -j)` with `i < m`, `j < n` reads `x (i, j)` at `ofAdd (-i, -j)`
(`orbitLabel_rectangleWindow_apply`): it is the rectangular pattern of `x` on
`[0, m) × [0, n)`, and two configurations have the same orbit label exactly when they agree on
that rectangle (`orbitLabel_rectangleWindow_eq_iff`). This is the `ℤ²` Check of
ClassicalErgodicTheory §0.5.
-/

public section

open Multiplicative

namespace TauCeti.OrbitWindowExamples

/-- The window of the elements `ofAdd (-i, -j)` of `Multiplicative (ℤ × ℤ)`, with `i < m` and
`j < n`. Under the shift action it observes the rectangle `[0, m) × [0, n)`. -/
def rectangleWindow (m n : ℕ) : Finset (Multiplicative (ℤ × ℤ)) :=
  (Finset.range m ×ˢ Finset.range n).image fun p ↦ ofAdd (-(p.1 : ℤ), -(p.2 : ℤ))

/-- The rectangle window consists of the elements `ofAdd (-i, -j)` with `i < m` and `j < n`. -/
theorem mem_rectangleWindow {m n : ℕ} {g : Multiplicative (ℤ × ℤ)} :
    g ∈ rectangleWindow m n ↔ ∃ i < m, ∃ j < n, g = ofAdd (-(i : ℤ), -(j : ℤ)) := by
  simp only [rectangleWindow, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

/-- `ofAdd (-i, -j)` lies in the rectangle window when `i < m` and `j < n`. -/
theorem ofAdd_mem_rectangleWindow {m n i j : ℕ} (hi : i < m) (hj : j < n) :
    ofAdd (-(i : ℤ), -(j : ℤ)) ∈ rectangleWindow m n :=
  mem_rectangleWindow.2 ⟨i, hi, j, hj, rfl⟩

variable {A : Type*} {m n : ℕ}

attribute [local instance] arrowAction

/-- **Check.** Along the rectangle window, the orbit label of the coordinate label `x ↦ x 0`
reads the configuration on the rectangle: at `ofAdd (-i, -j)` it is `x (i, j)`. -/
theorem orbitLabel_rectangleWindow_apply (x : ℤ × ℤ → A) {i j : ℕ} (hi : i < m) (hj : j < n) :
    orbitLabel (rectangleWindow m n) (fun y : ℤ × ℤ → A ↦ y 0) x
      ⟨ofAdd (-(i : ℤ), -(j : ℤ)), ofAdd_mem_rectangleWindow hi hj⟩ = x (i, j) := by
  rw [orbitLabel_apply, SymbolicDynamics.FullShift.arrowAction_multiplicative_smul_eq_shift]
  simp

/-- **Check.** Two configurations have the same orbit label along the rectangle window exactly
when they agree on the rectangle `[0, m) × [0, n)`. -/
theorem orbitLabel_rectangleWindow_eq_iff {x y : ℤ × ℤ → A} :
    orbitLabel (rectangleWindow m n) (fun z : ℤ × ℤ → A ↦ z 0) x =
        orbitLabel (rectangleWindow m n) (fun z : ℤ × ℤ → A ↦ z 0) y ↔
      ∀ i < m, ∀ j < n, x (i, j) = y (i, j) := by
  refine ⟨fun h i hi j hj ↦ ?_, fun h ↦ funext fun ⟨g, hg⟩ ↦ ?_⟩
  · have := congrFun h ⟨_, ofAdd_mem_rectangleWindow hi hj⟩
    rwa [orbitLabel_rectangleWindow_apply, orbitLabel_rectangleWindow_apply] at this
  · obtain ⟨i, hi, j, hj, rfl⟩ := mem_rectangleWindow.1 hg
    rw [orbitLabel_rectangleWindow_apply x hi hj, orbitLabel_rectangleWindow_apply y hi hj]
    exact h i hi j hj

end TauCeti.OrbitWindowExamples
