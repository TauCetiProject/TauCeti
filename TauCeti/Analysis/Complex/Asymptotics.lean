/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Asymptotics

/-!
# Asymptotic equivalence and the embedding `ℝ → ℂ`

Two real functions are asymptotically equivalent if and only if they are so as complex functions.
Contour integrals give asymptotic formulas over `ℂ` also for real quantities; this turns them into
formulas over `ℝ`. It supplements the corresponding statements for `=o`, `=O` and `=Θ` in Mathlib.
-/

public section

open Asymptotics Filter

namespace Complex

/-- Real functions are asymptotically equivalent over `ℂ` if and only if they are over `ℝ`. -/
@[simp, norm_cast]
theorem isEquivalent_ofReal {α : Type*} {l : Filter α} {f g : α → ℝ} :
    (f · : α → ℂ) ~[l] (g · : α → ℂ) ↔ f ~[l] g := by
  have h : ((f · : α → ℂ) - (g · : α → ℂ)) = fun x ↦ (((f - g) x : ℝ) : ℂ) := by
    funext x
    simp
  rw [IsEquivalent, IsEquivalent, h, isLittleO_ofReal_left, isLittleO_ofReal_right]

end Complex
