/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# Logarithms on closed vertical strips

A function holomorphic on the open vertical strip `verticalStrip a b`, continuous and nowhere zero
on the closed strip `verticalClosedStrip a b`, has a logarithm with the same regularity: holomorphic
in the open strip and continuous up to its boundary lines. This is the strip case of
`Convex.exists_continuousOn_differentiableOn_eqOn_exp_comp`, stated in the `DiffContOnCl` interface
used by Mathlib's Phragmén–Lindelöf and three-lines theorems. It is how products of real powers
`∏ ‖G i‖ ^ α i` of nonvanishing holomorphic factors are written as moduli of holomorphic functions
when normalizing boundary bounds.

## Main statements

* `DiffContOnCl.exists_eqOn_exp_comp_verticalClosedStrip` — the logarithm on the closed strip.
-/

public section

open Complex Complex.HadamardThreeLines Set TauCeti.Complex.HadamardThreeLines

/-- **A logarithm on a closed vertical strip.** If `g` is holomorphic on the open strip
`verticalStrip a b`, continuous on its closure and nowhere zero on the closed strip
`verticalClosedStrip a b`, then there is `L` satisfying `DiffContOnCl` on the open strip with
`exp ∘ L = g` on the closed strip. For `a < b`, `L` is thus holomorphic inside and continuous up
to the boundary lines. For `b ≤ a` the open strip is empty, so the regularity condition is vacuous
and only the identity `exp (L z) = g z` on the line or empty set `verticalClosedStrip a b` has
content; a pointwise logarithm provides it. -/
theorem DiffContOnCl.exists_eqOn_exp_comp_verticalClosedStrip {a b : ℝ} {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (verticalStrip a b)) (hg₀ : ∀ z ∈ verticalClosedStrip a b, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DiffContOnCl ℂ L (verticalStrip a b) ∧
      EqOn (exp ∘ L) g (verticalClosedStrip a b) := by
  rcases le_or_gt b a with hba | hab
  · -- The open strip is empty, so a pointwise logarithm will do.
    refine ⟨fun z ↦ log (g z), ?_, fun z hz ↦ exp_log (hg₀ z hz)⟩
    rw [verticalStrip, Ioo_eq_empty hba.not_gt, preimage_empty]
    exact ⟨differentiableOn_empty, by rw [closure_empty]; exact continuousOn_empty _⟩
  have hint : interior (verticalClosedStrip a b) = verticalStrip a b := by
    rw [verticalClosedStrip, verticalStrip, interior_preimage_re, interior_Icc]
  obtain ⟨L, hLc, hLd, hL⟩ :=
    (convex_verticalClosedStrip a b).exists_continuousOn_differentiableOn_eqOn_exp_comp
      (hg.continuousOn_verticalClosedStrip hab) (hint ▸ hg.differentiableOn)
      (by rintro ⟨z, hz, hz₀⟩; exact hg₀ z hz hz₀)
  exact ⟨L, ⟨hint ▸ hLd, (closure_verticalStrip hab).symm ▸ hLc⟩, hL⟩
