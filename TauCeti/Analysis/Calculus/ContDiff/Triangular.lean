/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Pi.Triangular
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth dependence of forward substitution

The row updates in `TauCeti.forwardSubstitute` preserve smooth dependence on
parameters for every fixed list of rows. No ordering hypothesis is needed.
-/

public section

namespace TauCeti

open Function
open scoped ContDiff

variable {ι : Type*} {E : ι → Type*}

/-- Forward substitution preserves smooth dependence on a parameter. The correction
may depend on that parameter and the intermediate vector of coordinates. -/
theorem contDiffOn_forwardSubstitute {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {s : Set X} {n : WithTop ℕ∞} {f : X → (∀ i, E i) → (∀ i, E i)}
    (hf : ∀ y : X → (∀ i, E i), ContDiffOn 𝕜 n y s →
      ContDiffOn 𝕜 n (fun x ↦ f x (y x)) s)
    (l : List ι) {y : X → (∀ i, E i)} (hy : ContDiffOn 𝕜 n y s) :
    ContDiffOn 𝕜 n (fun x ↦ forwardSubstitute (f x) l (y x)) s := by
  induction l generalizing y with
  | nil => exact hy
  | cons i l ih =>
    simp only [forwardSubstitute]
    apply ih
    rw [contDiffOn_pi]
    intro j
    by_cases h : j = i
    · subst j
      simp only [update_self]
      exact (contDiffOn_pi.mp hy i).sub (contDiffOn_pi.mp (hf y hy) i)
    simp only [update_of_ne h]
    exact contDiffOn_pi.mp hy j

end TauCeti
