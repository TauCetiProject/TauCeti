/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Iterated derivatives off a closed set

A function of one variable that vanishes off a closed set has all its derivatives equal to zero off
that set.

## Main results

* `TauCeti.iteratedDeriv_eq_zero_of_notMem`: if `f` vanishes off the closed set `s`, so does
  `iteratedDeriv m f`.
-/

public section

open Filter Topology

namespace TauCeti

/-- If `f` vanishes off a closed set `s`, then so does each of its iterated derivatives. -/
theorem iteratedDeriv_eq_zero_of_notMem {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {s : Set 𝕜} (hs : IsClosed s)
    (hf : ∀ x ∉ s, f x = 0) (m : ℕ) {x : 𝕜} (hx : x ∉ s) : iteratedDeriv m f x = 0 := by
  have h : f =ᶠ[𝓝 x] fun _ ↦ (0 : F) :=
    eventually_of_mem (hs.isOpen_compl.mem_nhds hx) fun y hy ↦ hf y hy
  rw [h.iteratedDeriv_eq m]
  simp

end TauCeti
