/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.LineMap

/-!
# Splicing two functions along a cutoff

The splice `TauCeti.cutoffSplice β g₀ g₁` of two real functions along a cutoff `β` is the
interpolation `(1 - β) g₀ + β g₁`. It agrees with `g₀` where `β = 0` and with `g₁` where `β = 1`,
including at the level of germs. On a manifold, the splice of three `C^n` functions is again `C^n`
(`ContMDiff.cutoffSplice`). This light API is independent of the critical-point and birth–death
constructions which use it.

## Main declarations

* `TauCeti.cutoffSplice`: interpolation of two functions along a cutoff.
* `TauCeti.cutoffSplice_apply`, `TauCeti.cutoffSplice_apply_eq`: evaluation of a splice.
* `TauCeti.cutoffSplice_of_eq_zero`, `TauCeti.cutoffSplice_of_eq_one`: values at cutoff endpoints.
* `TauCeti.cutoffSplice_eventuallyEq_left`, `TauCeti.cutoffSplice_eventuallyEq_right`: germ rules.
* `ContMDiff.cutoffSplice`: preservation of `C^n` regularity.
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### Splicing two functions along a cutoff -/

section Splice

variable {X : Type*} {β g₀ g₁ : X → ℝ} {y : X}

/-- The **splice** of `g₀` and `g₁` along `β`: the function `(1 - β) g₀ + β g₁`, which is `g₁` where
`β = 1` and `g₀` where `β = 0`. -/
def cutoffSplice (β g₀ g₁ : X → ℝ) (y : X) : ℝ :=
  AffineMap.lineMap (g₀ y) (g₁ y) (β y)

theorem cutoffSplice_apply (β g₀ g₁ : X → ℝ) (y : X) :
    cutoffSplice β g₀ g₁ y = AffineMap.lineMap (g₀ y) (g₁ y) (β y) := (rfl)

/-- The splice in terms of the ring operations of `ℝ`. -/
theorem cutoffSplice_apply_eq (β g₀ g₁ : X → ℝ) (y : X) :
    cutoffSplice β g₀ g₁ y = (1 - β y) * g₀ y + β y * g₁ y :=
  AffineMap.lineMap_apply_ring _ _ _

/-- Splicing a function with itself does not change it. -/
@[simp]
theorem cutoffSplice_self (β g : X → ℝ) : cutoffSplice β g g = g :=
  funext fun y ↦ by simp [cutoffSplice_apply]

/-- The splice is the second function where the cutoff is `1`. -/
@[simp]
theorem cutoffSplice_of_eq_one (h : β y = 1) : cutoffSplice β g₀ g₁ y = g₁ y := by
  simp [cutoffSplice_apply, h]

/-- The splice is the first function where the cutoff is `0`. -/
@[simp]
theorem cutoffSplice_of_eq_zero (h : β y = 0) : cutoffSplice β g₀ g₁ y = g₀ y := by
  simp [cutoffSplice_apply, h]

variable [TopologicalSpace X]

/-- The splice has the germ of the second function where the cutoff is locally `1`. -/
theorem cutoffSplice_eventuallyEq_right (h : ∀ᶠ z in 𝓝 y, β z = 1) :
    cutoffSplice β g₀ g₁ =ᶠ[𝓝 y] g₁ :=
  h.mono fun _ ↦ cutoffSplice_of_eq_one

/-- The splice has the germ of the first function off the support of the cutoff. -/
theorem cutoffSplice_eventuallyEq_left (h : y ∉ tsupport β) : cutoffSplice β g₀ g₁ =ᶠ[𝓝 y] g₀ :=
  (notMem_tsupport_iff_eventuallyEq.1 h).mono fun _ ↦ cutoffSplice_of_eq_zero

end Splice

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {β g₀ g₁ : M → ℝ} {n : ℕ∞ω}

/-- The splice of two `C^n` functions along a `C^n` function is `C^n`. -/
theorem _root_.ContMDiff.cutoffSplice (hβ : ContMDiff I 𝓘(ℝ) n β) (h₀ : ContMDiff I 𝓘(ℝ) n g₀)
    (h₁ : ContMDiff I 𝓘(ℝ) n g₁) : ContMDiff I 𝓘(ℝ) n (TauCeti.cutoffSplice β g₀ g₁) :=
  h₀.lineMap h₁ hβ

end TauCeti
