/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Smooth functions on the upper half-plane

Using Mathlib’s `UpperHalfPlane.ofComplex`, we express smoothness on `ℍ` in complex coordinates.
`TauCeti.UpperHalfPlane.IsSmoothOnUpperHalfPlane` is real smoothness on the open half-plane;
constant functions and functions with pointwise smooth coordinate expressions satisfy it.
-/

public section

open UpperHalfPlane
open scoped ContDiff

namespace TauCeti.UpperHalfPlane

/-- A function on `ℍ` is smooth if its composition with `UpperHalfPlane.ofComplex` is
`C^∞` over `ℝ` on `UpperHalfPlane.upperHalfPlaneSet`. No smoothness at the boundary or
outside the half-plane is required. -/
def IsSmoothOnUpperHalfPlane (f : ℍ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (f ∘ ofComplex) upperHalfPlaneSet

/-- The smoothness predicate is exactly real smoothness of the coordinate function on the
open upper half-plane. Use this equivalence explicitly: `simp` leaves the predicate folded
so that rules such as smoothness of constants can match it. -/
theorem isSmoothOnUpperHalfPlane_iff (f : ℍ → ℂ) :
    IsSmoothOnUpperHalfPlane f ↔ ContDiffOn ℝ ∞ (f ∘ ofComplex) upperHalfPlaneSet :=
  Iff.rfl

/-- Every constant complex-valued function on `ℍ` is smooth. -/
@[simp]
theorem isSmoothOnUpperHalfPlane_const (c : ℂ) : IsSmoothOnUpperHalfPlane (fun _ ↦ c) := by
  rw [isSmoothOnUpperHalfPlane_iff]
  exact contDiffOn_const

/-- To prove smoothness on `ℍ`, it suffices to prove real smoothness of the coordinate
function `f ∘ ofComplex` at each point of `ℍ`. -/
theorem isSmoothOnUpperHalfPlane_of_contDiffAt {f : ℍ → ℂ}
    (hf : ∀ z : ℍ, ContDiffAt ℝ ∞ (f ∘ ofComplex) (z : ℂ)) :
    IsSmoothOnUpperHalfPlane f := by
  rw [isSmoothOnUpperHalfPlane_iff]
  intro z hz
  have h : ContDiffAt ℝ ∞ (f ∘ ofComplex) z := hf ⟨z, hz⟩
  exact h.contDiffWithinAt

end TauCeti.UpperHalfPlane
