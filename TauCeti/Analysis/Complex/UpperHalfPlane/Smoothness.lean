/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Smooth functions on the upper half-plane

Using Mathlib’s `UpperHalfPlane.ofComplex`, we express smoothness on `ℍ` in complex coordinates.
`TauCeti.UpperHalfPlane.IsSmoothOnUpperHalfPlane` is real smoothness on the open half-plane;
constant functions and functions with pointwise smooth coordinate expressions satisfy it, and it
is closed under addition and complex scalars. A smooth function is continuous and, read through
`ofComplex`, `Cⁿ` at every point of `ℍ` for every finite `n`, which is the regularity the
Laplacian needs.

A function on `ℂ` that is `Cⁿ` on the open half-plane is `Cⁿ` at every point of `ℍ`
(`ContDiffOn.contDiffAt_coe_upperHalfPlane`), and a function on `ℍ` whose coordinate expression
is `Cⁿ` there is continuous (`TauCeti.UpperHalfPlane.continuous_of_contDiffOn_comp_ofComplex`).
Functions on `ℍ` that agree near a point agree near it when read through `ofComplex`
(`Filter.EventuallyEq.comp_ofComplex`).
-/

public section

open UpperHalfPlane
open scoped ContDiff Topology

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

/-- Smooth functions on `ℍ` are closed under addition. -/
theorem IsSmoothOnUpperHalfPlane.add {f g : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    (hg : IsSmoothOnUpperHalfPlane g) : IsSmoothOnUpperHalfPlane (f + g) := by
  rw [isSmoothOnUpperHalfPlane_iff, Pi.add_comp]
  exact ContDiffOn.add hf hg

/-- Smooth functions on `ℍ` are closed under complex scalars. -/
theorem IsSmoothOnUpperHalfPlane.const_smul {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    (c : ℂ) : IsSmoothOnUpperHalfPlane (c • f) := by
  rw [isSmoothOnUpperHalfPlane_iff, Pi.smul_comp]
  exact ContDiffOn.const_smul c hf

/-- A function on `ℍ` that is `Cⁿ` on `ℍ`, read through `ofComplex`, is continuous. -/
theorem continuous_of_contDiffOn_comp_ofComplex {f : ℍ → ℂ} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n (f ∘ ofComplex) upperHalfPlaneSet) : Continuous f := by
  have h := hf.continuousOn.comp_continuous continuous_coe fun z ↦ z.im_pos
  simpa [Function.comp_def, ofComplex_apply] using h

end TauCeti.UpperHalfPlane

/-- A function on `ℂ` that is `Cⁿ` on the open upper half-plane is `Cⁿ` at every point of `ℍ`. -/
theorem ContDiffOn.contDiffAt_coe_upperHalfPlane {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} {g : ℂ → E} (hg : ContDiffOn ℝ n g upperHalfPlaneSet)
    (w : ℍ) :
    ContDiffAt ℝ n g w :=
  hg.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds w.im_pos)

namespace TauCeti.UpperHalfPlane

/-- A smooth function on `ℍ` is, read through `ofComplex`, `Cⁿ` at every point of `ℍ`, for every
finite order `n`. -/
theorem IsSmoothOnUpperHalfPlane.contDiffAt {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    (n : ℕ) (z : ℍ) : ContDiffAt ℝ n (f ∘ ofComplex) z :=
  (ContDiffOn.contDiffAt_coe_upperHalfPlane hf z).of_le (mod_cast le_top)

/-- A smooth function on `ℍ` is continuous. -/
theorem IsSmoothOnUpperHalfPlane.continuous {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) :
    Continuous f :=
  continuous_of_contDiffOn_comp_ofComplex hf

end TauCeti.UpperHalfPlane

/-- Functions on `ℍ` that agree near `z` agree near `z` when read through `ofComplex`. -/
theorem Filter.EventuallyEq.comp_ofComplex {α : Type*} {f g : ℍ → α} {z : ℍ}
    (h : f =ᶠ[𝓝 z] g) : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ ofComplex := by
  rw [← isOpenEmbedding_coe.map_nhds_eq, Filter.eventuallyEq_map]
  filter_upwards [h] with w hw
  simp [ofComplex_apply, hw]
