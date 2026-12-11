/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import TauCeti.Geometry.Diffeomorphism.Group

/-!
# Diffeomorphisms of a product preserving the second coordinate

The self-diffeomorphisms `f` of a product manifold `M × N` with `(f p).2 = p.2` for every `p`,
those mapping every slice `M × {y}` to itself, form a subgroup of the self-diffeomorphism group
(`Diffeomorph.sndPreservingSubgroup`).

## Main definitions

* `Diffeomorph.sndPreservingSubgroup`: the diffeomorphisms of a product `M × N` preserving the
  second coordinate.
-/

@[expose] public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}

/-- The subgroup of self-diffeomorphisms of a product `M × N` preserving the second coordinate,
`(f p).2 = p.2`: those mapping every slice `M × {y}` to itself. -/
def sndPreservingSubgroup : Subgroup ((M × N) ≃ₘ^n⟮I.prod J, I.prod J⟯ (M × N)) where
  carrier := {f | ∀ p, (f p).2 = p.2}
  mul_mem' {f g} hf hg p := by
    rw [mul_apply, hf, hg]
  one_mem' _ := rfl
  inv_mem' {f} hf p := by
    have h := hf (f⁻¹ p)
    rw [← mul_apply, mul_inv_cancel, one_apply] at h
    exact h.symm

/-- Membership in `sndPreservingSubgroup` is preserving the second coordinate. -/
@[simp]
theorem mem_sndPreservingSubgroup_iff {f : (M × N) ≃ₘ^n⟮I.prod J, I.prod J⟯ (M × N)} :
    f ∈ sndPreservingSubgroup ↔ ∀ p, (f p).2 = p.2 :=
  Iff.rfl

end Diffeomorph
