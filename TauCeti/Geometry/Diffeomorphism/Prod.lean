/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Group

/-!
# Self-diffeomorphisms of a product preserving the second coordinate

For manifolds `M` and `N`, the self-diffeomorphisms of `M × N` that map each slice `M × {y}` to
itself form a subgroup of the diffeomorphism group (`Diffeomorph.sndPreservingSubgroup`).

## Main definitions

* `Diffeomorph.sndPreservingSubgroup`: the diffeomorphisms of a product `M × N` that preserve
  the second coordinate.
-/

public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}

/-- The subgroup of self-diffeomorphisms of a product `M × N` that preserve the second coordinate,
that is, map each slice `M × {y}` to itself. -/
def sndPreservingSubgroup : Subgroup ((M × N) ≃ₘ^n⟮I.prod J, I.prod J⟯ (M × N)) where
  carrier := {f | ∀ p, (f p).2 = p.2}
  one_mem' _ := rfl
  mul_mem' {f g} hf hg p := (hf (g p)).trans (hg p)
  inv_mem' {f} hf p := by
    have h := hf (f.symm p)
    rw [apply_symm_apply] at h
    exact h.symm

/-- Membership in `Diffeomorph.sndPreservingSubgroup` is preservation of the second coordinate. -/
@[simp]
theorem mem_sndPreservingSubgroup_iff {f : (M × N) ≃ₘ^n⟮I.prod J, I.prod J⟯ (M × N)} :
    f ∈ sndPreservingSubgroup ↔ ∀ p, (f p).2 = p.2 :=
  Iff.rfl

end Diffeomorph
