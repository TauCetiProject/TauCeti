/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Smooth actions descended through an equivariant surjective submersion

Let `f : M → N` be a surjective `C^n` submersion from a manifold whose model has no boundary, and
let a type `Γ` act on `M` and on `N` so that `f` is equivariant. If every `γ : Γ` acts on `M` by a
`C^m` map, `m ≤ n`, then it also acts on `N` by a `C^m` map
(`Manifold.IsSubmersion.contMDiffConstSMul`, with the additive version
`Manifold.IsSubmersion.contMDiffConstVAdd`): `γ • ·` on `N` composed with `f` is `f` composed
with `γ • ·` on `M`, and smoothness descends along `f`
(`Manifold.IsSubmersion.contMDiff_comp_iff`). This applies to an action commuting with a group
whose orbit space is a quotient manifold, for which the quotient map is such a submersion.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 4.29
  (characteristic property of surjective smooth submersions).
-/

public section

open Function
open scoped ContDiff Manifold

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n m : ℕ∞ω} {f : M → N} {Γ : Type*} [SMul Γ M] [SMul Γ N]

/-- **Smooth actions descend along equivariant surjective submersions.** If `f : M → N` is a
surjective `C^n` submersion with boundaryless source, `m ≤ n`, and `f (γ • x) = γ • f x` for all
`γ` and `x`, then `Γ` acts on `N` by `C^m` maps as soon as it acts on `M` by `C^m` maps. -/
@[to_additive /-- **Smooth additive actions descend along equivariant surjective submersions.**
If `f : M → N` is a surjective `C^n` submersion with boundaryless source, `m ≤ n`, and
`f (γ +ᵥ x) = γ +ᵥ f x` for all `γ` and `x`, then `Γ` acts additively on `N` by `C^m` maps as soon
as it acts additively on `M` by `C^m` maps. -/]
theorem IsSubmersion.contMDiffConstSMul [I.Boundaryless] [ContMDiffConstSMul I m Γ M]
    (h : IsSubmersion I J n f) (hsurj : Surjective f) (hm : m ≤ n)
    (hf : ∀ (γ : Γ) (x : M), f (γ • x) = γ • f x) : ContMDiffConstSMul J m Γ N := by
  refine ⟨fun γ ↦ (h.contMDiff_comp_iff hsurj hm).1 ?_⟩
  have hcomm : (fun y : N ↦ γ • y) ∘ f = f ∘ fun x : M ↦ γ • x :=
    funext fun x ↦ (hf γ x).symm
  rw [hcomm]
  exact (h.contMDiff.of_le hm).comp (contMDiff_const_smul γ)

end Manifold
