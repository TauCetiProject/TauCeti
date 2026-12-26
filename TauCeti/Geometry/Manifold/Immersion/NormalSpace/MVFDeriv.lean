/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic

/-!
# Derivatives of functions vanishing along an immersion

If a function `ν : N → F'` into a normed space vanishes along an immersion `f : M → N` near `x`,
its derivative at `f x` vanishes on the tangent range of `f`, so it takes the same value on two
ambient tangent vectors with the same normal class
(`Manifold.IsImmersion.mvfderiv_eq_of_normalClass_eq`). This is the elimination rule matching
`Manifold.IsImmersion.normalClass_eq_iff`.
-/

public section

open Filter
open scoped Manifold ContDiff Topology

namespace Manifold.IsImmersion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} {f : M → N} {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- **A function vanishing along an immersion differentiates through normal classes.** If `ν`
vanishes along an immersion `f` near `x`, its derivative at `f x` takes the same value on
tangent vectors with the same normal class. -/
theorem mvfderiv_eq_of_normalClass_eq (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0)
    {ν : N → F'} (hν : MDifferentiableAt J 𝓘(𝕜, F') ν (f x)) (hν₀ : ∀ᶠ a in 𝓝 x, ν (f a) = 0)
    {w w' : TangentSpace J (f x)} (h : hf.normalClass x hn w = hf.normalClass x hn w') :
    mvfderiv J ν (f x) w = mvfderiv J ν (f x) w' := by
  obtain ⟨τ, hτ⟩ := (hf.mem_tangentRange_iff x hn _).1 ((hf.normalClass_eq_iff x hn _ _).1 h)
  have hd0 : HasMFDerivAt I 𝓘(𝕜, F') (ν ∘ f) x 0 :=
    (hasMFDerivAt_const (0 : F') x).congr_of_eventuallyEq hν₀
  have hτ0 : mvfderiv J ν (f x) (mfderiv I J f x τ) = 0 := by
    rw [← mvfderiv_comp_apply x hν (hf.contMDiff.mdifferentiableAt hn) τ]
    simp [mvfderiv, hd0.mfderiv]
  rw [hτ, map_sub] at hτ0
  exact sub_eq_zero.1 hτ0

end Manifold.IsImmersion
