/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic

/-!
# Differentiability of the factor between proportional sections along a map

Let `W` and `W'` be sections of a vector bundle along a map `γ`, with `W' = c W` near `t` for a
scalar function `c`. If both have coordinate readings differentiable at `t` and `W t ≠ 0`, then `c`
is differentiable at `t`
(`TauCeti.Manifold.mdifferentiableAt_of_eventually_eq_smul_sectionAlong`). This is the
differentiable counterpart of `TauCeti.VectorBundle.continuousAt_of_eventually_eq_smul`. It applies
for instance to two normal fields of a hypersurface.
-/

public section

open Bundle Filter
open scoped Manifold Topology

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [SeparatingDual 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {J : ModelWithCorners 𝕜 E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {γ : N → M} {W W' : ∀ t, V (γ t)} {c : N → 𝕜} {t : N}

/-- **Differentiability of a fibrewise scalar factor.** Let `W` and `W'` be sections of a vector
bundle along a map `γ`, whose coordinate readings are differentiable at `t`, with `W' = c W` near
`t`. If `W t ≠ 0`, then `c` is differentiable at `t`. -/
theorem mdifferentiableAt_of_eventually_eq_smul_sectionAlong
    (hW : MDifferentiableAt J 𝓘(𝕜, F) (sectionCoord 𝕜 (F := F) γ W (γ t)) t)
    (hW' : MDifferentiableAt J 𝓘(𝕜, F) (sectionCoord 𝕜 (F := F) γ W' (γ t)) t)
    (h : ∀ᶠ s in 𝓝 t, W' s = c s • W s) (h0 : W t ≠ 0) :
    MDifferentiableAt J 𝓘(𝕜, 𝕜) c t := by
  have hne : sectionCoord 𝕜 (F := F) γ W (γ t) t ≠ 0 := fun h' ↦ h0 <| by
    rw [← symmL_sectionCoord_self (𝕜 := 𝕜) (F := F) γ W t, h', map_zero]
  -- A functional `φ` on the model fibre turns the relation into one between scalar functions.
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hne
  have hu := φ.contMDiff.mdifferentiableAt one_ne_zero |>.comp t hW
  have hu' := φ.contMDiff.mdifferentiableAt one_ne_zero |>.comp t hW'
  refine (hu'.mul ((differentiableAt_inv hφ).mdifferentiableAt.comp t hu)).congr_of_eventuallyEq ?_
  filter_upwards [h, hu.continuousAt.eventually_ne hφ] with s hs hs0
  have hr : sectionCoord 𝕜 (F := F) γ W' (γ t) s =
      c s • sectionCoord 𝕜 (F := F) γ W (γ t) s := by
    rw [sectionCoord_apply, sectionCoord_apply, hs, map_smul]
  simp only [Pi.mul_apply, Function.comp_apply, hr, map_smul, smul_eq_mul]
  exact (mul_inv_cancel_right₀ hs0 _).symm

end TauCeti.Manifold
