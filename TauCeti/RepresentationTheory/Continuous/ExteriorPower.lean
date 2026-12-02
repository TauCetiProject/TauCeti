/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ExteriorPower
public import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Continuity of exterior powers of representations

Let `G` be a monoid with a topology, and `ρ` a representation of `G` on a finite-dimensional
Hausdorff topological vector space `M` whose orbit maps `g ↦ ρ g v` are continuous. Then the orbit
maps `g ↦ (⋀^k ρ)(g) α` of its exterior powers are continuous too, for any topology on `⋀^k M` with
continuous addition and scalar multiplication.

The exterior power is spanned by the wedges `v₁ ∧ ⋯ ∧ vₖ`, on which `⋀^k ρ(g)` acts by
`ρ(g) v₁ ∧ ⋯ ∧ ρ(g) vₖ`, and the wedge is a multilinear map on a finite-dimensional space, hence
continuous.

## Main results

* `Representation.continuous_exteriorPower_apply`: the orbit maps of `⋀^k ρ` are continuous when
  those of `ρ` are.
-/

public section

namespace Representation

variable {𝕜 G M : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G] [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul 𝕜 M] [T2Space M] [FiniteDimensional 𝕜 M]

/-- **Continuity of exterior powers of a representation**: if `g ↦ ρ g v` is continuous for every
`v`, then `g ↦ (⋀^k ρ)(g) α` is continuous for every `k`-vector `α`. -/
theorem continuous_exteriorPower_apply (ρ : Representation 𝕜 G M)
    (hρ : ∀ v, Continuous fun g ↦ ρ g v) (k : ℕ) [TopologicalSpace (⋀[𝕜]^k M)]
    [ContinuousAdd (⋀[𝕜]^k M)] [ContinuousSMul 𝕜 (⋀[𝕜]^k M)] (α : ⋀[𝕜]^k M) :
    Continuous fun g ↦ ρ.exteriorPower k g α := by
  -- The `k`-vectors `α` for which `g ↦ (⋀^k ρ)(g) α` is continuous form a subspace containing
  -- the wedges.
  have hα : α ∈ Submodule.span 𝕜 (Set.range (exteriorPower.ιMulti 𝕜 k (M := M))) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction hα using Submodule.span_induction with
  | mem α hα =>
    obtain ⟨v, rfl⟩ := hα
    simp only [exteriorPower_apply_ιMulti]
    exact (exteriorPower.ιMulti 𝕜 k).toMultilinearMap.continuous_of_finiteDimensional.comp
      (continuous_pi fun i ↦ hρ (v i))
  | zero => simpa only [map_zero] using continuous_const
  | add α β _ _ hα hβ =>
    simp only [map_add]
    exact hα.add hβ
  | smul c α _ hα =>
    simp only [map_smul]
    exact hα.const_smul c

end Representation
