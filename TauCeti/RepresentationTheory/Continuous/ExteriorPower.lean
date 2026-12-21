/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology

/-!
# Continuity of exterior powers of representations

Let `M` be a finite module with the module topology over a topological commutative ring `R`.
If a representation `ρ` of a monoid `G` on `M` has continuous orbit maps, so does its exterior
power for any topology on `⋀^k M` with continuous addition and scalar multiplication.

The exterior power is spanned by the wedges `v₁ ∧ ⋯ ∧ vₖ`, on which `⋀^k ρ(g)` acts by
`ρ(g) v₁ ∧ ⋯ ∧ ρ(g) vₖ`. The wedge is continuous by
`IsModuleTopology.continuous_multilinearMap`.

## Main results

* `Representation.continuous_exteriorPower_apply`: the orbit maps of `⋀^k ρ` are continuous when
  those of `ρ` are.
-/

public section

namespace Representation

variable {R G M : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Monoid G]
  [TopologicalSpace G] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsModuleTopology R M] [Module.Finite R M]

/-- **Continuity of exterior powers of a representation**: if `g ↦ ρ g v` is continuous for every
`v`, then `g ↦ (⋀^k ρ)(g) α` is continuous for every `k`-vector `α`. -/
theorem continuous_exteriorPower_apply (ρ : Representation R G M)
    (hρ : ∀ v, Continuous fun g ↦ ρ g v) (k : ℕ) [TopologicalSpace (⋀[R]^k M)]
    [ContinuousAdd (⋀[R]^k M)] [ContinuousSMul R (⋀[R]^k M)] (α : ⋀[R]^k M) :
    Continuous fun g ↦ ρ.exteriorPower k g α := by
  induction exteriorPower.mem_span_ιMulti α using Submodule.span_induction with
  | mem α hα =>
    obtain ⟨v, rfl⟩ := hα
    simp only [exteriorPower_apply_ιMulti]
    exact (IsModuleTopology.continuous_multilinearMap
      (exteriorPower.ιMulti R k (M := M)).toMultilinearMap).comp
      (continuous_pi fun i ↦ hρ (v i))
  | zero => simpa only [map_zero] using continuous_const
  | add α β _ _ hα hβ =>
    simp only [map_add]
    exact hα.add hβ
  | smul c α _ hα =>
    simp only [map_smul]
    exact hα.const_smul c

end Representation
