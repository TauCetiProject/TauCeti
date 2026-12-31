/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.EquivariantBlock.Basic
public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic

/-!
# Continuity of the character of a block

Let `H` be an algebra over a field `K`, let `V` be an `H`-module, and let
`ρ : A →ₐ[K] Module.End H V` be an action of a `K`-algebra `A` on `V` by `H`-linear endomorphisms.
If a family of operators `ρ a` is FG-continuous on a nonzero vector of the block of `V` for a
character of `A`, then the values of the character are FG-continuous in the same parameter.

## Main results

* `AlgHom.fgContinuous_apply_of_mem_maxGenCharSubmodule`: the values of a character are
  FG-continuous if the operators are FG-continuous on a nonzero vector of its block.
-/

public section

namespace AlgHom

variable {K H A V : Type*} [Field K] [Ring H] [Algebra K H] [Semiring A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Module H V] [IsScalarTower K H V] {ρ : A →ₐ[K] Module.End H V}

/-- **A character is continuous if its operators are continuous on a vector of its block.** Let `v`
be a nonzero vector of the block for the character `χ`. If a family `ρ (s x)` of operators is
FG-continuous on `v`, then `χ (s x)` is FG-continuous in `x`. -/
theorem fgContinuous_apply_of_mem_maxGenCharSubmodule {R X : Type*} [CommSemiring R]
    [TopologicalSpace R] [TopologicalSpace X] [Algebra R K] [Module R V] [IsScalarTower R K V]
    {χ : A →ₐ[K] K} {v : V} (hv : v ∈ ρ.maxGenCharSubmodule χ) (hv₀ : v ≠ 0) {s : X → A}
    (hs : TauCeti.FGContinuous R fun x ↦ ρ (s x) v) :
    TauCeti.FGContinuous R fun x ↦ χ (s x) := by
  obtain ⟨l, hl⟩ := exists_dual_apply_eq_of_mem_maxGenCharSpace _
    (ρ.mem_maxGenCharSubmodule_iff_mem_maxGenCharSpace.mp hv) hv₀
  simp only [comp_apply, Algebra.lsmul_apply, Module.End.smul_def] at hl
  simpa only [LinearMap.restrictScalars_apply, hl] using hs.map (l.restrictScalars R)

end AlgHom
