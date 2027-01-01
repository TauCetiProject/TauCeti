/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Weight spaces for finitely semisimple actions

Generalized and honest weight spaces of a nilpotent Lie algebra agree whenever the maximal
generalized eigenspaces of every acting endomorphism are its eigenspaces, in particular whenever
every acting endomorphism is finitely semisimple: its restriction to every finitely generated
invariant submodule is semisimple. This uses Mathlib's equality for generalized eigenspaces over a
commutative ring and needs neither a splitting field nor finite-dimensionality. The agreement passes
to every Lie module that embeds into the given one.
-/

public section

namespace TauCeti

open LieModule

universe u v w

variable {R : Type u} {L : Type v} {M : Type w} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing.IsNilpotent L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Generalized and honest weight spaces of a nilpotent Lie algebra agree when the maximal
generalized eigenspaces of every acting endomorphism are its eigenspaces. -/
theorem genWeightSpace_eq_weightSpace_of_maxGenEigenspace_eq_eigenspace
    (h : ∀ (x : L) (μ : R), (toEnd R L M x).maxGenEigenspace μ = (toEnd R L M x).eigenspace μ)
    (χ : L → R) : genWeightSpace M χ = weightSpace M χ := by
  ext m
  rw [mem_genWeightSpace, mem_weightSpace]
  refine forall_congr' fun x ↦ ?_
  rw [← Module.End.mem_maxGenEigenspace, h, Module.End.mem_eigenspace_iff, toEnd_apply_apply]

/-- Generalized and honest weight spaces of a nilpotent Lie algebra agree when every acting
endomorphism is finitely semisimple. The scalars may form any commutative ring. -/
theorem genWeightSpace_eq_weightSpace_of_isFinitelySemisimple
    (h : ∀ x : L, (toEnd R L M x).IsFinitelySemisimple) (χ : L → R) :
    genWeightSpace M χ = weightSpace M χ :=
  genWeightSpace_eq_weightSpace_of_maxGenEigenspace_eq_eigenspace
    (fun x ↦ (h x).maxGenEigenspace_eq_eigenspace) χ

/-- If the generalized weight space of `χ` in a Lie module is the honest weight space, then so is
the one in every Lie module that embeds into it. -/
theorem genWeightSpace_eq_weightSpace_of_injective {M' : Type*} [AddCommGroup M'] [Module R M']
    [LieRingModule L M'] [LieModule R L M'] {f : M →ₗ⁅R,L⁆ M'} (hf : Function.Injective f)
    {χ : L → R} (h : genWeightSpace M' χ = weightSpace M' χ) :
    genWeightSpace M χ = weightSpace M χ := by
  refine le_antisymm (fun m hm ↦ (mem_weightSpace χ m).mpr fun x ↦ hf ?_)
    (weightSpace_le_genWeightSpace M χ)
  have hfm : f m ∈ weightSpace M' χ := h ▸ map_genWeightSpace_le f (LieSubmodule.mem_map_of_mem hm)
  rw [f.map_lie, map_smul, (mem_weightSpace χ _).mp hfm x]

end TauCeti
