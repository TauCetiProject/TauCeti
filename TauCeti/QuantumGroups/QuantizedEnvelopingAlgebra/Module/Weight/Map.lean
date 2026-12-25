/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Transport

/-!
# Weight spaces under injective and surjective maps

Let `U` be the quantized enveloping algebra and `g : M → N` a `U`-linear map, which sends `M_λ` into
`N_λ` (`map_mem_weightSpace`). If `g` is injective, then `M_λ` is the preimage of `N_λ`. If `g` is
surjective and `M` is a type-1 weight module, then `g` maps `M_λ` onto `N_λ`. This holds for every
`q`, also when weight spaces of different weights agree: weight spaces are joint eigenspaces of the
`K_y`, and surjective intertwining maps carry spanning joint eigenspaces onto joint eigenspaces
(`TauCeti.map_iInf_eigenspace_eq_of_intertwine`).

## Main results

* `LinearMap.comap_weightSpace_of_injective`: the preimage of a weight space under an injective map.
* `TauCeti.QuantizedEnvelopingAlgebra.map_weightSpace_of_surjective`: the image of a weight space
  under a surjective map.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.exists_mem_weightSpace_map_eq`: a weight
  vector in the image of a type-1 weight module lifts to a vector of the same weight.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

/-- An injective `U`-linear map `g` identifies weight spaces: `g⁻¹(M_λ) = N_λ`. -/
theorem _root_.LinearMap.comap_weightSpace_of_injective (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M)
    (hg : Function.Injective g) (lam : X) :
    (weightSpace D q M lam).comap (g.restrictScalars K) = weightSpace D q N lam := by
  ext n
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
  refine ⟨fun hn => mem_weightSpace.mpr fun y => hg ?_, map_mem_weightSpace g⟩
  rw [map_smul, g.map_smul_of_tower]
  exact mem_weightSpace.mp hn y

/-- A surjective `U`-linear map out of a type-1 weight module is surjective on every type-1 weight
space, for every `q`. -/
theorem map_weightSpace_of_surjective (hM : IsTypeOneWeightModule D q M)
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (hg : Function.Surjective g) (lam : X) :
    (weightSpace D q M lam).map (g.restrictScalars K) = weightSpace D q N lam := by
  have hgK : Function.Surjective (g.restrictScalars K) := by
    simpa only [LinearMap.coe_restrictScalars] using hg
  rw [weightSpace_eq_iInf_eigenspace, weightSpace_eq_iInf_eigenspace]
  refine map_iInf_eigenspace_eq_of_intertwine hgK (fun y m => ?_) ?_ fun y => q ^ D.pairing lam y
  · simp only [DistribSMul.toLinearMap_apply, LinearMap.restrictScalars_apply, map_smul]
  · -- The weight spaces are among the joint eigenspaces of the `K_y`, and they span `M`.
    rw [eq_top_iff, ← isTypeOneWeightModule_iff.mp hM]
    refine iSup_le fun mu => ?_
    rw [weightSpace_eq_iInf_eigenspace]
    exact le_iSup (fun χ : Y → K =>
      ⨅ y, Module.End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (χ y)) _

/-- A weight vector in the image of a `U`-linear map out of a type-1 weight module is the image of
a vector of the same weight, for every `q`. The map need not be surjective. -/
theorem IsTypeOneWeightModule.exists_mem_weightSpace_map_eq (hM : IsTypeOneWeightModule D q M)
    {g : M →ₗ[QuantizedEnvelopingAlgebra D q] N} {lam : X} {n : N}
    (hn : n ∈ weightSpace D q N lam) (hng : n ∈ LinearMap.range g) :
    ∃ m ∈ weightSpace D q M lam, g m = n := by
  have h : (⟨n, hng⟩ : LinearMap.range g) ∈ weightSpace D q (LinearMap.range g) lam := by
    rw [← (LinearMap.range g).subtype.comap_weightSpace_of_injective Subtype.val_injective lam]
    exact hn
  rw [← map_weightSpace_of_surjective hM g.rangeRestrict g.surjective_rangeRestrict lam] at h
  obtain ⟨m, hm, hmn⟩ := Submodule.mem_map.mp h
  exact ⟨m, hm, congrArg Subtype.val hmn⟩

end TauCeti.QuantizedEnvelopingAlgebra
