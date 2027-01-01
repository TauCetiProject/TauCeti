/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.FieldTheory.Galois.FiniteLevel

/-!
# Finite Galois levels killing the kernel on a subgroup

Let `L / K` be a normal extension and `S` a subgroup of `Gal(L/K)`. A finite Galois subextension
`M / K` **kills the kernel on `S`** of a homomorphism out of `Gal(L/K)` if the homomorphism is
trivial on the elements of `S` that restrict to the identity of `M`. This file shows that the
condition passes to larger `M`, and that such an `M` exists for a representation, continuous in
each vector, that takes finitely many values on `S`.

## Main results

* `TauCeti.ker_restrictNormalHom_inf_le_of_le`: every larger finite Galois level also works.
* `TauCeti.exists_ker_restrictNormalHom_inf_le_ker_of_finite_image`: a representation that is
  continuous in each vector and has finite image on `S` is trivial on the elements of `S` that
  restrict to the identity of some finite Galois level.
-/

public section

open Topology

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Larger levels also kill the kernel.** If the elements of a subgroup `S` of `Gal(L/K)` that
restrict to the identity of `M` lie in `N`, then the same holds for every finite Galois
subextension `M'` containing `M`. For `N` the kernel of a homomorphism `f`, this says that `M'`
kills the kernel of `f` on `S` if `M` does. -/
theorem ker_restrictNormalHom_inf_le_of_le {M M' : FiniteGaloisIntermediateField K L}
    (hMM' : M ≤ M') {S N : Subgroup Gal(L/K)}
    (h : (AlgEquiv.restrictNormalHom M).ker ⊓ S ≤ N) :
    (AlgEquiv.restrictNormalHom M').ker ⊓ S ≤ N := by
  refine (inf_le_inf_right S ?_).trans h
  rw [IntermediateField.restrictNormalHom_ker, IntermediateField.restrictNormalHom_ker]
  exact IntermediateField.fixingSubgroup_antitone hMM'

/-- **Finite image on a subgroup is seen at a finite level.** Let `L / K` be a normal extension and
`ρ` a representation of `Gal(L/K)` on a `T₁` module, continuous in each vector. If `ρ` takes
finitely many values on a subgroup `S`, then some finite Galois subextension `M` of `L / K` has
`ρ σ = 1` for every `σ ∈ S` restricting to the identity of `M`. -/
theorem exists_ker_restrictNormalHom_inf_le_ker_of_finite_image [Normal K L]
    {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] [TopologicalSpace V] [T1Space V]
    {ρ : Representation k Gal(L/K) V} {S : Subgroup Gal(L/K)}
    (hρ : ∀ v, Continuous (ρ · v)) (hfin : (ρ '' S).Finite) :
    ∃ M : FiniteGaloisIntermediateField K L,
      (AlgEquiv.restrictNormalHom M).ker ⊓ S ≤ ρ.ker := by
  -- The kernel `N` of `ρ` on `S` is closed, and of finite index since `ρ (S)` is finite, so it is
  -- open in `S`.
  set φ := ρ.comp S.subtype
  have : Finite φ.toHomUnits.range := by
    have := hfin.to_subtype
    refine Finite.of_injective (β := ρ '' S) (fun u ↦ ⟨u.val, ?_⟩) fun u v h ↦
      Subtype.ext (Units.ext (congrArg Subtype.val h))
    obtain ⟨σ, hσ⟩ := u.property
    refine ⟨σ, σ.property, ?_⟩
    rw [← hσ, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, Subgroup.coe_subtype]
  have hclosed : IsClosed (φ.toHomUnits.ker : Set S) := by
    have hset : (φ.toHomUnits.ker : Set S) = ⋂ v, (φ · v) ⁻¹' {v} := by
      ext σ
      simp only [SetLike.mem_coe, MonoidHom.ker_toHomUnits, MonoidHom.mem_ker, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h v ↦ by rw [h, one_apply_eq_self], fun h ↦ LinearMap.ext h⟩
    rw [hset]
    exact isClosed_iInter fun v ↦
      isClosed_singleton.preimage ((hρ v).comp continuous_subtypeVal)
  have hopen := φ.toHomUnits.ker.isOpen_of_isClosed_of_finiteIndex hclosed
  rw [MonoidHom.ker_toHomUnits] at hopen
  obtain ⟨t, ht, htN⟩ := (mem_nhds_subtype _ _ _).1 (hopen.mem_nhds φ.ker.one_mem)
  rw [Subgroup.coe_one] at ht
  obtain ⟨M, hM⟩ := exists_ker_restrictNormalHom_subset ht
  refine ⟨M, fun σ ⟨hσM, hσ⟩ ↦ ?_⟩
  have hσN : (⟨σ, hσ⟩ : S) ∈ φ.ker := htN (Set.mem_preimage.2 (hM hσM))
  rwa [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, ← MonoidHom.mem_ker] at hσN

end TauCeti
