/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalDegree

/-!
# The topology of a completed extension is its module topology

Let `P'` be a place of `F' / k'` lying over the place `P` of `F / k`, where `F'` is integral over
`F` and the residue extension at `P'` is finite. The completion `F̂'_{P'}` is then a
finite-dimensional vector space over `F̂_P` through the completed extension
(`TauCeti.Place.finiteDimensional_completion`). This file shows that its valuation topology is the
`F̂_P`-module topology (`TauCeti.Place.isModuleTopology_completion`), the finest topology making
`F̂'_{P'}` a topological `F̂_P`-module. Consequently every `F̂_P`-linear map from `F̂'_{P'}` to a
topological `F̂_P`-module is continuous; in particular so is every coordinate for an `F̂_P`-basis.

The completed valuation ring `𝒪̂_{P'}` is a finite module over `𝒪̂_P`
(`TauCeti.Place.moduleFinite_completionIntegers`). Choosing `𝒪̂_P`-generators `s_j` of `𝒪̂_{P'}`,
the `F̂_P`-linear map `c ↦ ∑ c_j s_j` from `F̂_Pᵐ` onto `F̂'_{P'}` is continuous and open: a ball
`ϖ^N 𝒪̂_{P'}` around zero is the image of the box `(ϖ^N 𝒪̂_P)ᵐ`, for a uniformizer `ϖ` of `P`.
So the topology of `F̂'_{P'}` is the quotient topology of `F̂_Pᵐ`, which is the module topology.

## Main results

* `TauCeti.Place.isModuleTopology_completion`: `F̂'_{P'}` carries the `F̂_P`-module topology.

## References

* J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979, Chapter II, §2.
-/

public section

open Topology

namespace TauCeti.Place

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
  [Algebra k F] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [Algebra F F']
  [IsScalarTower k k' F'] [IsScalarTower k F F']
  [Algebra.IsIntegral F F'] (P : Place k F) (P' : Place k' F')
  (hP : P'.restrict k F = P) [FiniteDimensional (P'.restrict k F).ResidueField P'.ResidueField]

/-- **The completed extension carries the module topology.** For an integral extension `F' / F`
with finite residue extension at `P' ∣ P`, the valuation topology of `F̂'_{P'}` is its module
topology as a vector space over `F̂_P`. Hence every `F̂_P`-linear map from `F̂'_{P'}` to a
topological `F̂_P`-module is continuous. -/
theorem isModuleTopology_completion :
    letI := P.completionExtensionAlgebra P' hP
    IsModuleTopology P.Completion P'.Completion := by
  let _ := P.completionExtensionAlgebra P' hP
  let _ := P.completionIntegersExtensionAlgebra P' hP
  have := P.moduleFinite_completionIntegers P' hP
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := P.completionPlace.integers)
    (M := P'.completionPlace.integers)
  -- The `F̂_P`-linear map `c ↦ ∑ c_j s_j` from `F̂_Pᵐ` to `F̂'_{P'}`.
  let L := Fintype.linearCombination P.Completion (fun j ↦ (s j : P'.Completion))
  have hL (c : Fin m → P.Completion) :
      L c = ∑ j, P.completionExtension P' hP (c j) * s j := by
    simp [L, Fintype.linearCombination_apply, Algebra.smul_def,
      algebraMap_completionExtensionAlgebra]
  have hLc : Continuous L := by
    simp_rw [funext hL]
    exact continuous_finsetSum _ fun j _ ↦
      ((P.continuous_completionExtension P' hP).comp (continuous_apply j)).mul continuous_const
  obtain ⟨ϖ, hϖ0, hϖ⟩ := P.completionPlace.exists_ne_zero_ord_eq 1
  -- `L` is surjective: every `y` becomes integral after division by some `a ≠ 0`.
  have hLs : Function.Surjective L := fun y ↦ by
    obtain ⟨a, ha0, ha⟩ := exists_ne_zero_div_completionExtension_mem_integers P P' hP y
    obtain ⟨d, hd⟩ := exists_eq_linearCombination_of_div_mem_integers P P' hP s hs ha0 ha
    exact ⟨_, hd.symm⟩
  -- `L` is open: the image of every neighbourhood of zero contains a ball `ϖ^N 𝒪̂_{P'}`.
  have hLo : IsOpenMap L := by
    refine IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr (Filter.le_map fun V hV ↦ ?_)
    rw [nhds_pi, Filter.mem_pi'] at hV
    obtain ⟨I, t, ht, hIt⟩ := hV
    obtain ⟨b, hb⟩ := P.exists_forall_sub_mem_completionPlace_filtration_mem
      (x := 0) (Filter.iInter_mem.mpr ht)
    set a := ϖ ^ b.toNat
    have ha0 : a ≠ 0 := pow_ne_zero _ hϖ0
    have hnhds : (fun y ↦ y / P.completionExtension P' hP a) ⁻¹'
        (P'.completionPlace.integers : Set P'.Completion) ∈ 𝓝 0 :=
      (continuous_id.div_const _).continuousAt.preimage_mem_nhds
        (by simpa using (isOpen_completionPlace_integers P').mem_nhds (zero_mem _))
    filter_upwards [hnhds] with y hy
    obtain ⟨d, rfl⟩ := exists_eq_linearCombination_of_div_mem_integers P P' hP s hs ha0 hy
    refine ⟨_, hIt fun j _ ↦ ?_, rfl⟩
    refine Set.mem_iInter.mp (hb _ ?_) j
    rw [sub_zero]
    refine P.completionPlace.filtration_antitone (Int.self_le_toNat b) ?_
    simpa using P.completionPlace.mul_mem_filtration
      ((P.completionPlace.mem_filtration_iff_le_ord ha0).mpr (by simp [a, hϖ]))
      (P.completionPlace.mem_filtration_zero_iff.mpr (d j).property)
  exact ⟨((hLo.isQuotientMap hLc hLs).eq_coinduced).trans
    (ModuleTopology.eq_coinduced_of_surjective hLs).symm⟩

end TauCeti.Place
