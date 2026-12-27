/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import TauCeti.RepresentationTheory.Homological.ContCohomology.DiscreteGroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.AllDegreeColimit

/-!
# Vanishing of the continuous cohomology of a formation

Let `A` be the module of a formation on a profinite group `G`. Continuous cohomology is the colimit
of the cohomology of the finite quotients `G ⧸ V`, and the group cohomology `Hⁿ(G ⧸ V, A^V)` is the
cohomology of the layer `V ◁ G`. So the continuous cohomology `Hⁿ(G, A)` vanishes when `Hⁿ` of all
these layers vanishes. This passes from the finite layers of class field theory to the absolute
Galois group.

## Main results

* `TauCeti.ClassFieldTheory.Formation.subsingleton_continuousCohomology_of_forall_ofOpenNormal`:
  the continuous `Hⁿ(G, A)` of a formation vanishes when `Hⁿ` of every layer `V ◁ G` vanishes.
* `Formation.subsingleton_continuousCohomology_ofDiscreteModule_iff_of_addEquiv`: this
  vanishing can be read on any discrete `G`-module identified with the module of the formation.

## References

* J.-P. Serre, *Galois Cohomology*, Ch. I, §2.2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.2.5).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

attribute [local instance] TopRep.distribMulAction

/-! ### The layer of an open normal subgroup as a finite level -/

section Level

variable (V : OpenNormalSubgroup G)

/-- The level of an open normal subgroup `V` is the subgroup of the module fixed by `V`. -/
private theorem toAddSubgroup_level :
    (F.level V.toOpenSubgroup).toAddSubgroup =
      FixedPoints.addSubgroup V.toSubgroup F.module.V := by
  ext x
  rw [Submodule.mem_toAddSubgroup, Formation.mem_level, FixedPoints.mem_addSubgroup,
    Subtype.forall]
  rfl

/-- The coefficient module of the layer `V ◁ G` is the subgroup of the module fixed by `V`. -/
private def ofOpenNormalRepEquiv :
    ((NormalLayer.ofOpenNormal V).rep F).V ≃ₗ[ℤ] FixedPoints.addSubgroup V.toSubgroup F.module.V :=
  (LinearEquiv.ofEq _ _ (congrArg F.level (NormalLayer.top_ofOpenNormal V))).trans
    (AddEquiv.addSubgroupCongr (toAddSubgroup_level V)).toIntLinearEquiv

/-- `ofOpenNormalRepEquiv` moves no element of the module. -/
private theorem ofOpenNormalRepEquiv_apply_coe (x : ((NormalLayer.ofOpenNormal V).rep F).V) :
    ((ofOpenNormalRepEquiv V x : FixedPoints.addSubgroup V.toSubgroup F.module.V) : F.module.V) =
      ((x : F.level (NormalLayer.ofOpenNormal V).top) : F.toRep.V) := by
  rw [ofOpenNormalRepEquiv, LinearEquiv.trans_apply, AddEquiv.coe_toIntLinearEquiv,
    AddEquiv.addSubgroupCongr_apply, LinearEquiv.coe_ofEq_apply]

/-- **The cohomology of the layer `V ◁ G` is that of the finite level `V`**: Mathlib's
`Hⁿ(G ⧸ V, A^V)` of the layer, carried along `NormalLayer.galOfOpenNormalEquiv`, is the group
cohomology of the fixed points of `V` as a module for the finite quotient `G ⧸ V`. -/
private def layerGroupCohomologyIso (n : ℕ) :
    (NormalLayer.ofOpenNormal V).H F n ≅
      groupCohomology (Rep.ofDistribMulAction ℤ (G ⧸ V.toSubgroup)
        (FixedPoints.addSubgroup V.toSubgroup F.module.V)) n :=
  groupCohomology.mapIso (NormalLayer.galOfOpenNormalEquiv V) (ofOpenNormalRepEquiv V)
    (fun g => by
      induction g using QuotientGroup.induction_on with
      | H u =>
        refine LinearMap.ext fun x => Subtype.ext ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, NormalLayer.galOfOpenNormalEquiv_mk]
        exact (NormalLayer.rep_ρ_mk_apply_coe _ F u x).trans (Formation.toRep_ρ_apply F u x)) n

end Level

/-! ### Vanishing of the continuous cohomology of a formation -/

namespace Formation

variable (F)

/-- **Continuous cohomology vanishes when the cohomology of every finite level does**: if
`Hⁿ(G ⧸ V, A^V) = 0` for the layer `V ◁ G` of every open normal subgroup `V`, then `Hⁿ(G, A) = 0`
for the module `A` of the formation, because every class is inflated from a finite quotient. -/
theorem subsingleton_continuousCohomology_of_forall_ofOpenNormal (n : ℕ)
    (h : ∀ V : OpenNormalSubgroup G, Subsingleton ((NormalLayer.ofOpenNormal V).H F n)) :
    Subsingleton (continuousCohomology n F.module) := by
  have := F.smooth.discreteTopology
  have := F.smooth.continuousSMul
  suffices Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G F.module.V)) from
    (ofDiscreteModuleRestrictScalarsIntEquiv F.module n).symm.injective.subsingleton
  refine subsingleton_of_forall_eq 0 fun x => ?_
  -- `x` is inflated from a finite quotient `G ⧸ V`, whose cohomology vanishes
  obtain ⟨V, z, rfl⟩ := exists_continuousFiniteQuotientComparisonApp_eq x
  have := h V
  have : Subsingleton (groupCohomology (Rep.ofDistribMulAction ℤ (G ⧸ V.toSubgroup)
      (FixedPoints.addSubgroup V.toSubgroup F.module.V)) n) :=
    (layerGroupCohomologyIso V n).toLinearEquiv.symm.injective.subsingleton
  obtain ⟨e⟩ := nonempty_continuousCohomology_addEquiv_groupCohomology (G ⧸ V.toSubgroup)
    (FixedPoints.addSubgroup V.toSubgroup F.module.V) n
  rw [e.injective.subsingleton.elim z 0, map_zero]

/-- **Vanishing does not depend on the coefficient dictionary**: if a discrete `G`-module `M` is
identified with the module `A` of a formation by an equivariant `e : M ≃+ A`, then `Hⁿ(G, M)`
vanishes exactly when `Hⁿ(G, A)` does. -/
theorem subsingleton_continuousCohomology_ofDiscreteModule_iff_of_addEquiv
    {M : Type} [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] (e : M ≃+ F.toRep.V)
    (he : ∀ (g : G) (x : M), e (g • x) = F.toRep.ρ g (e x)) (n : ℕ) :
    Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G M)) ↔
      Subsingleton (continuousCohomology n F.module) := by
  have := F.smooth.discreteTopology
  have := F.smooth.continuousSMul
  let f : M ≃ₗ[ℤ] F.module.V := AddEquiv.toIntLinearEquiv e
  have hf (g : G) (x : M) : f (g • x) = g • f x := by
    rw [TopRep.distribMulAction_smul, ← toRep_ρ_apply]
    exact he g x
  exact (Equiv.ofBijective _
    (ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
      (ContinuousMulEquiv.refl G) f hf n)).subsingleton_congr.trans
    (ContCohomology.subsingleton_continuousCohomology_ofDiscreteModule_iff F.module n)

end Formation

end TauCeti.ClassFieldTheory
