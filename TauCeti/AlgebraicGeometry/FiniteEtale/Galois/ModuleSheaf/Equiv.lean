/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.ModuleSheaf.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SmoothSheaf
public import TauCeti.CategoryTheory.Galois.ModuleSheaf.Equiv

/-!
# Étale sheaves of modules on a field as smooth Galois representations

Let `K` be a field with separable closure `Ω`, and let `Λ` be a commutative ring. Étale sheaves of
`Λ`-modules on `Spec K` are equivalent to `Λ`-modules with a linear action of `Gal(Ω/K)` whose
stabilizers are open, that is to continuous actions on discrete `Λ`-modules
(`TauCeti.VanishingCycles.fieldModuleSheavesEquiv`). There is no finiteness condition on the
sheaves, and no condition on the characteristic of `Λ`. This is the linear form of
`TauCeti.VanishingCycles.fieldSheavesEquiv`. The étale sheaf attached to a representation is
`TauCeti.FiniteEtaleScheme.galoisModuleSheaf`.

## Main definitions

* `TauCeti.VanishingCycles.fieldModuleSheavesEquiv K Ω Λ`: étale sheaves of `Λ`-modules on `Spec K`
  are smooth representations of `Gal(Ω/K)` over `Λ`.

## Main results

* `TauCeti.VanishingCycles.fieldModuleSheavesEquiv_inverse_obj`: the étale sheaf corresponding to a
  smooth representation is `galoisModuleSheaf`.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé VIII, §2.
* The Stacks Project, Tag 03QQ.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry FintypeCatDiscrete

universe u

namespace TauCeti.VanishingCycles

open FiniteEtaleScheme

variable (K : Type u) [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  [IsGalois K Ω] (Λ : Type u) [CommRing Λ]

/-- **Étale sheaves of modules on a field are smooth Galois representations** (SGA 4, Exposé VIII,
§2). For a separable closure `Ω` of `K`, étale sheaves of `Λ`-modules on `Spec K` are equivalent to
`Λ`-modules with a linear action of `Gal(Ω/K)` whose stabilizers are open. -/
noncomputable def fieldModuleSheavesEquiv :
    Sheaf (Scheme.smallEtaleTopology (Spec (.of K))) (ModuleCat.{u} Λ) ≌
      SmoothRep.{u} Λ Gal(Ω/K) :=
  (jointlySurjectiveSheafEquiv K Ω (ModuleCat.{u} Λ)).trans
    (ContAction.moduleSheafEquiv Λ Gal(Ω/K))

/-- The functor of `fieldModuleSheavesEquiv K Ω Λ` restricts an étale sheaf to finite étale
`K`-schemes, transports it to finite continuous `Gal(Ω/K)`-sets and takes its stalk at the
forgetful point. -/
@[simp]
theorem fieldModuleSheavesEquiv_functor :
    (fieldModuleSheavesEquiv K Ω Λ).functor =
      (jointlySurjectiveSheafEquiv K Ω (ModuleCat.{u} Λ)).functor ⋙
        ContAction.fromModuleSheaf Λ Gal(Ω/K) := by
  rw [fieldModuleSheavesEquiv, Equivalence.trans_functor, ContAction.moduleSheafEquiv_functor]

/-- The inverse of `fieldModuleSheavesEquiv K Ω Λ` sends a smooth representation to the sheaf of
`Gal(Ω/K)`-maps into it and transports that sheaf to an étale sheaf on `Spec K`. -/
@[simp]
theorem fieldModuleSheavesEquiv_inverse :
    (fieldModuleSheavesEquiv K Ω Λ).inverse = ContAction.toModuleSheaf Λ Gal(Ω/K) ⋙
      (jointlySurjectiveSheafEquiv K Ω (ModuleCat.{u} Λ)).inverse := by
  rw [fieldModuleSheavesEquiv, Equivalence.trans_inverse, ContAction.moduleSheafEquiv_inverse]

variable {Λ}

/-- The étale sheaf corresponding to a smooth representation `V` is `galoisModuleSheaf`. -/
theorem fieldModuleSheavesEquiv_inverse_obj (V : SmoothRep.{u} Λ Gal(Ω/K)) :
    (fieldModuleSheavesEquiv K Ω Λ).inverse.obj V = galoisModuleSheaf K Ω V.obj.ρ := by
  rw [fieldModuleSheavesEquiv_inverse, galoisModuleSheaf_def, Functor.comp_obj,
    ContAction.toModuleSheaf_obj]

end TauCeti.VanishingCycles
