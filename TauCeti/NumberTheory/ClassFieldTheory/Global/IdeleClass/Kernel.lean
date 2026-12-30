/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ArtinMap
public import TauCeti.NumberTheory.NumberField.Global.Ideles.IdentityComponent.ClassGroup
public import TauCeti.Topology.Algebra.ContinuousMulEquiv

import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField

/-!
# The kernel of the absolute global Artin map

Let `K` be a number field. The absolute global Artin map `C_K → G_K^ab` is continuous and
surjective. This file proves that its kernel is the identity component `D_K` of the idele class
group, so that it induces an isomorphism of topological groups `C_K / D_K ≃ G_K^ab`.

The ray class field of a modulus `𝔪` is a finite abelian extension of `K` whose norm group is the
ray subgroup of `𝔪`. An idele class with trivial Artin symbol acts trivially on every ray class
field, so it lies in every ray subgroup, and the intersection of the ray subgroups is `D_K`
(`TauCeti.GlobalNumberFields.iInf_raySubgroup`).

## Main definitions

* `TauCeti.ClassFieldTheory.quotientConnectedComponentEquiv`: the isomorphism of topological groups
  `C_K / D_K ≃ G_K^ab` induced by the absolute global Artin map.

## Main results

* `TauCeti.ClassFieldTheory.ker_absoluteGlobalArtinMap`: the kernel of the absolute global Artin
  map is the identity component of the idele class group.
* `TauCeti.ClassFieldTheory.isOpenQuotientMap_absoluteGlobalArtinMap`: the absolute global Artin
  map is an open quotient map.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter IX.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Chapter VIII, §2.
-/

public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K]

/-- **The kernel of the absolute global Artin map is the identity component** of the idele class
group. -/
theorem ker_absoluteGlobalArtinMap :
    (absoluteGlobalArtinMap K).ker =
      Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) := by
  refine le_antisymm (fun c hc ↦ ?_)
    fun c hc ↦ absoluteGlobalArtinMap_eq_one_of_mem_connectedComponent K hc
  rw [← iInf_raySubgroup, Subgroup.mem_iInf]
  intro 𝔪
  rw [← range_ideleClassNormMap_rayClassField,
    ← decompositionRestrict_absoluteGlobalArtinMap_eq_one_iff, MonoidHom.mem_ker.mp hc, map_one]

variable {K} in
/-- The absolute global Artin symbol of an idele class is trivial exactly when the class lies in
the identity component. -/
@[simp]
theorem absoluteGlobalArtinMap_eq_one_iff {c : IdeleClassGroup (𝓞 K) K} :
    absoluteGlobalArtinMap K c = 1 ↔
      c ∈ Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) := by
  rw [← ker_absoluteGlobalArtinMap, MonoidHom.mem_ker]

/-- **Global reciprocity.** The absolute global Artin map induces an isomorphism of topological
groups from the quotient of the idele class group by its identity component to the topological
abelianization of the absolute Galois group. -/
def quotientConnectedComponentEquiv :
    IdeleClassGroup (𝓞 K) K ⧸ Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) ≃ₜ*
      Field.absoluteGaloisGroupAbelianization K :=
  ContinuousMulEquiv.ofBijectiveOfCompact
    (QuotientGroup.liftEquiv _ (surjective_absoluteGlobalArtinMap K)
      (ker_absoluteGlobalArtinMap K).symm)
    ((QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (continuous_absoluteGlobalArtinMap K))
    (MulEquiv.bijective _)

/-- The isomorphism `C_K / D_K ≃ G_K^ab` sends the coset of an idele class to its Artin symbol. -/
@[simp]
theorem quotientConnectedComponentEquiv_mk (c : IdeleClassGroup (𝓞 K) K) :
    quotientConnectedComponentEquiv K c = absoluteGlobalArtinMap K c := by
  simp [quotientConnectedComponentEquiv]

/-- The inverse isomorphism `G_K^ab ≃ C_K / D_K` sends the Artin symbol of an idele class to its
coset. -/
@[simp]
theorem quotientConnectedComponentEquiv_symm_absoluteGlobalArtinMap
    (c : IdeleClassGroup (𝓞 K) K) :
    (quotientConnectedComponentEquiv K).symm (absoluteGlobalArtinMap K c) = c := by
  rw [← quotientConnectedComponentEquiv_mk, ContinuousMulEquiv.symm_apply_apply]

/-- The absolute global Artin map is an open quotient map. -/
theorem isOpenQuotientMap_absoluteGlobalArtinMap :
    IsOpenQuotientMap (absoluteGlobalArtinMap K) := by
  convert (quotientConnectedComponentEquiv K).toHomeomorph.isOpenQuotientMap.comp
    (QuotientGroup.isOpenQuotientMap_mk
      (N := Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K))) using 1
  ext c
  simp

end TauCeti.ClassFieldTheory
