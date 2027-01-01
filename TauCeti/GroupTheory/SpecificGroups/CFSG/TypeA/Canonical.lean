/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.ChevalleyGroup
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Canonical.Steinberg
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeA.CharacterMap
import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeA.NegativeRoot

/-!
# The type-A models and the canonical ambient group

For a type-A index `d`, of family `A_r(q)` or `²A_r(q)`, two groups are attached to `d` over the
algebraic closure `K` of its prime field. The represented ambient group
`TauCeti.TypeALieIndex.AmbientGroup d` is the explicit special linear carrier `SlStd.points r K`,
with its raising and lowering subgroups, its weight torus and its Steinberg map
`TauCeti.TypeALieIndex.steinberg`. The canonical ambient group
`TauCeti.ValidLieTypeIndex.CanonicalAmbientGroup d` is the group of `K`-points of the simply
connected Chevalley group `G_sc(A_r)`, with its root subgroups, its torus and its own, independently
defined, Steinberg map `TauCeti.ValidLieTypeIndex.canonicalSteinberg`.

This file identifies the two. The isomorphism `TauCeti.TypeALieIndex.carrierEquivCanonical d` is
the comparison `TauCeti.SlStd.chevalleyGroupEquiv` of the standard carrier with `G_sc(A_r)`. It

* sends the raising subgroup `x_i(u)` and the lowering subgroup `x_{-i}(u)` of the carrier to the
  root subgroups of `G_sc(A_r)` at `αᵢ` and `-αᵢ`, with the same parameter `u`;
* sends the weight torus of the carrier to the canonical torus, with the same fundamental-weight
  coordinates;
* intertwines the represented Steinberg map with the canonical one, `e ∘ F = Fᶜ ∘ e`, on both
  families: the entrywise `q`-power Frobenius on `A_r(q)`, and on `²A_r(q)` the signed reverse
  inverse transpose after it, against the pinned graph automorphism after the `q`-power Frobenius
  of `G_sc(A_r)`.

The positive and negative simple root subgroups generate the canonical ambient group, so the
comparison is unique: a homomorphism from the carrier to the canonical ambient group with the same
values on those root subgroups is `carrierEquivCanonical d`
(`TauCeti.TypeALieIndex.eq_carrierEquivCanonical`). In the composite form
`TauCeti.TypeALieIndex.carrierEquivCanonical_comp_steinberg`, the intertwining is the hypothesis
of `TauCeti.fixedSubgroupCongr` and `TauCeti.FixedPointCandidate.congr`, which transport the fixed
points of the Steinberg maps and their derived central quotients.

## Main definitions

* `TauCeti.TypeALieIndex.carrierEquivCanonical`: the isomorphism from the represented type-A
  ambient group onto the canonical ambient group.

## Main results

* `TauCeti.TypeALieIndex.carrierEquivCanonical_simpleRootSubgroup`,
  `TauCeti.TypeALieIndex.carrierEquivCanonical_rootSubgroupPoints_inr` and
  `TauCeti.TypeALieIndex.carrierEquivCanonical_weightTorus`: the comparison matches the signed
  simple root subgroups and the torus.
* `TauCeti.TypeALieIndex.carrierEquivCanonical_steinberg`,
  `TauCeti.TypeALieIndex.carrierEquivCanonical_comp_steinberg` and
  `TauCeti.TypeALieIndex.carrierEquivCanonical_symm_canonicalSteinberg`: the comparison and its
  inverse intertwine the represented and canonical Steinberg maps.
* `TauCeti.TypeALieIndex.eq_carrierEquivCanonical`: uniqueness of the comparison.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 3, Corollary 5 to Theorem 4′, and Chapter 11.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.
-/

public section

namespace TauCeti.TypeALieIndex

open LieTypeIndex (not_usesHalfFrobenius_of_isTypeA)

noncomputable section

/-- **The comparison of a type-A model with the canonical ambient group**: the isomorphism from
the explicit special linear carrier of a type-A index onto the points of the simply connected
Chevalley group `G_sc(A_r)` over the same algebraic closure. On both families it is the comparison
`TauCeti.SlStd.chevalleyGroupEquiv` of the standard carrier with `G_sc(A_r)`
(`carrierEquivCanonical_ofA`, `carrierEquivCanonical_ofTwistedA`). -/
-- The match destructures `d` so that the Dynkin type of the index reduces to `A r` in each branch,
-- where the standard carrier and `G_sc(A_r)` are compared.
def carrierEquivCanonical : (d : TypeALieIndex) → d.AmbientGroup ≃* d.val.CanonicalAmbientGroup
  | ⟨⟨.A _ _, hv⟩, _⟩ | ⟨⟨.twistedA _ _, hv⟩, _⟩ =>
      SlStd.chevalleyGroupEquiv _ (ValidLieTypeIndex.dynkinType_valid ⟨_, hv⟩) _
  | ⟨⟨.B _ _, _⟩, h⟩ | ⟨⟨.C _ _, _⟩, h⟩ | ⟨⟨.D _ _, _⟩, h⟩ | ⟨⟨.twistedD _ _, _⟩, h⟩
  | ⟨⟨.E6 _, _⟩, h⟩ | ⟨⟨.E7 _, _⟩, h⟩ | ⟨⟨.E8 _, _⟩, h⟩ | ⟨⟨.F4 _, _⟩, h⟩ | ⟨⟨.G2 _, _⟩, h⟩
  | ⟨⟨.twistedE6 _, _⟩, h⟩ | ⟨⟨.trialityD4 _, _⟩, h⟩ | ⟨⟨.suzuki _, _⟩, h⟩
  | ⟨⟨.reeG2 _, _⟩, h⟩ | ⟨⟨.reeF4 _, _⟩, h⟩ | ⟨⟨.tits, _⟩, h⟩ =>
      ((LieTypeIndex.isTypeA_iff _).mp h).elim

/-- On `A_r(q)` the comparison is the comparison of the standard carrier with `G_sc(A_r)`. -/
theorem carrierEquivCanonical_ofA (rank : ℕ) (q : PrimePower)
    (hvalid : (LieTypeIndex.A rank q).Valid) :
    (ofA rank q hvalid).carrierEquivCanonical =
      SlStd.chevalleyGroupEquiv rank (ofA rank q hvalid).val.dynkinType_valid
        (ofA rank q hvalid).val.Closure :=
  (rfl)

/-- On `²A_r(q)` the comparison is the comparison of the standard carrier with `G_sc(A_r)`. -/
theorem carrierEquivCanonical_ofTwistedA (rank : ℕ) (q : PrimePower)
    (hvalid : (LieTypeIndex.twistedA rank q).Valid) :
    (ofTwistedA rank q hvalid).carrierEquivCanonical =
      SlStd.chevalleyGroupEquiv rank (ofTwistedA rank q hvalid).val.dynkinType_valid
        (ofTwistedA rank q hvalid).val.Closure :=
  (rfl)

variable (d : TypeALieIndex)

/-! ## The pinning and the torus -/

/-- **The comparison matches the positive simple root subgroups**: it sends the raising subgroup
`x_i(u)` of the carrier to the canonical root subgroup at the simple root `αᵢ`, with the same
parameter. -/
@[simp]
theorem carrierEquivCanonical_simpleRootSubgroup (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    d.carrierEquivCanonical (d.simpleRootSubgroup i u) =
      d.val.canonicalRootSubgroup (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i) u := by
  rcases d.exists_eq_ofA_or_exists_eq_ofTwistedA with
    ⟨rank, q, hvalid, rfl⟩ | ⟨rank, q, hvalid, rfl⟩
  · rw [carrierEquivCanonical_ofA, simpleRootSubgroup_def,
      ValidLieTypeIndex.canonicalRootSubgroup_def]
    exact SlStd.chevalleyGroupEquiv_rootSubgroupPoints_inl rank _ _ i u
  · rw [carrierEquivCanonical_ofTwistedA, simpleRootSubgroup_def,
      ValidLieTypeIndex.canonicalRootSubgroup_def]
    exact SlStd.chevalleyGroupEquiv_rootSubgroupPoints_inl rank _ _ i u

/-- **The comparison matches the negative simple root subgroups**: it sends the lowering subgroup
`x_{-i}(u)` of the carrier to the canonical root subgroup at the negative simple root `-αᵢ`, with
the same parameter. -/
@[simp]
theorem carrierEquivCanonical_rootSubgroupPoints_inr (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    d.carrierEquivCanonical (SlStd.rootSubgroupPoints d.val.rank (.inr i) d.val.Closure u) =
      d.val.canonicalRootSubgroup
        ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)) u := by
  rcases d.exists_eq_ofA_or_exists_eq_ofTwistedA with
    ⟨rank, q, hvalid, rfl⟩ | ⟨rank, q, hvalid, rfl⟩
  · rw [carrierEquivCanonical_ofA, ValidLieTypeIndex.canonicalRootSubgroup_def]
    exact SlStd.chevalleyGroupEquiv_rootSubgroupPoints_inr rank _ _ i u
  · rw [carrierEquivCanonical_ofTwistedA, ValidLieTypeIndex.canonicalRootSubgroup_def]
    exact SlStd.chevalleyGroupEquiv_rootSubgroupPoints_inr rank _ _ i u

/-- **The comparison matches the tori**: it sends the weight-torus point of the carrier with
parameter `s` to the canonical torus point with the same fundamental-weight coordinates. -/
@[simp]
theorem carrierEquivCanonical_weightTorus (s : Fin d.val.rank → d.val.Closureˣ) :
    d.carrierEquivCanonical (d.weightTorus s) = d.val.canonicalTorus s := by
  rcases d.exists_eq_ofA_or_exists_eq_ofTwistedA with
    ⟨rank, q, hvalid, rfl⟩ | ⟨rank, q, hvalid, rfl⟩
  · rw [carrierEquivCanonical_ofA, weightTorus_def, ValidLieTypeIndex.canonicalTorus_def]
    exact SlStd.chevalleyGroupEquiv_weightTorusPoints rank _ _ s
  · rw [carrierEquivCanonical_ofTwistedA, weightTorus_def, ValidLieTypeIndex.canonicalTorus_def]
    exact SlStd.chevalleyGroupEquiv_weightTorusPoints rank _ _ s

/-- The inverse comparison sends the canonical root subgroup at `αᵢ` to the raising subgroup of
the carrier at node `i`. -/
@[simp]
theorem carrierEquivCanonical_symm_canonicalRootSubgroup_simpleIndex (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    d.carrierEquivCanonical.symm
        (d.val.canonicalRootSubgroup (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i) u) =
      d.simpleRootSubgroup i u := by
  rw [MulEquiv.symm_apply_eq, carrierEquivCanonical_simpleRootSubgroup]

/-- The inverse comparison sends the canonical root subgroup at `-αᵢ` to the lowering subgroup of
the carrier at node `i`. -/
@[simp]
theorem carrierEquivCanonical_symm_canonicalRootSubgroup_reflectionPerm_simpleIndex
    (i : Fin d.val.rank) (u : Multiplicative d.val.Closure) :
    d.carrierEquivCanonical.symm
        (d.val.canonicalRootSubgroup
          ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)
            (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)) u) =
      SlStd.rootSubgroupPoints d.val.rank (.inr i) d.val.Closure u := by
  rw [MulEquiv.symm_apply_eq, carrierEquivCanonical_rootSubgroupPoints_inr]

/-- The inverse comparison sends the canonical torus point with parameter `s` to the weight-torus
point of the carrier with the same parameter. -/
@[simp]
theorem carrierEquivCanonical_symm_canonicalTorus (s : Fin d.val.rank → d.val.Closureˣ) :
    d.carrierEquivCanonical.symm (d.val.canonicalTorus s) = d.weightTorus s := by
  rw [MulEquiv.symm_apply_eq, carrierEquivCanonical_weightTorus]

/-! ## Uniqueness -/

/-- **Uniqueness of the comparison**: a homomorphism from the type-A carrier to the canonical
ambient group that sends the raising and lowering subgroups at each node to the canonical root
subgroups at `αᵢ` and `-αᵢ`, with the same parameter, is `carrierEquivCanonical d`. -/
theorem eq_carrierEquivCanonical {f : d.AmbientGroup →* d.val.CanonicalAmbientGroup}
    (hpos : ∀ i u, f (d.simpleRootSubgroup i u) =
      d.val.canonicalRootSubgroup (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i) u)
    (hneg : ∀ i u, f (SlStd.rootSubgroupPoints d.val.rank (.inr i) d.val.Closure u) =
      d.val.canonicalRootSubgroup
        ((d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).reflectionPerm
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)
          (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i)) u) :
    f = d.carrierEquivCanonical.toMonoidHom := by
  have h : f.comp d.carrierEquivCanonical.symm.toMonoidHom = MonoidHom.id _ :=
    d.val.canonicalAmbientGroup_hom_ext (fun i u => by simp [hpos]) fun i u => by simp [hneg]
  refine MonoidHom.ext fun g => ?_
  simpa using DFunLike.congr_fun h (d.carrierEquivCanonical g)

/-! ## The Steinberg maps -/

/-- **The comparison intertwines the Steinberg maps**: it carries the represented Steinberg map of
a type-A index, entrywise `q`-power Frobenius on `A_r(q)` and signed reverse inverse transpose after
it on `²A_r(q)`, to the canonical Steinberg map, `e (F g) = Fᶜ (e g)`. -/
@[simp]
theorem carrierEquivCanonical_steinberg (g : d.AmbientGroup) :
    d.carrierEquivCanonical (d.steinberg g) =
      d.val.canonicalSteinberg (d.carrierEquivCanonical g) := by
  -- Both sides, conjugated back to the canonical ambient group, agree on the signed simple root
  -- subgroups, where the canonical Steinberg map is the graph-twisted one.
  have h : (d.carrierEquivCanonical.toMonoidHom.comp d.steinberg).comp
      d.carrierEquivCanonical.symm.toMonoidHom = d.val.canonicalSteinberg := by
    refine d.val.canonicalAmbientGroup_hom_ext (fun i u => ?_) fun i u => ?_ <;>
      simp [d.val.canonicalSteinberg_of_not_usesHalfFrobenius
        (not_usesHalfFrobenius_of_isTypeA d.property)]
  simpa using DFunLike.congr_fun h (d.carrierEquivCanonical g)

/-- **The comparison intertwines the Steinberg maps**, as an equation of homomorphisms
`e ∘ F = Fᶜ ∘ e`. -/
theorem carrierEquivCanonical_comp_steinberg :
    (d.carrierEquivCanonical : d.AmbientGroup →* d.val.CanonicalAmbientGroup).comp d.steinberg =
      d.val.canonicalSteinberg.comp d.carrierEquivCanonical :=
  MonoidHom.ext d.carrierEquivCanonical_steinberg

/-- The inverse comparison carries the canonical Steinberg map to the represented one. -/
@[simp]
theorem carrierEquivCanonical_symm_canonicalSteinberg (g : d.val.CanonicalAmbientGroup) :
    d.carrierEquivCanonical.symm (d.val.canonicalSteinberg g) =
      d.steinberg (d.carrierEquivCanonical.symm g) := by
  rw [MulEquiv.symm_apply_eq, carrierEquivCanonical_steinberg, MulEquiv.apply_symm_apply]

end

end TauCeti.TypeALieIndex
