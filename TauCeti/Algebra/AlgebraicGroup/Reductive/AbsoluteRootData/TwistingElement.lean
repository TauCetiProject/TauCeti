/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Character
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TwistingElement

/-!
# Twisting elements of a reductive group

Let `D` be an absolute root datum of a reductive group `G` over a field `k`, with maximal torus `T`.
A twisting element of `G` is a weight `θ` which is fixed by the Galois action on the based root
datum and pairs to `1` with every simple coroot, that is,
`D.base.IsTwistingElement D.galoisAction θ`. This file describes these elements through the
characters of `T` and of `G`.

The action in the definition is the based one, `TauCeti.AbsoluteRootData.galoisAction`, which
differs from the action on the characters of `T` by elements of the Weyl group. On the weights
killed by every coroot the two actions agree. So two twisting elements differ by a character of `T`
which is defined over `k` and killed by every coroot, and every such character translates a twisting
element to a twisting element. In characteristic zero these characters of `T` are the restrictions
of the characters of `G` over `k`, so the twisting elements, if there are any, form a torsor under
the group of characters of `G` over `k`.

## Main results

* `TauCeti.AbsoluteRootData.isTwistingElement_splittingAction_iff`: the condition can be checked on
  the Galois group of the splitting field.
* `TauCeti.AbsoluteRootData.mem_invariants_inf_corootKer_iff`: the weights which are fixed by the
  based action and killed by every coroot are the characters of the torus which are defined over `k`
  and killed by every coroot.
* `TauCeti.AbsoluteRootData.isTwistingElement_iff_of_isTwistingElement`: the twisting elements are
  the translates of one of them by these characters.
* `TauCeti.AbsoluteRootData.isTwistingElement_characterWeight_add_iff`: the characters of `G` over
  `k` act on the twisting elements by translation.
* `TauCeti.AbsoluteRootData.existsUnique_characterWeight_add_eq`: in characteristic zero this action
  is simply transitive.
* `TauCeti.AbsoluteRootData.isTwistingElement_iff_of_isEmpty`: if there are no roots, as for a
  torus, the twisting elements are the characters of the torus defined over `k`.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §5.2 (arXiv:1009.0785).
-/

public section

open CategoryTheory

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)
  {θ θ' x : X}

/-- **The twisting elements can be computed over the splitting field**: the absolute Galois group
and the Galois group of the splitting field give the same ones. -/
@[simp]
theorem isTwistingElement_splittingAction_iff :
    D.base.IsTwistingElement D.splittingAction θ ↔ D.base.IsTwistingElement D.galoisAction θ := by
  rw [galoisAction_factor,
    RootPairing.Base.isTwistingElement_comp_iff D.restrictSplittingField_surjective]

/-- **The weights which are fixed by the based Galois action and killed by every coroot** are the
characters of the torus which are defined over the ground field and killed by every coroot. -/
theorem mem_invariants_inf_corootKer_iff :
    x ∈ (D.rootDatum.weightRepresentation D.galoisAction).invariants ⊓ D.rootDatum.corootKer ↔
      (∃ g : GroupLike k (CommHopfAlgCat.quotient H.obj D.torus),
        groupLikeBaseChange g = (D.characterEquiv x).toMul) ∧ x ∈ D.rootDatum.corootKer := by
  rw [Submodule.mem_inf, exists_groupLikeBaseChange_eq_characterEquiv_iff]
  refine and_congr_left fun hx ↦ forall_congr' fun σ ↦ ?_
  rw [RootPairing.weightRepresentation_apply, D.galoisAction_smul_of_mem_corootKer σ hx]

variable {D} in
/-- **The twisting elements of a reductive group are the translates of one of them** by the
characters of the torus which are defined over the ground field and killed by every coroot. -/
theorem isTwistingElement_iff_of_isTwistingElement
    (h : D.base.IsTwistingElement D.galoisAction θ) :
    D.base.IsTwistingElement D.galoisAction θ' ↔
      (∃ g : GroupLike k (CommHopfAlgCat.quotient H.obj D.torus),
        groupLikeBaseChange g = (D.characterEquiv (θ' - θ)).toMul) ∧
      θ' - θ ∈ D.rootDatum.corootKer :=
  h.isTwistingElement_iff_sub_mem.trans D.mem_invariants_inf_corootKer_iff

/-- **Translation by the weight of a character of the group over the ground field** preserves the
twisting elements, in every characteristic. -/
@[simp]
theorem isTwistingElement_characterWeight_add_iff (χ : Additive (GroupLike k H.obj)) :
    D.base.IsTwistingElement D.galoisAction (D.characterWeight χ + θ) ↔
      D.base.IsTwistingElement D.galoisAction θ := by
  refine ⟨fun h ↦ h.isTwistingElement_iff_sub_mem.mpr ?_, fun h ↦
    h.isTwistingElement_iff_sub_mem.mpr ?_⟩
  · simpa using neg_mem (D.characterWeight_mem_invariants_inf_corootKer χ)
  · simpa using D.characterWeight_mem_invariants_inf_corootKer χ

variable {D} in
/-- **The twisting elements of a reductive group form a torsor under its characters over the ground
field**, in characteristic zero: two twisting elements differ by the weight of exactly one
character. That every character translates twisting elements to twisting elements is
`TauCeti.AbsoluteRootData.isTwistingElement_characterWeight_add_iff`. -/
theorem existsUnique_characterWeight_add_eq [CharZero k]
    (h : D.base.IsTwistingElement D.galoisAction θ)
    (h' : D.base.IsTwistingElement D.galoisAction θ') :
    ∃! χ : Additive (GroupLike k H.obj), D.characterWeight χ + θ = θ' := by
  obtain ⟨χ, hχ⟩ := D.range_characterWeight.ge (h.sub_mem h')
  exact ⟨χ, by simp [hχ], fun ψ hψ ↦
    D.characterWeight_injective (by rw [hχ, ← hψ, add_sub_cancel_right])⟩

variable {D} in
/-- **The direction of the affine subspace of twisting elements** consists of the weights of the
characters of the group over the ground field, in characteristic zero, if there is a twisting
element. -/
theorem direction_twistingElements [CharZero k] (h : D.base.IsTwistingElement D.galoisAction θ) :
    (D.base.twistingElements D.galoisAction).direction = LinearMap.range D.characterWeight := by
  rw [h.direction_twistingElements, range_characterWeight]

/-- **If there are no roots, the twisting elements are the characters of the torus defined over the
ground field.** This is the case of a torus, with the datum `TauCeti.AbsoluteRootData.ofTorus`. -/
theorem isTwistingElement_iff_of_isEmpty [IsEmpty ι] :
    D.base.IsTwistingElement D.galoisAction θ ↔
      ∃ g : GroupLike k (CommHopfAlgCat.quotient H.obj D.torus),
        groupLikeBaseChange g = (D.characterEquiv θ).toMul := by
  rw [exists_groupLikeBaseChange_eq_characterEquiv_iff,
    RootPairing.Base.isTwistingElement_iff_of_isEmpty]
  refine forall_congr' fun σ ↦ ?_
  rw [D.galoisAction_smul_of_mem_corootKer σ (RootPairing.mem_corootKer.mpr isEmptyElim)]

end TauCeti.AbsoluteRootData
