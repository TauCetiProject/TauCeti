/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Torus
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TwistingElement
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Rational

/-!
# Twisting elements of a reductive group

Let `D` be an absolute root datum of a reductive group `G` over a field `k`, with maximal torus `T`.
A twisting element of `G` is a weight `θ` which is fixed by the Galois action on the based root
datum and pairs to `1` with every simple coroot, that is,
`D.base.IsTwistingElement D.galoisAction θ`. This file describes these elements through the
characters of `T`.

The action in the definition is the based one, `TauCeti.AbsoluteRootData.galoisAction`, which
differs from the action on the characters of `T` by elements of the Weyl group. On the weights
killed by every coroot the two actions agree. So two twisting elements differ by a character of `T`
which is defined over `k` and killed by every coroot, and every such character translates a twisting
element to a twisting element.

## Main results

* `TauCeti.AbsoluteRootData.isTwistingElement_splittingAction_iff`: the condition can be checked on
  the Galois group of the splitting field.
* `TauCeti.AbsoluteRootData.mem_invariants_inf_corootKer_iff`: the weights which are fixed by the
  based action and killed by every coroot are the characters of the torus which are defined over `k`
  and killed by every coroot.
* `TauCeti.AbsoluteRootData.isTwistingElement_iff_of_isTwistingElement`: the twisting elements are
  the translates of one of them by these characters.
* `TauCeti.AbsoluteRootData.isTwistingElement_ofTorus_iff`: the twisting elements of a torus are its
  characters defined over `k`.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §5.2 (arXiv:1009.0785).
-/

public section

open CategoryTheory

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

section

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)
  {θ θ' x : X}

/-- **The twisting elements can be computed over the splitting field**: the absolute Galois group
and the Galois group of the splitting field give the same ones. -/
@[simp]
theorem isTwistingElement_splittingAction_iff :
    D.base.IsTwistingElement D.splittingAction θ ↔ D.base.IsTwistingElement D.galoisAction θ := by
  rw [galoisAction_factor,
    RootPairing.Base.isTwistingElement_comp_iff D.restrictSplittingField_surjective]

/-- A character of the torus is defined over the ground field exactly when the action on the root
datum of the torus fixes the corresponding weight. -/
theorem exists_groupLikeBaseChange_eq_characterEquiv_iff :
    (∃ g : GroupLike k (CommHopfAlgCat.quotient H.obj D.torus),
        groupLikeBaseChange g = (D.characterEquiv x).toMul) ↔
      ∀ σ, D.torusGaloisAction σ • x = x := by
  refine (D.isTorus.multiplicativeType.exists_groupLikeBaseChange_eq_iff _).trans <|
    forall_congr' fun σ ↦ ?_
  rw [← D.characterEquiv.injective.eq_iff, characterEquiv_torusGaloisAction_smul,
    ← Additive.toMul.injective.eq_iff, CommHopfAlgCat.toMul_smul]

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

end

/-- **The twisting elements of a torus are its characters defined over the ground field.** In
particular `0` is one. -/
theorem isTwistingElement_ofTorus_iff (hH : torusCommHopfAlgProperty k H)
    (E : FiniteGaloisIntermediateField k (AlgebraicClosure k))
    (hE : splitTorusCommHopfAlgProperty E (FiniteTypeCommHopfAlgCat.baseChange (K := E) H))
    {χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj ⊥)} :
    (ofTorus hH E hE).base.IsTwistingElement (ofTorus hH E hE).galoisAction χ ↔
      ∃ g : GroupLike k (CommHopfAlgCat.quotient H.obj ⊥), groupLikeBaseChange g = χ.toMul := by
  refine RootPairing.Base.isTwistingElement_iff_of_isEmpty.trans <|
    (forall_congr' fun σ ↦ ?_).trans
      ((ofTorus hH E hE).exists_groupLikeBaseChange_eq_characterEquiv_iff (x := χ)).symm
  rw [(ofTorus hH E hE).galoisAction_smul_of_mem_corootKer σ
    (RootPairing.mem_corootKer.mpr isEmptyElim)]

end TauCeti.AbsoluteRootData
