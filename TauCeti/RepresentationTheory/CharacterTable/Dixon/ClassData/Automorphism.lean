/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Conj
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Fusion

/-!
# Conjugacy classes fixed by an automorphism, through class data

An automorphism `σ` of `G` permutes the conjugacy classes of `G`. Given class data
`d : TauCeti.ClassData G`, the class numbered `i` is fixed by `σ` exactly when `σ` maps the
representative `d.rep i` back into the class numbered `i`, that is, when the class-fusion map
`d.fusion d σ.toMonoidHom` fixes `i`. Counting fixed classes therefore reduces to a decidable
count over `Fin d.numClasses`.

## Main results

* `TauCeti.ClassData.natCard_fixedBy_conjClasses_eq_card`: the number of conjugacy classes fixed
  by `σ` is the number of indices fixed by the class-fusion map `d.fusion d σ.toMonoidHom`.
-/

public section

open MulAction

namespace TauCeti.ClassData

variable {G : Type*} [Group G] [DecidableRel (IsConj : G → G → Prop)]

/-- An automorphism fixes as many conjugacy classes as there are numbered classes whose
representative it maps into their own class, that is, as its class-fusion map has fixed points. -/
theorem natCard_fixedBy_conjClasses_eq_card (d : ClassData G) (σ : MulAut G) :
    Nat.card (fixedBy (ConjClasses G) σ) =
      Fintype.card {i : Fin d.numClasses // d.fusion d σ.toMonoidHom i = i} := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (d.equivConjClasses.subtypeEquiv fun i => ?_).symm
  -- Both sides say that `d.rep i` is conjugate to `σ (d.rep i)`.
  rw [fusion_eq_iff, ← d.classOf_eq_mk_iff, mem_fixedBy, equivConjClasses_apply, eq_comm,
    classOf_eq_mk, MulAut.smul_conjClasses_mk, MulEquiv.coe_toMonoidHom]

end TauCeti.ClassData
