/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Conj
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Basic

/-!
# Conjugacy classes fixed by an automorphism, through class data

An automorphism `σ` of `G` permutes the conjugacy classes of `G`. Given class data
`d : TauCeti.ClassData G`, the class numbered `i` is fixed by `σ` exactly when `σ` maps the
representative `d.rep i` back into the class numbered `i`. Counting fixed classes therefore
reduces to a decidable count over `Fin d.numClasses`.

## Main results

* `TauCeti.ClassData.natCard_fixedBy_conjClasses_eq_card`: the number of conjugacy classes fixed
  by `σ` is the number of indices `i` with `d.index (σ (d.rep i)) = i`.
-/

public section

open MulAction

namespace TauCeti.ClassData

variable {G : Type*} [Group G] [DecidableRel (IsConj : G → G → Prop)]

/-- An automorphism fixes as many conjugacy classes as there are numbered classes whose
representative it maps into their own class. -/
theorem natCard_fixedBy_conjClasses_eq_card (d : ClassData G) (σ : MulAut G) :
    Nat.card (fixedBy (ConjClasses G) σ) =
      Fintype.card {i : Fin d.numClasses // d.index (σ (d.rep i)) = i} := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (d.equivConjClasses.subtypeEquiv fun i => ?_).symm
  rw [mem_fixedBy, equivConjClasses_apply, classOf_eq_mk, MulAut.smul_conjClasses_mk,
    ConjClasses.mk_eq_mk_iff_isConj, index_eq_iff, isConj_comm]

end TauCeti.ClassData
