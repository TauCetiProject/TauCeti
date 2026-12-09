/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Equivalence
public import TauCeti.Algebra.Category.CommAlgCat.Int
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic

/-!
# The absolute Zariski topology

Commutative rings in universe `u` are the same as commutative `ULift ℤ`-algebras
(`TauCeti.CommAlgCat.intEquivalence`). Transporting the algebraic Zariski topology along this
equivalence gives a Grothendieck topology `zariskiTopologyAbsolute` on `CommRingCat.{u}ᵒᵖ`, with the
same sheaves (`sheafEquivalenceAbsolute`). No locally ringed space is involved.

## Main definitions

* `TauCeti.CommAlgCat.zariskiTopologyAbsolute`: the Zariski topology on `CommRingCat.{u}ᵒᵖ`,
  induced from `zariskiTopology (ULift ℤ)` along `intEquivalence`.
* `TauCeti.CommAlgCat.sheafEquivalenceAbsolute`: Zariski sheaves over `ULift ℤ` are equivalent to
  Zariski sheaves on `CommRingCat.{u}ᵒᵖ`.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.CommAlgCat

/-- The algebraic Zariski topology on `CommRingCat.{u}ᵒᵖ`, transported from
`zariskiTopology (ULift ℤ)` along `intEquivalence`. -/
noncomputable def zariskiTopologyAbsolute : GrothendieckTopology CommRingCat.{u}ᵒᵖ :=
  intEquivalence.op.inverse.inducedTopology (zariskiTopology (ULift.{u} ℤ))

/-- A sieve on a commutative ring covers for `zariskiTopologyAbsolute` iff its image in
`ULift ℤ`-algebras covers for `zariskiTopology (ULift ℤ)`. -/
lemma mem_zariskiTopologyAbsolute_iff {X : CommRingCat.{u}ᵒᵖ} (S : Sieve X) :
    S ∈ zariskiTopologyAbsolute X ↔
      S.functorPushforward intEquivalence.op.inverse ∈
        zariskiTopology (ULift.{u} ℤ) (intEquivalence.op.inverse.obj X) :=
  Functor.mem_inducedTopology_iff_of_isCoverDense _ _ S

instance : intEquivalence.{u}.op.inverse.IsDenseSubsite zariskiTopologyAbsolute
    (zariskiTopology (ULift.{u} ℤ)) :=
  inferInstanceAs (intEquivalence.op.inverse.IsDenseSubsite
    (intEquivalence.op.inverse.inducedTopology _) _)

/-- Zariski sheaves on `ULift ℤ`-algebras are equivalent to Zariski sheaves on commutative
rings. -/
noncomputable def sheafEquivalenceAbsolute :
    Sheaf (zariskiTopology (ULift.{u} ℤ)) (Type u) ≌ Sheaf zariskiTopologyAbsolute.{u} (Type u) :=
  intEquivalence.op.sheafCongr _ _ _

/-- The underlying presheaf of the transport of a Zariski sheaf to commutative rings. -/
@[simp]
lemma sheafEquivalenceAbsolute_functor_obj_obj
    (G : Sheaf (zariskiTopology (ULift.{u} ℤ)) (Type u)) :
    (sheafEquivalenceAbsolute.functor.obj G).obj = intEquivalence.op.inverse.op ⋙ G.obj :=
  (rfl)

/-- The underlying presheaf of the transport of a Zariski sheaf on commutative rings to
`ULift ℤ`-algebras. -/
@[simp]
lemma sheafEquivalenceAbsolute_inverse_obj_obj (F : Sheaf zariskiTopologyAbsolute.{u} (Type u)) :
    (sheafEquivalenceAbsolute.inverse.obj F).obj = intEquivalence.op.functor.op ⋙ F.obj :=
  (rfl)

end TauCeti.CommAlgCat
