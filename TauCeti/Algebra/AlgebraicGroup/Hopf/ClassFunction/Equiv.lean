/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Basic

/-! # Class functions under isomorphisms of affine groups -/

public section

open CategoryTheory TauCeti.HopfAlgebra

namespace CategoryTheory.Iso

variable {k : Type*} [CommRing k] {H H' : CommHopfAlgCat k}

/-- An isomorphism of commutative Hopf algebras induces an isomorphism of their algebras of
class functions. -/
noncomputable def classFunctionsEquiv (e : H' ≅ H) :
    classFunctions k H' ≃ₐ[k] classFunctions k H :=
  AlgEquiv.ofAlgHom (classFunctionsMap e.hom.hom) (classFunctionsMap e.inv.hom)
    (AlgHom.ext fun f ↦ Subtype.ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, coe_classFunctionsMap]
      exact _root_.CommHopfAlgCat.hom_inv_apply e (f : H))
    (AlgHom.ext fun f ↦ Subtype.ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, coe_classFunctionsMap]
      exact _root_.CommHopfAlgCat.inv_hom_apply e (f : H'))

/-- The isomorphism of class functions is the restriction of the coordinate isomorphism. -/
@[simp]
theorem coe_classFunctionsEquiv (e : H' ≅ H) (f : classFunctions k H') :
    (e.classFunctionsEquiv f : H) = e.hom.hom (f : H') := by
  simp [classFunctionsEquiv]

end CategoryTheory.Iso
