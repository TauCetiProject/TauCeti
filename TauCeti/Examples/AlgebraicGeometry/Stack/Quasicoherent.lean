/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.OfIsStack

/-!
# The quasi-coherent pseudofunctor is a stack that is not in groupoids

The pseudofunctor `qcohPseudofunctor` sending a scheme `X` to its category of quasi-coherent
`𝒪_X`-modules is a stack for the fppf topology
(`TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_isStack_fppfTopology`), but it is not a
stack in groupoids: over a nonempty scheme the zero endomorphism of `𝒪_X` is not invertible
(`TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_not_isGroupoid`). It is a category-valued
stack that is its own stackification: the unit `qcohPseudofunctor ⟶ stackification fppf
qcohPseudofunctor` is an equivalence of pseudofunctors (`qcohStackificationEquivalence`), so the
fibres of the stackification are not groupoids either (`not_isGroupoid_stackification_obj`).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace TauCeti.QuasicoherentStackExample

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped Pseudofunctor.StrongTrans

/-- **The quasi-coherent stack is its own stackification.** Since `qcohPseudofunctor` is a stack
for the fppf topology, the unit of its stackification (along `u`-small covering families) is an
equivalence of pseudofunctors. -/
noncomputable def qcohStackificationEquivalence :
    Bicategory.Equivalence qcohPseudofunctor.{u}
      (TauCeti.Stack.stackification.{u} Scheme.fppfTopology qcohPseudofunctor.{u}) :=
  TauCeti.Stack.stackificationOfIsStack.{u, u, u + 1} _ _

/-- The stackification of the quasi-coherent stack is not groupoid-valued either: its fibre over a
nonempty scheme is equivalent to the category of quasi-coherent modules, through the unit. -/
theorem not_isGroupoid_stackification_obj (X : Scheme.{u}) [Nonempty X] :
    ¬ IsGroupoid ((TauCeti.Stack.stackification.{u} Scheme.fppfTopology
      qcohPseudofunctor.{u}).obj (.mk (op X))) :=
  fun _ ↦ qcohPseudofunctor_not_isGroupoid X <| isGroupoid_of_reflects_iso
    ((TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
      qcohPseudofunctor.{u}).app (.mk (op X))).toFunctor

end TauCeti.QuasicoherentStackExample
