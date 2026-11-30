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

Checks for SchemeAndStackFoundations §1.18 (stacks in groupoids, stackification). The
pseudofunctor `qcohPseudofunctor` sending a scheme `X` to its category of quasi-coherent
`𝒪_X`-modules is a stack for the fppf topology
(`TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_isStack_fppfTopology`), but it is not a
stack in groupoids: over a nonempty scheme the zero endomorphism of `𝒪_X` is not invertible
(`not_isGroupoid_qcohPseudofunctor_obj`). It is a category-valued stack that is its own
stackification: the unit `qcohPseudofunctor ⟶ stackification fppf qcohPseudofunctor` is an
equivalence of pseudofunctors (`qcohStackificationEquivalence`), so the fibres of the
stackification are not groupoids either (`not_isGroupoid_stackification_obj`). The construction
of stacks in groupoids therefore does not apply to it.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.QuasicoherentStackExample

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped Pseudofunctor.StrongTrans

/-- **Quasi-coherent modules do not form a groupoid.** Over a nonempty scheme `X`, the category
of quasi-coherent `𝒪_X`-modules has a non-invertible morphism, the zero endomorphism of `𝒪_X`: if
it were invertible, `𝒪_X` would be a zero object, so `Γ(X, ⊤)` would be the zero ring. -/
theorem not_isGroupoid_qcohPseudofunctor_obj (X : Scheme.{u}) [Nonempty X] :
    ¬ IsGroupoid (qcohPseudofunctor.obj (.mk (op X))) := by
  intro h
  change IsGroupoid (QuasicoherentSheaf X) at h
  let O : QuasicoherentSheaf X := 𝟙_ (QuasicoherentSheaf X)
  have : IsIso (0 : O ⟶ O) := IsGroupoid.all_isIso _
  have hO : IsZero O := IsZero.of_mono_zero O O
  have hO' := (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op ⊤)).map_isZero
    ((ObjectProperty.ι _).map_isZero hO)
  exact not_subsingleton Γ(X, ⊤) (ModuleCat.subsingleton_of_isZero hO')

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
      qcohPseudofunctor.{u}).obj (.mk (op X))) := by
  intro h
  refine not_isGroupoid_qcohPseudofunctor_obj X ⟨fun f ↦ ?_⟩
  let e := ((TauCeti.Stack.toStackification.{u, u, u + 1} Scheme.fppfTopology
    qcohPseudofunctor.{u}).app (.mk (op X))).toFunctor
  have : IsIso (e.map f) := IsGroupoid.all_isIso _
  exact isIso_of_fully_faithful e f

end TauCeti.QuasicoherentStackExample
