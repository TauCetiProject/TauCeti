/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Tilde.BaseChange
public import TauCeti.CategoryTheory.Sites.Descent.Representation.Preadditive

/-!
# Additivity for the representation of a comodule

`TauCeti.ComoduleCat.qcohRepresentation R H` sends a comodule `V` over a commutative Hopf algebra
`H` to the representation of the points of `Spec H` on the quasi-coherent module `V~`.

## Main statements

* `TauCeti.ComoduleCat.additive_qcohRepresentation`: the representation functor is additive.
* `TauCeti.ComoduleCat.additive_qcohRepresentationOver`: it is also additive after base change.
-/

public section

noncomputable section

universe u

open CategoryTheory Pseudofunctor AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

namespace TauCeti

variable (R : Type u) [CommRing R] (H : Type u) [CommRing H] [HopfAlgebra R H]

namespace ComoduleCat

/-- Passing from a comodule to the representation on its associated sheaf is additive. -/
instance additive_qcohRepresentation : (qcohRepresentation R H).Additive := by
  have := (tildeEquiv (R := .of R)).functor.additive_of_preserves_binary_products
  -- The fibre of the representation is the category of quasi-coherent sheaves.
  have h : (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙
      (tildeEquiv (R := .of R)).functor).Additive := inferInstance
  have := (Functor.additive_iff_of_iso (qcohRepresentationCompForgetIso R H)).mpr h
  exact Functor.additive_of_comp_faithful _ (Representation.forget qcohPseudofunctor _)

variable {R H} {S : Scheme.{u}} {s : S ⟶ Spec (.of R)}

/-- The representation on the pullback of the associated sheaf is additive in the comodule. -/
instance additive_qcohRepresentationOver : (qcohRepresentationOver H s).Additive := by
  -- By definition this is the composite with pullback of representations.
  exact inferInstanceAs (qcohRepresentation R H ⋙
    Representation.pullback s ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app _)).Additive

end ComoduleCat

end TauCeti
