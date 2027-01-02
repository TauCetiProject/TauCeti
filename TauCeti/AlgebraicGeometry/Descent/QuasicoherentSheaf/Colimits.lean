/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits

/-!
# Colimits in the pseudofunctor of quasi-coherent modules

The categories of quasi-coherent modules on schemes have small colimits, and pullback along every
morphism of schemes preserves them. This file states both facts for the pseudofunctor
`qcohPseudofunctor`, so that they apply to descent data and to strong transformations into it.

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry.Descent`:

* `hasColimitsOfShape_qcohPseudofunctor_obj`: the fibres have small colimits.
* `preservesColimitsOfShape_qcohPseudofunctor_map`: the transition functors preserve them.
-/

public section

open CategoryTheory Limits

universe w w' u

namespace TauCeti.AlgebraicGeometry.Descent

open _root_.AlgebraicGeometry

variable {J : Type w} [Category.{w'} J] [EssentiallySmall.{u} J]

/-- The fibres of the pseudofunctor of quasi-coherent modules have small colimits. -/
instance hasColimitsOfShape_qcohPseudofunctor_obj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    HasColimitsOfShape J (qcohPseudofunctor.obj T) :=
  inferInstanceAs (HasColimitsOfShape J (QuasicoherentSheaf T.as.unop))

/-- The transition functors of the pseudofunctor of quasi-coherent modules preserve small
colimits. -/
instance preservesColimitsOfShape_qcohPseudofunctor_map {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : T ⟶ T') : PreservesColimitsOfShape J (qcohPseudofunctor.map f).toFunctor := by
  rw [qcohPseudofunctor_map_toFunctor]
  exact QuasicoherentSheaf.preservesColimitsOfShape_pullback _

end TauCeti.AlgebraicGeometry.Descent
