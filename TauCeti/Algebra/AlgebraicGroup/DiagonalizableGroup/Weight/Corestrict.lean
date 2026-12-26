/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic

/-!
# Weight spaces and corestriction of finitely generated comodules

Let `π : C → R[X]` be a coalgebra morphism, for instance the coordinate morphism of a homomorphism
`D(X) → G`. A finitely generated `C`-comodule `V` has weight submodules
`TauCeti.DiagonalizableGroup.weightSpace V π x`. This file identifies them with the weight spaces of
the object `(TauCeti.FGComoduleCat.corestrict π).obj V` of the category of finitely generated
`R[X]`-comodules. So the results on weights in this category apply to the restriction of a
representation to a diagonalizable group.

## Main results

* `TauCeti.DiagonalizableGroup.weightSpace_eq_weightSpace_corestrict_obj`: the two descriptions of
  the weight spaces agree.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

universe u v w x

namespace TauCeti.DiagonalizableGroup

/-- The weight submodules of a finitely generated comodule `V` are the weight spaces of the
corestriction of `V` along `π` in the category of finitely generated comodules. -/
theorem weightSpace_eq_weightSpace_corestrict_obj {R : Type u} [CommSemiring R] {C : Type v}
    [AddCommMonoid C] [Module R C] [Coalgebra R C] {X : Type w} (V : FGComoduleCat.{u, v, x} R C)
    (π : C →ₗc[R] MonoidAlgebra R X) (g : X) :
    weightSpace V π g = Comodule.weightSpace R X ((FGComoduleCat.corestrict π).obj V) g :=
  -- The comodule underlying `(FGComoduleCat.corestrict π).obj V` is by definition `V` with the
  -- comodule structure `Comodule.Corestrict π`.
  weightSpace_eq_comoduleWeightSpace V π g

end TauCeti.DiagonalizableGroup
