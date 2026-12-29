/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Projection
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.WeightSupport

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
* `CoalgHom.hasWeightsIn_corestrict_obj_iff`: the weights of `V` lie in a finite set `T` exactly
  when the projection `π.weightSum T` onto the weights in `T` is the identity of `V`.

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

/-- The weights of `V` along `π` lie in the finite set `T` if and only if `π.weightSum T` acts on
`V` as the identity. -/
theorem _root_.CoalgHom.hasWeightsIn_corestrict_obj_iff {R : Type u} [CommSemiring R] {C : Type v}
    [AddCommMonoid C] [Module R C] [Coalgebra R C] {X : Type w} (π : C →ₗc[R] MonoidAlgebra R X)
    (V : FGComoduleCat.{u, v, x} R C) (T : Finset X) :
    Comodule.HasWeightsIn R X ((FGComoduleCat.corestrict π).obj V) T ↔
      ∀ v : V, Comodule.convolutionAction (π.weightSum T) v = v := by
  classical
  refine ⟨fun h v ↦ ?_, fun h ↦ Comodule.hasWeightsIn_iff.mpr fun g hg ↦
    (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_⟩
  · rw [π.weightSum_eq_sum, map_sum, LinearMap.sum_apply]
    -- The comodule `(FGComoduleCat.corestrict π).obj V` is by definition `V` with the comodule
    -- structure `Comodule.Corestrict π`.
    exact (Finset.sum_congr rfl fun g _ ↦
      LinearMap.congr_fun (convolutionAction_convPrecomp_monoidCoeff V π g) v).trans
        (h.sum_weightProj (V := (FGComoduleCat.corestrict π).obj V) v)
  · rw [← weightSpace_eq_weightSpace_corestrict_obj] at hv
    exact (h v).symm.trans <|
      (π.convolutionAction_weightSum_of_mem (V := V) T hv).trans (ite_eq_right hg)

end TauCeti.DiagonalizableGroup
