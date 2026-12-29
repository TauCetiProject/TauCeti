/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.TensorGeneration

/-!
# Weight spaces of finitely generated comodules: corestriction and direct sums

Let `π : C → R[X]` be a coalgebra morphism, for instance the coordinate morphism of a homomorphism
`D(X) → G`. A finitely generated `C`-comodule `V` has weight submodules
`TauCeti.DiagonalizableGroup.weightSpace V π x`. This file identifies them with the weight spaces of
the object `(TauCeti.FGComoduleCat.corestrict π).obj V` of the category of finitely generated
`R[X]`-comodules. So the results on weights in this category apply to the restriction of a
representation to a diagonalizable group.

It also shows that all finite direct sums of members of one finite family of comodules have their
weights in one finite set.

## Main results

* `TauCeti.DiagonalizableGroup.weightSpace_eq_weightSpace_corestrict_obj`: the two descriptions of
  the weight spaces agree.
* `TauCeti.DiagonalizableGroup.exists_finset_forall_weightSpace_eq_bot_of_iso_biproduct`: one finite
  set of weights for all finite direct sums of members of a finite family.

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

open CategoryTheory Limits in
/-- **Finite direct sums of members of a finite family have uniformly bounded weights.** Let `M` be
a finite family of finitely generated comodules. There is a finite set of weights which contains
the weights of every comodule isomorphic to a finite direct sum of members of the family, with any
number of repetitions. -/
theorem exists_finset_forall_weightSpace_eq_bot_of_iso_biproduct {R : Type u} [CommRing R]
    {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C] {X : Type w} {J : Type*} [Finite J]
    (M : J → FGComoduleCat.{u, v, x} R C) (π : C →ₗc[R] MonoidAlgebra R X) :
    ∃ S : Finset X, ∀ (ι : Type*) [Finite ι] (d : ι → J) (W : FGComoduleCat.{u, v, x} R C),
      (W ≅ ⨁ fun i ↦ M (d i)) → ∀ g ∉ S, weightSpace W π g = ⊥ := by
  have hfin := Set.finite_iUnion fun j ↦ finite_setOf_weightSpace_ne_bot (M j) π
  -- After corestriction to `R[X]`, the comodules with weights in this finite set are closed under
  -- finite direct sums.
  let P := FGComoduleCat.hasWeightsIn.{u, w, x} R X hfin.toFinset
  have hM (j : J) : P ((FGComoduleCat.corestrict π).obj (M j)) :=
    (FGComoduleCat.hasWeightsIn_iff _).mpr <| Comodule.hasWeightsIn_iff_subset.mpr fun g hg ↦ by
      rw [Set.mem_ofPred_eq, ← weightSpace_eq_weightSpace_corestrict_obj] at hg
      simpa using ⟨j, hg⟩
  refine ⟨hfin.toFinset, fun ι _ d W e g hg ↦ ?_⟩
  have hW : P ((FGComoduleCat.corestrict π).obj W) :=
    P.prop_of_iso ((FGComoduleCat.corestrict π).mapIso e ≪≫
      (FGComoduleCat.corestrict π).mapBiproduct _).symm <|
        P.prop_of_isLimit_fan (biproduct.isLimit _) fun i ↦ hM (d i)
  rw [weightSpace_eq_weightSpace_corestrict_obj]
  exact Comodule.hasWeightsIn_iff.mp ((FGComoduleCat.hasWeightsIn_iff _).mp hW) g
    (by simpa using hg)

end TauCeti.DiagonalizableGroup
