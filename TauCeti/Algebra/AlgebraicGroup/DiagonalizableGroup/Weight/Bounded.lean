/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.TensorGeneration

/-!
# Families of comodules with weights in one finite set

Let `f : C → R[G]` be a coalgebra map to a monoid algebra, for instance the restriction of
functions from an affine group scheme to a split torus with character lattice `G`. If a `C`-comodule
is projective over `R` and its matrix coefficients lie in a finitely generated submodule `E ≤ C`,
then its weights along `f` lie in a finite subset of `G` which depends on `E` and `f` only, and not
on the comodule.

Likewise, all finite direct sums of members of one finite family of finitely generated comodules
have their weights along `f` in one finite subset of `G`. Here the comodules need not be projective.

## Main results

* `TauCeti.DiagonalizableGroup.exists_finset_forall_weightSpace_eq_bot`: one finite set of weights
  for all projective comodules with matrix coefficients in `E`.
* `TauCeti.DiagonalizableGroup.exists_finset_forall_weightSpace_eq_bot_of_iso_biproduct`: one finite
  set of weights for all finite direct sums of members of a finite family.
-/

public section

universe u v w x

namespace TauCeti.DiagonalizableGroup

open Comodule

variable {R C G : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Let `f : C → R[G]` be a coalgebra map and `E ≤ C` a finitely generated submodule. There is a
finite set `S` of weights such that every `C`-comodule which is projective over `R` and has its
matrix coefficients in `E` has, along `f`, no nonzero vector of weight outside `S`. -/
theorem exists_finset_forall_weightSpace_eq_bot (f : C →ₗc[R] MonoidAlgebra R G)
    {E : Submodule R C} (hE : E.FG) :
    ∃ S : Finset G, ∀ (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R C M]
      [Module.Projective R M], (∀ (φ : Module.Dual R M) (m : M), matrixCoefficient φ m ∈ E) →
        ∀ g ∉ S, weightSpace M f g = ⊥ := by
  classical
  obtain ⟨t, rfl⟩ := hE
  refine ⟨t.biUnion fun c ↦ (f c).coeff.support, fun M _ _ _ _ hM g hg ↦ ?_⟩
  -- The coefficient of `f c` at `g` vanishes for `c ∈ E`.
  have hE : Submodule.span R (t : Set C) ≤ LinearMap.ker (monoidCoeff R G g ∘ₗ f.toLinearMap) :=
    Submodule.span_le.mpr fun c hc ↦ by
      simpa using fun h ↦ hg (Finset.mem_biUnion.mpr ⟨c, hc, Finsupp.mem_support_iff.mpr h⟩)
  refine (Submodule.eq_bot_iff _).mpr fun m hm ↦ ?_
  refine (Module.forall_dual_apply_eq_zero_iff R m).mp fun φ ↦ ?_
  have h' : monoidCoeff R G g (f (matrixCoefficient φ m)) = 0 := hE (hM φ m)
  simpa [map_matrixCoefficient_of_mem_weightSpace f hm φ] using h'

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
