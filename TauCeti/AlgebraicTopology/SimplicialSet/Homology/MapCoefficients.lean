/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Simplicial chains and functors of coefficients

For an additive functor `F : C ⥤ D` which preserves coproducts, Mathlib's
`SSet.chainComplexFunctorObjCompMapIso` identifies the image under `F` of the simplicial chains of
`X` with coefficients in `R` with the simplicial chains with coefficients in `F R`, naturally in
`X`. This file describes the inverse of the identification on the summand of a simplex, and shows
that the identification is also natural in `F`.

## Main results

* `SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f`: the inverse of Mathlib's
  identification `F(C(X; R)) ≅ C(X; F(R))` on the summand of a simplex.
* `SSet.chainComplexFunctorObjCompMapIso_naturality`: applying a natural transformation
  `τ : F ⟶ G` to the chains of `X` is the change of coefficients along `τ_R`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A (change of coefficients).
-/

public section

open CategoryTheory Limits Simplicial

universe w v v' u u'

namespace SSet

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]

/-- The inverse of the identification `F(C(X; R)) ≅ C(X; F(R))` of
`SSet.chainComplexFunctorObjCompMapIso`, for a coproduct-preserving functor `F`, sends the summand
`F(R)` of a simplex `x` to the image under `F` of the summand `R` of `x`.  Morphisms out of
`F(Cₙ(X; R))` are therefore determined on these images. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f (X : SSet.{w}) (F : C ⥤ D)
    [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] (R : C) {n : ℕ}
    (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ ((chainComplexFunctorObjCompMapIso F R).inv.app X).f n =
      F.map (X.ιChainComplex x) := by
  rw [← map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f X F, Category.assoc,
    ← HomologicalComplex.comp_f, Iso.hom_inv_id_app, HomologicalComplex.id_f]
  exact Category.comp_id _

/-- **The comparison `F (C(X; R)) ≅ C(X; F R)` of simplicial chains is natural in the functor `F`**:
changing coefficients on simplicial chains commutes with a natural transformation `τ : F ⟶ G`
between additive functors preserving the relevant coproducts. For the functors `M ⊗ -` and a
morphism `M ⟶ M'`, followed by a pairing `M' ⊗ S ⟶ P` of coefficients, this is
`SSet.whiskerRight_comp_chainComplexPairing`. -/
@[reassoc]
lemma chainComplexFunctorObjCompMapIso_naturality (R : C) {F G : C ⥤ D}
    [F.Additive] [G.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
    [∀ T : Type w, PreservesColimitsOfShape (Discrete T) G] (τ : F ⟶ G) (X : SSet.{w}) :
    (chainComplexFunctorObjCompMapIso F R).hom.app X ≫
        ((chainComplexFunctor D).map (τ.app R)).app X =
      (NatTrans.mapHomologicalComplex τ (.down ℕ)).app (X.chainComplex R) ≫
        (chainComplexFunctorObjCompMapIso G R).hom.app X := by
  ext n : 1
  rw [← cancel_epi (((chainComplexFunctorObjCompMapIso F R).inv.app X).f n)]
  ext x
  simp [ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f_assoc X F,
    τ.naturality_assoc]

end SSet
