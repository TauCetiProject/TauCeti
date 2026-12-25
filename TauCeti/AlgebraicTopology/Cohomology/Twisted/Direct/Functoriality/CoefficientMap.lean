/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Functoriality
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback

/-!
# Maps of cochains over a map of spaces and a map of coefficients

Let `g : Y ⟶ Y'` be a continuous map, `L` a local coefficient system on `Y'` and `K` one on `Y`. A
morphism `η : g*L ⟶ K` of local systems on `Y` induces a map `C*(Y'; L) ⟶ C*(Y; K)` of cochains
with local coefficients: pull a cochain back along `g` and apply `η` to its values
(`TauCeti.LocalCoefficientSystem.cochainComplexPullbackMap`). For `K = g*L` and `η` the identity
this is `TauCeti.LocalCoefficientSystem.cochainComplexPullback`, for `g` the identity it is
`TauCeti.LocalCoefficientSystem.cochainComplexCoefficientMap`. These maps compose
(`TauCeti.LocalCoefficientSystem.cochainComplexPullbackMap_comp`): carrying `η` along absorbs the
canonical isomorphisms between iterated pullbacks. In the same way a map of pairs `f` and a morphism
`f*L ⟶ K` induce a map of relative cochains (`TopPair.directCochainComplexPullbackMap`).

For a commutative square of spaces, `η` restricts to a morphism between the systems pulled back to
the other side of the square (`TauCeti.LocalCoefficientSystem.pullbackSquareMap`), and the maps of
cochains commute with the restrictions
(`LocalCoefficientSystem.cochainComplexPullback_comp_cochainComplexPullbackMap_pullbackSquareMap`).
The square in question is usually formed by `g` and its restriction to subspaces.

## Main definitions

* `TauCeti.LocalCoefficientSystem.cochainComplexPullbackMap`: the map of cochains over `g` and `η`.
* `TauCeti.LocalCoefficientSystem.pullbackSquareMap`: the restriction of `η` along a square.
* `TopPair.directCochainComplexPullbackMap`: the map of relative cochains.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H.
-/

public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u v w

namespace TopPair

open TauCeti TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {P Q : TopPair.{v}} (f : P ⟶ Q)
  {K : LocalCoefficientSystem.{u, v, max v w} R P.fst}
  {L : LocalCoefficientSystem.{u, v, max v w} R Q.fst}

/-- The map `C*(Y, B; L) ⟶ C*(X, A; K)` of relative cochains with local coefficients induced by a
map of pairs `f : (X, A) ⟶ (Y, B)` and a morphism `η : f*L ⟶ K` of local systems on `X`. -/
def directCochainComplexPullbackMap (η : (pullback (Hom.fst f).hom).obj L ⟶ K) :
    Q.directCochainComplex L ⟶ P.directCochainComplex K :=
  directCochainComplexMap f L ≫ P.directCochainComplexCoefficientMap η

/-- The map of relative cochains over `f` and `η` is `TopPair.directCochainComplexMap` followed by
the change of coefficients along `η`. -/
lemma directCochainComplexPullbackMap_def (η : (pullback (Hom.fst f).hom).obj L ⟶ K) :
    directCochainComplexPullbackMap f η =
      directCochainComplexMap f L ≫ P.directCochainComplexCoefficientMap η :=
  (rfl)

/-- The map of relative cochains is the restriction of the map of cochains of the ambient
spaces. -/
@[reassoc (attr := simp)]
lemma directCochainComplexPullbackMap_comp_directCochainComplexι
    (η : (pullback (Hom.fst f).hom).obj L ⟶ K) :
    directCochainComplexPullbackMap f η ≫ P.directCochainComplexι K =
      Q.directCochainComplexι L ≫ cochainComplexPullbackMap (Hom.fst f) η := by
  simp [directCochainComplexPullbackMap_def, cochainComplexPullbackMap_def]

/-- If pullback of relative cochains along `f` is a quasi-isomorphism and `η` is an isomorphism, the
map of relative cochains over `f` and `η` is a quasi-isomorphism. -/
instance [QuasiIso (directCochainComplexMap f L)] (η : (pullback (Hom.fst f).hom).obj L ⟶ K)
    [IsIso η] : QuasiIso (directCochainComplexPullbackMap f η) := by
  rw [directCochainComplexPullbackMap_def]
  infer_instance


@[simp]
lemma directCochainComplexPullbackMap_id_right :
    directCochainComplexPullbackMap f (𝟙 ((pullback (Hom.fst f).hom).obj L)) =
      directCochainComplexMap f L := by
  apply (cancel_mono (P.directCochainComplexι _)).mp
  simp

@[simp]
lemma directCochainComplexPullbackMap_id_left
    {J : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : K ⟶ J) :
    directCochainComplexPullbackMap (𝟙 P) ((pullbackIdIso P.fst).hom.app K ≫ η) =
      P.directCochainComplexCoefficientMap η := by
  apply (cancel_mono (P.directCochainComplexι _)).mp
  simp only [Functor.id_obj, directCochainComplexPullbackMap_comp_directCochainComplexι,
    directCochainComplexCoefficientMap_comp_directCochainComplexι]
  exact congrArg (P.directCochainComplexι K ≫ ·) (cochainComplexPullbackMap_id_left η)

@[simp]
lemma directCochainComplexPullbackMap_id :
    directCochainComplexPullbackMap (𝟙 P) ((pullbackIdIso P.fst).hom.app K) = 𝟙 _ := by
  have h := directCochainComplexPullbackMap_id_left (P := P) (𝟙 K)
  -- The target of the pullback identification reduces to K.
  erw [Category.comp_id, directCochainComplexCoefficientMap_id] at h
  exact h

@[reassoc]
lemma directCochainComplexPullbackMap_comp {S : TopPair.{v}} (g : Q ⟶ S)
    {M : LocalCoefficientSystem.{u, v, max v w} R S.fst}
    (θ : (pullback (Hom.fst g).hom).obj M ⟶ L) (η : (pullback (Hom.fst f).hom).obj L ⟶ K) :
    directCochainComplexPullbackMap g θ ≫ directCochainComplexPullbackMap f η =
      directCochainComplexPullbackMap (f ≫ g)
        ((pullbackCompIso (Hom.fst f).hom (Hom.fst g).hom).hom.app M ≫
          (pullback (Hom.fst f).hom).map θ ≫ η) := by
  apply (cancel_mono (P.directCochainComplexι _)).mp
  simp [cochainComplexPullbackMap_comp]
  rfl

end TopPair
