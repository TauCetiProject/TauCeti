/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Functoriality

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

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {Y Y' Y'' : TopCat.{v}} (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
  {K J : LocalCoefficientSystem.{u, v, w} R Y} {L N : LocalCoefficientSystem.{u, v, w} R Y'}
  {P : LocalCoefficientSystem.{u, v, w} R Y''}

/-- The map `C*(Y'; L) ⟶ C*(Y; K)` of cochains with local coefficients induced by a continuous map
`g : Y ⟶ Y'` and a morphism of local systems `η : g*L ⟶ K`: pull a cochain back along `g` and apply
`η` to its values. -/
def cochainComplexPullbackMap (η : (pullback g.hom).obj L ⟶ K) :
    L.cochainComplex ⟶ K.cochainComplex :=
  cochainComplexPullback g L ≫ cochainComplexCoefficientMap η

/-- The map of cochains over `g` and `η` is pullback along `g` followed by the change of
coefficients along `η`. -/
lemma cochainComplexPullbackMap_def (η : (pullback g.hom).obj L ⟶ K) :
    cochainComplexPullbackMap g η = cochainComplexPullback g L ≫ cochainComplexCoefficientMap η :=
  (rfl)

/-- For the identity of `g*L`, the map of cochains is pullback along `g`. -/
@[simp]
lemma cochainComplexPullbackMap_id_right :
    cochainComplexPullbackMap g (𝟙 ((pullback g.hom).obj L)) = cochainComplexPullback g L := by
  simp [cochainComplexPullbackMap_def]

/-- The value on a simplex `σ` of the image of a cochain `c` is the image under `η` of the value of
`c` on `g ∘ σ`. -/
@[simp↓]
lemma cochainComplexPullbackMap_eval (η : (pullback g.hom).obj L ⟶ K) (n : ℕ)
    (c : L.cochainComplex.X n) (σ : (TopCat.toSSet.obj Y) _⦋n⦌) :
    cochainComplexEval K n σ ((cochainComplexPullbackMap g η).f n c) =
      η.app (initialVertex σ) (cochainComplexEval L n ((TopCat.toSSet.map g).app _ σ) c) := by
  rw [cochainComplexPullbackMap_def, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    cochainComplexCoefficientMap_eval, cochainComplexPullback_eval]

/-- Over the identity of `Y`, the map of cochains is the change of coefficients. -/
@[simp]
lemma cochainComplexPullbackMap_id_left (η : K ⟶ J) :
    cochainComplexPullbackMap (𝟙 Y) ((pullbackIdIso Y).hom.app K ≫ η) =
      cochainComplexCoefficientMap η := by
  rw [cochainComplexPullbackMap_def, cochainComplexPullback_id, ← cochainComplexCoefficientMap_comp,
    Iso.inv_hom_id_app_assoc]

/-- Over the identity of `Y` and the canonical identification of `K` with its pullback, the map of
cochains is the identity. -/
@[simp]
lemma cochainComplexPullbackMap_id :
    cochainComplexPullbackMap (𝟙 Y) ((pullbackIdIso Y).hom.app K) = 𝟙 _ := by
  simpa using cochainComplexPullbackMap_id_left (𝟙 K)

/-- The composite of the maps of cochains over `g'` and `g` is the map over `g ≫ g'` and the
composite of the maps of coefficients. -/
@[reassoc]
lemma cochainComplexPullbackMap_comp (η' : (pullback g'.hom).obj P ⟶ L)
    (η : (pullback g.hom).obj L ⟶ K) :
    cochainComplexPullbackMap g' η' ≫ cochainComplexPullbackMap g η =
      cochainComplexPullbackMap (g ≫ g')
        ((pullbackCompIso g.hom g'.hom).hom.app P ≫ (pullback g.hom).map η' ≫ η) := by
  simp only [cochainComplexPullbackMap_def, Category.assoc, cochainComplexCoefficientMap_comp,
    cochainComplexPullback_coefficient_naturality_assoc, cochainComplexPullback_comp_assoc]

/-- The map of cochains over `g` and `η` followed by the change of coefficients along `θ` is the map
over `g` and `η ≫ θ`. -/
@[reassoc]
lemma cochainComplexPullbackMap_comp_cochainComplexCoefficientMap (η : (pullback g.hom).obj L ⟶ K)
    (θ : K ⟶ J) :
    cochainComplexPullbackMap g η ≫ cochainComplexCoefficientMap θ =
      cochainComplexPullbackMap g (η ≫ θ) := by
  simp only [cochainComplexPullbackMap_def, Category.assoc, cochainComplexCoefficientMap_comp]

/-- The change of coefficients along `θ` followed by the map of cochains over `g` and `η` is the map
over `g` and the composite of `g*θ` with `η`. -/
@[reassoc]
lemma cochainComplexCoefficientMap_comp_cochainComplexPullbackMap (θ : N ⟶ L)
    (η : (pullback g.hom).obj L ⟶ K) :
    cochainComplexCoefficientMap θ ≫ cochainComplexPullbackMap g η =
      cochainComplexPullbackMap g ((pullback g.hom).map θ ≫ η) := by
  simp only [cochainComplexPullbackMap_def, cochainComplexCoefficientMap_comp,
    cochainComplexPullback_coefficient_naturality_assoc]

/-- **Naturality in the coefficients.** The maps of cochains over `g` commute with the changes of
coefficients along `θ` on `Y'` and `θ'` on `Y` when the morphisms of local systems on `Y` do. -/
@[reassoc]
lemma cochainComplexPullbackMap_naturality {θ : N ⟶ L} {θ' : J ⟶ K}
    {η : (pullback g.hom).obj L ⟶ K} {ζ : (pullback g.hom).obj N ⟶ J}
    (h : (pullback g.hom).map θ ≫ η = ζ ≫ θ') :
    cochainComplexCoefficientMap θ ≫ cochainComplexPullbackMap g η =
      cochainComplexPullbackMap g ζ ≫ cochainComplexCoefficientMap θ' := by
  rw [cochainComplexCoefficientMap_comp_cochainComplexPullbackMap,
    cochainComplexPullbackMap_comp_cochainComplexCoefficientMap, h]

variable {g} in
/-- Equal maps of spaces induce the same map of cochains, after the identification of the pulled
back systems. -/
lemma cochainComplexPullbackMap_eqToHom_comp {f : Y ⟶ Y'} (h : f = g)
    (η : (pullback g.hom).obj L ⟶ K) :
    cochainComplexPullbackMap f (eqToHom (congrArg (fun h ↦ (pullback h.hom).obj L) h) ≫ η) =
      cochainComplexPullbackMap g η := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- If pullback along `g` is a quasi-isomorphism and `η` is an isomorphism, the map of cochains over
`g` and `η` is a quasi-isomorphism. -/
instance [QuasiIso (cochainComplexPullback g L)] (η : (pullback g.hom).obj L ⟶ K) [IsIso η] :
    QuasiIso (cochainComplexPullbackMap g η) := by
  rw [cochainComplexPullbackMap_def]
  infer_instance

section Square

variable {g} {A A' : TopCat.{v}} {i : A ⟶ Y} {i' : A' ⟶ Y'} {r : A ⟶ A'}

/-- For a commutative square `r ≫ i' = i ≫ g` of spaces, a map of coefficients `η : g*L ⟶ K`
restricts to a map `r*(i'*L) ⟶ i*K` of the pulled back systems. -/
def pullbackSquareMap (w : r ≫ i' = i ≫ g) (η : (pullback g.hom).obj L ⟶ K) :
    (pullback r.hom).obj ((pullback i'.hom).obj L) ⟶ (pullback i.hom).obj K :=
  eqToHom ((pullback_obj_comp r.hom i'.hom L).symm.trans
      (congrArg (fun h : A ⟶ Y' ↦ (pullback h.hom).obj L) w)) ≫
    (pullbackCompIso i.hom g.hom).hom.app L ≫ (pullback i.hom).map η

/-- The restriction of `η` along a square is its pullback along `i`, after the identification of the
two iterated pullbacks of `L` given by the square. -/
lemma pullbackSquareMap_def (w : r ≫ i' = i ≫ g) (η : (pullback g.hom).obj L ⟶ K) :
    pullbackSquareMap w η =
      eqToHom ((pullback_obj_comp r.hom i'.hom L).symm.trans
          (congrArg (fun h : A ⟶ Y' ↦ (pullback h.hom).obj L) w)) ≫
        (pullbackCompIso i.hom g.hom).hom.app L ≫ (pullback i.hom).map η :=
  (rfl)

/-- The restriction of an isomorphism `g*L ⟶ K` along a square is an isomorphism. -/
instance (w : r ≫ i' = i ≫ g) (η : (pullback g.hom).obj L ⟶ K) [IsIso η] :
    IsIso (pullbackSquareMap w η) := by
  rw [pullbackSquareMap]
  infer_instance

/-- **Naturality in commutative squares.** For a commutative square `r ≫ i' = i ≫ g` of spaces,
restricting along `i'` and mapping over `r` is mapping over `g` and restricting along `i`. -/
@[reassoc]
lemma cochainComplexPullback_comp_cochainComplexPullbackMap_pullbackSquareMap (w : r ≫ i' = i ≫ g)
    (η : (pullback g.hom).obj L ⟶ K) :
    cochainComplexPullback i' L ≫ cochainComplexPullbackMap r (pullbackSquareMap w η) =
      cochainComplexPullbackMap g η ≫ cochainComplexPullback i K := by
  have h := cochainComplexPullback_comp_eqToHom w L
    ((pullback_obj_comp r.hom i'.hom L).symm.trans
      (congrArg (fun h : A ⟶ Y' ↦ (pullback h.hom).obj L) w))
  rw [cochainComplexPullbackMap_def, cochainComplexPullbackMap_def, pullbackSquareMap,
    cochainComplexCoefficientMap_comp, reassoc_of% h, cochainComplexCoefficientMap_comp,
    cochainComplexPullback_comp_assoc, Category.assoc,
    cochainComplexPullback_coefficient_naturality]

end Square

end TauCeti.LocalCoefficientSystem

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

end TopPair
