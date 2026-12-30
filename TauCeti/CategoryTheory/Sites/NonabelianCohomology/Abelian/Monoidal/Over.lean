/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Monoidal.Restriction
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over

import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Pullbacks of torsors on slice sites are braided monoidal functors

For a sheaf of groups `G` on a site `(C, J)` with commutative groups of sections and `a : V ⟶ U`,
the pullback `Torsor.overMapPullback a` of the pseudofunctor of torsors
`CategoryTheory.Sheaf.torsorPseudofunctor G` is by definition the restriction of torsors along
`Over.map a`, so it is a braided monoidal functor for the contracted product, and the isomorphisms
`Torsor.overMapPullbackId` and `Torsor.overMapPullbackCompSymm` of the pseudofunctor are monoidal.
This is what makes the contracted product of torsors compatible with the pullbacks of the stack of
torsors, as needed for the action of a torsor on the stack of torsors by contracted product.

## Main declarations

* The instance `Functor.Braided (Torsor.overMapPullback a)`, with `Torsor.overMapPullback_μ`,
  `Torsor.overMapPullback_ε`, `Torsor.overMapPullback_δ` and `Torsor.overMapPullback_η`.
* The instances `NatTrans.IsMonoidal (Torsor.overMapPullbackId G U).hom` and
  `NatTrans.IsMonoidal (Torsor.overMapPullbackCompSymm G a b ab h).hom`.

## References

* L. Breen, *On the classification of 2-gerbes and 2-stacks*, Astérisque 225 (1994),
  Proposition 2.14, and M. Groechenig, D. Wyss and P. Ziegler, *Mirror symmetry for moduli of
  Higgs bundles via p-adic integration*, Invent. Math. 221 (2020), §2.2.1, where torsors under an
  abelian band act by contracted product, compatibly with restriction.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} [∀ U, IsMulCommutative (G.obj.obj U)] {U V W : C}
  [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)]
  [HasWeakSheafify (J.over V) (Type w)] [(J.over V).WEqualsLocallyBijective (Type w)]
  [HasWeakSheafify (J.over W) (Type w)] [(J.over W).WEqualsLocallyBijective (Type w)]

/-- The pullback of torsors along `a : V ⟶ U` is a braided monoidal functor for the contracted
product: it is the restriction of torsors along `Over.map a`. -/
instance (a : V ⟶ U) : (overMapPullback (G := G) a).Braided :=
  inferInstanceAs (restrictFunctor (J.over V) (Over.map a) (G.over U)).Braided

/-- The tensorator of the pullback of torsors along `a` is the inverse of `Torsor.restrictMulIso`
for `Over.map a`. -/
@[simp]
lemma overMapPullback_μ (a : V ⟶ U) (P Q : Torsor (G.over U)) :
    Functor.LaxMonoidal.μ (overMapPullback a) P Q =
      (restrictMulIso (J.over V) (Over.map a) P Q).inv :=
  (rfl)

/-- The unit morphism of the pullback of torsors along `a` is the inverse of
`Torsor.restrictTrivialIso` for `Over.map a`. -/
@[simp]
lemma overMapPullback_ε (a : V ⟶ U) :
    Functor.LaxMonoidal.ε (overMapPullback (G := G) a) =
      (restrictTrivialIso (J.over V) (Over.map a) (G.over U)).inv :=
  (rfl)

/-- The inverse of the tensorator of the pullback of torsors along `a` is
`Torsor.restrictMulIso` for `Over.map a`. -/
@[simp]
lemma overMapPullback_δ (a : V ⟶ U) (P Q : Torsor (G.over U)) :
    Functor.OplaxMonoidal.δ (overMapPullback a) P Q =
      (restrictMulIso (J.over V) (Over.map a) P Q).hom :=
  (rfl)

/-- The inverse of the unit morphism of the pullback of torsors along `a` is
`Torsor.restrictTrivialIso` for `Over.map a`. -/
@[simp]
lemma overMapPullback_η (a : V ⟶ U) :
    Functor.OplaxMonoidal.η (overMapPullback (G := G) a) =
      (restrictTrivialIso (J.over V) (Over.map a) (G.over U)).hom :=
  (rfl)

-- In the coherence proofs, evaluate compositions before rewriting the structure maps: their
-- sources and targets are only definitionally the corresponding contracted or trivial torsors.
-- Compatibility with the units follows from compatibility with the tensorators, by
-- `NatTrans.IsMonoidal.of_tensor`.
variable (G) in
/-- The identification of the pullback of torsors along an identity with the identity functor is
monoidal. -/
instance : NatTrans.IsMonoidal (overMapPullbackId G U).hom :=
  .of_tensor _ fun P Q ↦ mul_hom_ext fun X p q ↦ by
    simp only [comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, Functor.LaxMonoidal.id_μ, tensorHom_eq_mulMap,
      id_hom, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, types_id_apply]
    simp only [overMapPullback_μ]
    -- Both sides restrict [p, q] along Over.mapId.
    erw [restrictMulIso_inv_hom_hom_app_mulMk,
      overMapPullbackId_hom_app_hom_hom_app, map_mulMk, mulMap_hom_app_mulMk,
      overMapPullbackId_hom_app_hom_hom_app, overMapPullbackId_hom_app_hom_hom_app]

variable (G) in
/-- The identification of the pullback of torsors along a composite with the composite of the
pullbacks is monoidal. -/
instance (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab) :
    NatTrans.IsMonoidal (overMapPullbackCompSymm G a b ab h).hom :=
  .of_tensor _ fun P Q ↦ mul_hom_ext fun X p q ↦ by
    simp only [comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, Functor.LaxMonoidal.comp_μ, tensorHom_eq_mulMap]
    simp only [overMapPullback_μ]
    -- Both sides restrict [p, q] along the identification of the composite and iterated images.
    erw [restrictMulIso_inv_hom_hom_app_mulMk, mulMap_hom_app_mulMk,
      restrictMulIso_inv_hom_hom_app_mulMk, overMapPullbackCompSymm_hom_app_hom_hom_app,
      map_mulMk, restrictMap_hom_hom_app, restrictMulIso_inv_hom_hom_app_mulMk,
      overMapPullbackCompSymm_hom_app_hom_hom_app, overMapPullbackCompSymm_hom_app_hom_hom_app]

end CategoryTheory.Sheaf.Torsor
