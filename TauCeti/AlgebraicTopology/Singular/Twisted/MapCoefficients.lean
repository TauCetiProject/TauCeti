/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.Functoriality

/-!
# Changing the category of coefficients of twisted singular homology

Let `F : ModuleCat R ⥤ ModuleCat S` be an additive functor which preserves coproducts, and let `L`
be a local coefficient system of `R`-modules on a space `X`. Then `L ⋙ F` is a local coefficient
system of `S`-modules. In each degree the twisted chains `C(X; L)` are the coproduct, over the
singular simplices `σ`, of the fibres of `L` at the initial vertices, so applying `F` to them gives
the chains twisted by `L ⋙ F`. This identifies the chain complexes
(`CategoryTheory.Functor.mapTwistedChainComplexIso`):

`F (C(X; L)) ≅ C(X; L ⋙ F)`.

The identification is pinned on generators: it sends `F` applied to the summand of a simplex `σ`
to the summand of the same simplex `σ`
(`CategoryTheory.Functor.map_ιTwistedChainComplex_mapTwistedChainComplexIso_hom_f`). It is natural
in the coefficient system and in the space. When `F` also preserves cokernels it identifies the
relative chains `F (C(X, A; L)) ≅ C(X, A; L ⋙ F)` of a pair
(`CategoryTheory.Functor.mapPairTwistedChainComplexIso`), compatibly with the quotient maps and
with maps of pairs. When `F` preserves homology, for instance when it is an exact functor, it
follows that `F` commutes with twisted homology, absolute and relative
(`CategoryTheory.Functor.mapTwistedHomologyIso`,
`CategoryTheory.Functor.mapPairTwistedHomologyIso`):

`F (Hₙ(X; L)) ≅ Hₙ(X; L ⋙ F)`, `F (Hₙ(X, A; L)) ≅ Hₙ(X, A; L ⋙ F)`.

The main example is restriction of scalars `ModuleCat.restrictScalars f` along a ring homomorphism
`f : S →+* R`, which satisfies all these hypotheses: it preserves all colimits
(`ModuleCat.preservesColimitsOfShape_restrictScalars`) and it is exact (Mathlib's
`Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact`). Since
it does not change the underlying abelian groups, the chain comparison sends a simplex with a
coefficient to the same simplex with the same coefficient. Along `ℤ →+* R` this identifies the
twisted homology of an `R`-module system, regarded as an abelian group, with the twisted homology
of its underlying system of abelian groups, which is where integral chains can be multiplied by
coefficients. This is the twisted form of the comparison for constant coefficients,
`CategoryTheory.Functor.singularHomologyFunctorObjCompIso`.

## Main declarations

* `CategoryTheory.Functor.mapTwistedChainComplexIso`: `F (C(X; L)) ≅ C(X; L ⋙ F)`.
* `CategoryTheory.Functor.mapPairTwistedChainComplexIso`: `F (C(X, A; L)) ≅ C(X, A; L ⋙ F)`.
* `CategoryTheory.Functor.mapTwistedHomologyIso`: `F (Hₙ(X; L)) ≅ Hₙ(X; L ⋙ F)`.
* `CategoryTheory.Functor.mapPairTwistedHomologyIso`: `F (Hₙ(X, A; L)) ≅ Hₙ(X, A; L ⋙ F)`.
* `CategoryTheory.Functor.mapTwistedChainComplexIso_restrictScalars_hom_f_apply`: for restriction
  of scalars, the chain comparison keeps the simplex and the coefficient.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H (local coefficients) and Section 3.A (change of
  coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.LocalCoefficientSystem
open scoped Simplicial

universe u u' v w w'

namespace CategoryTheory.Functor

variable {R : Type u} {S : Type u'} [Ring R] [Ring S]
  (F : ModuleCat.{max v w} R ⥤ ModuleCat.{max v w} S)
  [∀ T : Type v, PreservesColimitsOfShape (Discrete T) F]

section Absolute

variable {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- `F` applied to a degree of the twisted chain complex is the coproduct of the images of the
simplex fibres. -/
private def isColimitMapCoconeTwistedChainComplexXCofan (k : ℕ) :
    IsColimit (F.mapCocone (twistedChainComplexXCofan L k)) :=
  isColimitOfPreserves F (isColimitTwistedChainComplexXCofan L k)

variable {F L} in
/-- Two maps out of `F` applied to a degree of the twisted chain complex agree as soon as they
agree on `F` applied to every simplex summand. -/
lemma map_twistedChainComplexX_hom_ext {k : ℕ} {A : ModuleCat.{max v w} S}
    {f g : F.obj ((twistedChainComplex L).X k) ⟶ A}
    (h : ∀ σ, F.map (ιTwistedChainComplex L k σ) ≫ f = F.map (ιTwistedChainComplex L k σ) ≫ g) :
    f = g :=
  (isColimitMapCoconeTwistedChainComplexXCofan F L k).hom_ext fun ⟨σ⟩ ↦ h σ

/-- The degree-`k` comparison `F (Cₖ(X; L)) ⟶ Cₖ(X; L ⋙ F)`, which sends `F` applied to the summand
of a simplex to the summand of the same simplex. -/
private def mapTwistedChainComplexXHom (k : ℕ) :
    F.obj ((twistedChainComplex L).X k) ⟶ (twistedChainComplex (L ⋙ F)).X k :=
  (isColimitMapCoconeTwistedChainComplexXCofan F L k).desc
    { pt := _
      ι := Discrete.natTrans fun σ ↦ ιTwistedChainComplex (L ⋙ F) k σ.as }

@[reassoc]
private lemma map_ιTwistedChainComplex_mapTwistedChainComplexXHom (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    F.map (ιTwistedChainComplex L k σ) ≫ mapTwistedChainComplexXHom F L k =
      ιTwistedChainComplex (L ⋙ F) k σ :=
  (isColimitMapCoconeTwistedChainComplexXCofan F L k).fac _ ⟨σ⟩

/-- The degree-`k` comparison `F (Cₖ(X; L)) ≅ Cₖ(X; L ⋙ F)`. -/
private def mapTwistedChainComplexXIso (k : ℕ) :
    F.obj ((twistedChainComplex L).X k) ≅ (twistedChainComplex (L ⋙ F)).X k where
  hom := mapTwistedChainComplexXHom F L k
  inv := twistedChainComplexDesc (L ⋙ F) fun σ ↦ F.map (ιTwistedChainComplex L k σ)
  hom_inv_id := map_twistedChainComplexX_hom_ext fun σ ↦ by
    rw [map_ιTwistedChainComplex_mapTwistedChainComplexXHom_assoc,
      ιTwistedChainComplex_twistedChainComplexDesc, Category.comp_id]
  inv_hom_id := twistedChainComplex_hom_ext (L ⋙ F) fun σ ↦ by
    rw [ιTwistedChainComplex_twistedChainComplexDesc_assoc,
      map_ιTwistedChainComplex_mapTwistedChainComplexXHom, Category.comp_id]

variable [F.Additive]

/-- **Twisted chains commute with a coproduct-preserving functor of coefficients**: for an additive
functor `F : ModuleCat R ⥤ ModuleCat S` preserving coproducts, the chain complex twisted by `L ⋙ F`
is the image under `F` of the chain complex twisted by `L`. It sends `F` applied to the summand of
a simplex to the summand of the same simplex
(`CategoryTheory.Functor.map_ιTwistedChainComplex_mapTwistedChainComplexIso_hom_f`). -/
def mapTwistedChainComplexIso :
    (F.mapHomologicalComplex _).obj (twistedChainComplex L) ≅ twistedChainComplex (L ⋙ F) :=
  HomologicalComplex.Hom.isoOfComponents (mapTwistedChainComplexXIso F L) <| by
    rintro _ k rfl
    refine map_twistedChainComplexX_hom_ext fun σ ↦ ?_
    simp only [mapHomologicalComplex_obj_d, mapTwistedChainComplexXIso,
      map_ιTwistedChainComplex_mapTwistedChainComplexXHom_assoc, ιTwistedChainComplex_d,
      ← F.map_comp_assoc, F.map_sum, F.map_zsmul, Preadditive.sum_comp, Preadditive.zsmul_comp]
    simp only [F.map_comp, Category.assoc, map_ιTwistedChainComplex_mapTwistedChainComplexXHom,
      Functor.comp_map]

/-- The comparison `F (C(X; L)) ≅ C(X; L ⋙ F)` sends `F` applied to the summand of a simplex `σ`
to the summand of `σ`. -/
@[reassoc (attr := simp)]
lemma map_ιTwistedChainComplex_mapTwistedChainComplexIso_hom_f (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    F.map (ιTwistedChainComplex L k σ) ≫ (F.mapTwistedChainComplexIso L).hom.f k =
      ιTwistedChainComplex (L ⋙ F) k σ :=
  map_ιTwistedChainComplex_mapTwistedChainComplexXHom F L k σ

/-- The inverse comparison `C(X; L ⋙ F) ≅ F (C(X; L))` sends the summand of a simplex `σ` to `F`
applied to the summand of `σ`. -/
@[reassoc (attr := simp)]
lemma ιTwistedChainComplex_mapTwistedChainComplexIso_inv_f (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ιTwistedChainComplex (L ⋙ F) k σ ≫ (F.mapTwistedChainComplexIso L).inv.f k =
      F.map (ιTwistedChainComplex L k σ) :=
  ιTwistedChainComplex_twistedChainComplexDesc _ _ σ

variable {L} in
/-- The comparison `F (C(X; L)) ≅ C(X; L ⋙ F)` is natural in the coefficient system. -/
@[reassoc]
lemma mapTwistedChainComplexIso_hom_naturality
    {K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K) :
    (F.mapHomologicalComplex _).map (twistedChainComplexCoefficientMap η) ≫
        (F.mapTwistedChainComplexIso K).hom =
      (F.mapTwistedChainComplexIso L).hom ≫
        twistedChainComplexCoefficientMap (whiskerRight η F) := by
  ext k : 1
  refine map_twistedChainComplexX_hom_ext fun σ ↦ ?_
  simp only [HomologicalComplex.comp_f, mapHomologicalComplex_map_f, ← F.map_comp_assoc,
    ιTwistedChainComplex_twistedChainComplexCoefficientMap_f, F.map_comp, Category.assoc,
    map_ιTwistedChainComplex_mapTwistedChainComplexIso_hom_f,
    map_ιTwistedChainComplex_mapTwistedChainComplexIso_hom_f_assoc, whiskerRight_app]

variable {Y : TopCat.{v}} (f : X ⟶ Y) (L : LocalCoefficientSystem.{u, v, max v w} R Y)

/-- The comparison `F (C(X; L)) ≅ C(X; L ⋙ F)` is natural in the space: it intertwines `F` applied
to the map of twisted chains induced by `f : X ⟶ Y` with the map induced by `f` on the chains
twisted by `L ⋙ F`. -/
@[reassoc]
lemma mapTwistedChainComplexIso_hom_space_naturality :
    (F.mapHomologicalComplex _).map (twistedChainComplexMap f L) ≫
        (F.mapTwistedChainComplexIso L).hom =
      (F.mapTwistedChainComplexIso ((LocalCoefficientSystem.pullback f.hom).obj L)).hom ≫
        twistedChainComplexMap f (L ⋙ F) := by
  ext k : 1
  refine map_twistedChainComplexX_hom_ext fun σ ↦ ?_
  -- The two pullback systems `f^* (L ⋙ F)` and `f^* L ⋙ F` agree only up to unfolding, so the
  -- right side is computed separately, with the summand of `σ` for the system `f^* L ⋙ F`.
  have h : F.map (ιTwistedChainComplex ((LocalCoefficientSystem.pullback f.hom).obj L) k σ) ≫
      ((F.mapTwistedChainComplexIso ((LocalCoefficientSystem.pullback f.hom).obj L)).hom ≫
        twistedChainComplexMap f (L ⋙ F)).f k =
      ιTwistedChainComplex (L ⋙ F) k ((TopCat.toSSet.map f).app _ σ) := by
    refine (congrArg (F.map _ ≫ ·) (HomologicalComplex.comp_f _ _ k)).trans ?_
    refine (map_ιTwistedChainComplex_mapTwistedChainComplexIso_hom_f_assoc F _ k σ _).trans ?_
    exact ιTwistedChainComplex_twistedChainComplexMap_f f (L ⋙ F) k σ
  rw [h, HomologicalComplex.comp_f, mapHomologicalComplex_map_f, ← F.map_comp_assoc,
    ιTwistedChainComplex_twistedChainComplexMap_f]
  exact map_ιTwistedChainComplex_mapTwistedChainComplexIso_hom_f F L k _

end Absolute

section RestrictScalars

variable {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R X) (f : S →+* R)

/-- For restriction of scalars `G = ModuleCat.restrictScalars f` along a ring homomorphism `f`, the
comparison `G (C(X; L)) ≅ C(X; L ⋙ G)` sends a simplex with a coefficient to the same simplex with
the same coefficient. -/
lemma mapTwistedChainComplexIso_restrictScalars_hom_f_apply (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) (b : L.obj (initialVertex σ)) :
    ((ModuleCat.restrictScalars.{max v w} f).mapTwistedChainComplexIso L).hom.f k
        (ιTwistedChainComplex L k σ b) =
      ιTwistedChainComplex (L ⋙ ModuleCat.restrictScalars.{max v w} f) k σ b :=
  ConcreteCategory.congr_hom
    (map_ιTwistedChainComplex_mapTwistedChainComplexIso_hom_f (ModuleCat.restrictScalars f) L k σ)
    b

/-- For restriction of scalars `G = ModuleCat.restrictScalars f` along a ring homomorphism `f`, the
inverse comparison `C(X; L ⋙ G) ≅ G (C(X; L))` sends a simplex with a coefficient to the same
simplex with the same coefficient. -/
lemma mapTwistedChainComplexIso_restrictScalars_inv_f_apply (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) (b : L.obj (initialVertex σ)) :
    ((ModuleCat.restrictScalars.{max v w} f).mapTwistedChainComplexIso L).inv.f k
        (ιTwistedChainComplex (L ⋙ ModuleCat.restrictScalars.{max v w} f) k σ b) =
      ιTwistedChainComplex L k σ b :=
  ConcreteCategory.congr_hom
    (ιTwistedChainComplex_mapTwistedChainComplexIso_inv_f (ModuleCat.restrictScalars f) L k σ) b

end RestrictScalars

section AbsoluteHomology

variable [F.Additive] [F.PreservesHomology] {X : TopCat.{v}}
  (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- A square of chain complexes relating `G` applied to `φ` with `ψ` through isomorphisms
`e`, `e'` gives the corresponding square on homology, through the comparison of the image of the
homology with the homology of the image complex. -/
private lemma map_homologyMap_comp_comp_homologyMap
    (G : ModuleCat.{w'} R ⥤ ModuleCat.{w'} S) [G.Additive] [G.PreservesHomology]
    {K K' : ChainComplex (ModuleCat.{w'} R) ℕ} {M M' : ChainComplex (ModuleCat.{w'} S) ℕ}
    (φ : K ⟶ K') (ψ : M ⟶ M') (e : (G.mapHomologicalComplex _).obj K ≅ M)
    (e' : (G.mapHomologicalComplex _).obj K' ≅ M')
    (h : (G.mapHomologicalComplex _).map φ ≫ e'.hom = e.hom ≫ ψ) (n : ℕ) :
    G.map (HomologicalComplex.homologyMap φ n) ≫
        (G.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.app K' ≫
          HomologicalComplex.homologyMap e'.hom n =
      ((G.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.app K ≫
          HomologicalComplex.homologyMap e.hom n) ≫ HomologicalComplex.homologyMap ψ n := by
  have hn := (G.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.naturality φ
  dsimp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at hn
  rw [reassoc_of% hn, ← HomologicalComplex.homologyMap_comp, h,
    HomologicalComplex.homologyMap_comp, Category.assoc]

/-- **Twisted homology commutes with an exact coproduct-preserving functor of coefficients**: for an
additive functor `F : ModuleCat R ⥤ ModuleCat S` preserving coproducts and homology,
`F (Hₙ(X; L)) ≅ Hₙ(X; L ⋙ F)`. It is the comparison of the image of the homology with the homology
of the image complex, followed by the map induced by `F (C(X; L)) ≅ C(X; L ⋙ F)`. -/
def mapTwistedHomologyIso (n : ℕ) :
    F.obj (twistedHomology L n) ≅ twistedHomology (L ⋙ F) n :=
  ((F.mapHomologicalComplexCompHomologyFunctorIso _ n).app (twistedChainComplex L)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (F.mapTwistedChainComplexIso L)

/-- The comparison `F (Hₙ(X; L)) ≅ Hₙ(X; L ⋙ F)` is the comparison of the image of the homology
with the homology of the image complex, followed by the map induced by the chain comparison. -/
lemma mapTwistedHomologyIso_hom (n : ℕ) :
    (F.mapTwistedHomologyIso L n).hom =
      (F.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.app (twistedChainComplex L) ≫
        HomologicalComplex.homologyMap (F.mapTwistedChainComplexIso L).hom n :=
  (rfl)

variable {L} in
/-- The comparison `F (Hₙ(X; L)) ≅ Hₙ(X; L ⋙ F)` is natural in the coefficient system. -/
@[reassoc]
lemma mapTwistedHomologyIso_hom_naturality
    {K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K) (n : ℕ) :
    F.map (twistedHomologyCoefficientMap η n) ≫ (F.mapTwistedHomologyIso K n).hom =
      (F.mapTwistedHomologyIso L n).hom ≫ twistedHomologyCoefficientMap (whiskerRight η F) n := by
  rw [mapTwistedHomologyIso_hom, mapTwistedHomologyIso_hom]
  exact map_homologyMap_comp_comp_homologyMap F _ _ _ _
    (mapTwistedChainComplexIso_hom_naturality F η) n

variable {Y : TopCat.{v}} (f : X ⟶ Y) (L : LocalCoefficientSystem.{u, v, max v w} R Y)

/-- The comparison `F (Hₙ(X; L)) ≅ Hₙ(X; L ⋙ F)` is natural in the space. -/
@[reassoc]
lemma mapTwistedHomologyIso_hom_space_naturality (n : ℕ) :
    F.map (twistedHomologyMap f L n) ≫ (F.mapTwistedHomologyIso L n).hom =
      (F.mapTwistedHomologyIso ((LocalCoefficientSystem.pullback f.hom).obj L) n).hom ≫
        twistedHomologyMap f (L ⋙ F) n := by
  rw [mapTwistedHomologyIso_hom, mapTwistedHomologyIso_hom]
  exact map_homologyMap_comp_comp_homologyMap F _ _ _ _
    (mapTwistedChainComplexIso_hom_space_naturality F f L) n

end AbsoluteHomology

section Relative

variable [F.Additive] (P : TopPair.{v}) (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)

/-- `F` applied to the inclusion of the chains of the subspace, followed by the absolute comparison
and the quotient map of the pair for `L ⋙ F`, vanishes. -/
private lemma map_twistedChainComplexMap_comp_mapTwistedChainComplexIso_hom_comp_π :
    (F.mapHomologicalComplex _).map (twistedChainComplexMap P.map L) ≫
        (F.mapTwistedChainComplexIso L).hom ≫ P.twistedChainComplexπ (L ⋙ F) = 0 :=
  -- The subspace systems `P^* (L ⋙ F)` and `P^* L ⋙ F` agree only up to unfolding.
  (mapTwistedChainComplexIso_hom_space_naturality_assoc F P.map L _).trans
    ((congrArg (_ ≫ ·) (P.twistedChainComplexMap_comp_twistedChainComplexπ (L ⋙ F))).trans
      comp_zero)

/-- The inclusion of the chains of the subspace for `L ⋙ F`, followed by the inverse absolute
comparison and `F` applied to the quotient map of the pair, vanishes. -/
private lemma twistedChainComplexMap_comp_mapTwistedChainComplexIso_inv_comp_map_π :
    twistedChainComplexMap P.map (L ⋙ F) ≫ (F.mapTwistedChainComplexIso L).inv ≫
        (F.mapHomologicalComplex _).map (P.twistedChainComplexπ L) = 0 := by
  have h : twistedChainComplexMap P.map (L ⋙ F) ≫ (F.mapTwistedChainComplexIso L).inv =
      (F.mapTwistedChainComplexIso ((LocalCoefficientSystem.pullback P.map.hom).obj L)).inv ≫
        (F.mapHomologicalComplex _).map (twistedChainComplexMap P.map L) :=
    (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).2 (mapTwistedChainComplexIso_hom_space_naturality F P.map L).symm))
  rw [← Category.assoc, h]
  -- The subspace systems `P^* (L ⋙ F)` and `P^* L ⋙ F` agree only up to unfolding, so the
  -- reassociation is done as a term.
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (((F.mapHomologicalComplex _).map_comp _ _).symm.trans
      ((congrArg (F.mapHomologicalComplex _).map
        (P.twistedChainComplexMap_comp_twistedChainComplexπ L)).trans
        ((F.mapHomologicalComplex _).map_zero _ _)))).trans comp_zero)

variable [PreservesColimitsOfShape WalkingParallelPair F]

/-- `F` applied to the relative twisted chains of a pair is the cokernel of `F` applied to the
inclusion of the chains of the subspace. -/
private def isColimitMapCokernelCoforkTwistedChainComplexπ :
    IsColimit (CokernelCofork.ofπ ((F.mapHomologicalComplex _).map (P.twistedChainComplexπ L))
      (by rw [← Functor.map_comp, P.twistedChainComplexMap_comp_twistedChainComplexπ,
        Functor.map_zero])) :=
  CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkTwistedChainComplexπ L)
    (F.mapHomologicalComplex _)

/-- The comparison `F (C(X, A; L)) ⟶ C(X, A; L ⋙ F)` induced by the absolute comparison. -/
private def mapPairTwistedChainComplexHom :
    (F.mapHomologicalComplex _).obj (P.twistedChainComplex L) ⟶ P.twistedChainComplex (L ⋙ F) :=
  Cofork.IsColimit.desc (isColimitMapCokernelCoforkTwistedChainComplexπ F P L)
    ((F.mapTwistedChainComplexIso L).hom ≫ P.twistedChainComplexπ (L ⋙ F))
    ((map_twistedChainComplexMap_comp_mapTwistedChainComplexIso_hom_comp_π F P L).trans
      zero_comp.symm)

@[reassoc]
private lemma map_twistedChainComplexπ_comp_mapPairTwistedChainComplexHom :
    (F.mapHomologicalComplex _).map (P.twistedChainComplexπ L) ≫
        mapPairTwistedChainComplexHom F P L =
      (F.mapTwistedChainComplexIso L).hom ≫ P.twistedChainComplexπ (L ⋙ F) :=
  Cofork.IsColimit.π_desc' (isColimitMapCokernelCoforkTwistedChainComplexπ F P L) _ _

/-- **Relative twisted chains commute with a functor of coefficients preserving coproducts and
cokernels**: for a pair `(X, A)`, `F (C(X, A; L)) ≅ C(X, A; L ⋙ F)`. It is induced by the absolute
comparison `CategoryTheory.Functor.mapTwistedChainComplexIso` through the quotient maps
(`CategoryTheory.Functor.map_twistedChainComplexπ_comp_mapPairTwistedChainComplexIso_hom`). -/
def mapPairTwistedChainComplexIso :
    (F.mapHomologicalComplex _).obj (P.twistedChainComplex L) ≅ P.twistedChainComplex (L ⋙ F) where
  hom := mapPairTwistedChainComplexHom F P L
  inv := P.twistedChainComplexDesc (L ⋙ F)
    ((F.mapTwistedChainComplexIso L).inv ≫
      (F.mapHomologicalComplex _).map (P.twistedChainComplexπ L))
    (twistedChainComplexMap_comp_mapTwistedChainComplexIso_inv_comp_map_π F P L)
  hom_inv_id :=
    Cofork.IsColimit.hom_ext (isColimitMapCokernelCoforkTwistedChainComplexπ F P L) <| by
    rw [Cofork.π_ofπ, map_twistedChainComplexπ_comp_mapPairTwistedChainComplexHom_assoc,
      TopPair.twistedChainComplexπ_comp_twistedChainComplexDesc, Iso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  inv_hom_id := P.twistedChainComplex_hom_ext (L ⋙ F) <| by
    rw [TopPair.twistedChainComplexπ_comp_twistedChainComplexDesc_assoc, Category.assoc,
      map_twistedChainComplexπ_comp_mapPairTwistedChainComplexHom, Iso.inv_hom_id_assoc,
      Category.comp_id]

/-- The relative comparison is the absolute comparison on the quotient maps from ambient chains:
`F` applied to the quotient map of `L`, followed by `F (C(X, A; L)) ≅ C(X, A; L ⋙ F)`, is the
absolute comparison followed by the quotient map of `L ⋙ F`. -/
@[reassoc (attr := simp)]
lemma map_twistedChainComplexπ_comp_mapPairTwistedChainComplexIso_hom :
    (F.mapHomologicalComplex _).map (P.twistedChainComplexπ L) ≫
        (F.mapPairTwistedChainComplexIso P L).hom =
      (F.mapTwistedChainComplexIso L).hom ≫ P.twistedChainComplexπ (L ⋙ F) :=
  map_twistedChainComplexπ_comp_mapPairTwistedChainComplexHom F P L

/-- The inverse relative comparison is the inverse absolute comparison on the quotient maps from
ambient chains. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexπ_comp_mapPairTwistedChainComplexIso_inv :
    P.twistedChainComplexπ (L ⋙ F) ≫ (F.mapPairTwistedChainComplexIso P L).inv =
      (F.mapTwistedChainComplexIso L).inv ≫
        (F.mapHomologicalComplex _).map (P.twistedChainComplexπ L) :=
  P.twistedChainComplexπ_comp_twistedChainComplexDesc _ _ _

variable {P L} in
/-- The comparison `F (C(X, A; L)) ≅ C(X, A; L ⋙ F)` is natural in the coefficient system. -/
@[reassoc]
lemma mapPairTwistedChainComplexIso_hom_naturality
    {K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : L ⟶ K) :
    (F.mapHomologicalComplex _).map (P.twistedChainComplexCoefficientMap η) ≫
        (F.mapPairTwistedChainComplexIso P K).hom =
      (F.mapPairTwistedChainComplexIso P L).hom ≫
        P.twistedChainComplexCoefficientMap (whiskerRight η F) :=
  Cofork.IsColimit.hom_ext (isColimitMapCokernelCoforkTwistedChainComplexπ F P L) <| by
    simp only [Cofork.π_ofπ, ← Functor.map_comp_assoc,
      TopPair.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap, Functor.map_comp,
      Category.assoc, map_twistedChainComplexπ_comp_mapPairTwistedChainComplexIso_hom,
      map_twistedChainComplexπ_comp_mapPairTwistedChainComplexIso_hom_assoc,
      mapTwistedChainComplexIso_hom_naturality_assoc]

variable {P} {Q : TopPair.{v}} (f : P ⟶ Q) (L : LocalCoefficientSystem.{u, v, max v w} R Q.fst)

/-- The comparison `F (C(X, A; L)) ≅ C(X, A; L ⋙ F)` is natural in maps of pairs. -/
@[reassoc]
lemma mapPairTwistedChainComplexIso_hom_pair_naturality :
    (F.mapHomologicalComplex _).map (TopPair.twistedChainComplexMap f L) ≫
        (F.mapPairTwistedChainComplexIso Q L).hom =
      (F.mapPairTwistedChainComplexIso P
          ((LocalCoefficientSystem.pullback (TopPair.Hom.fst f).hom).obj L)).hom ≫
        TopPair.twistedChainComplexMap f (L ⋙ F) :=
  Cofork.IsColimit.hom_ext (isColimitMapCokernelCoforkTwistedChainComplexπ F P _) <| by
    rw [Cofork.π_ofπ, ← Functor.map_comp_assoc,
      TopPair.twistedChainComplexπ_comp_twistedChainComplexMap, Functor.map_comp_assoc,
      map_twistedChainComplexπ_comp_mapPairTwistedChainComplexIso_hom,
      mapTwistedChainComplexIso_hom_space_naturality_assoc]
    -- The pulled-back systems `f^* (L ⋙ F)` and `f^* L ⋙ F` agree only up to unfolding, so the
    -- right side is computed as a term.
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (TopPair.twistedChainComplexπ_comp_twistedChainComplexMap f (L ⋙ F)).symm).trans
        (map_twistedChainComplexπ_comp_mapPairTwistedChainComplexIso_hom_assoc F P _ _).symm)

end Relative

section RelativeHomology

variable [F.Additive] [PreservesColimitsOfShape WalkingParallelPair F] [F.PreservesHomology]
  (P : TopPair.{v}) (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)

/-- **Relative twisted homology commutes with an exact coproduct-preserving functor of
coefficients**: for a pair `(X, A)` and an additive functor `F : ModuleCat R ⥤ ModuleCat S`
preserving coproducts, cokernels and homology, `F (Hₙ(X, A; L)) ≅ Hₙ(X, A; L ⋙ F)`. It is the
comparison of the image of the homology with the homology of the image complex, followed by the map
induced by `F (C(X, A; L)) ≅ C(X, A; L ⋙ F)`. -/
def mapPairTwistedHomologyIso (n : ℕ) :
    F.obj (P.twistedHomology L n) ≅ P.twistedHomology (L ⋙ F) n :=
  ((F.mapHomologicalComplexCompHomologyFunctorIso _ n).app (P.twistedChainComplex L)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (F.mapPairTwistedChainComplexIso P L)

/-- The comparison `F (Hₙ(X, A; L)) ≅ Hₙ(X, A; L ⋙ F)` is the comparison of the image of the
homology with the homology of the image complex, followed by the map induced by the relative chain
comparison. -/
lemma mapPairTwistedHomologyIso_hom (n : ℕ) :
    (F.mapPairTwistedHomologyIso P L n).hom =
      (F.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.app (P.twistedChainComplex L) ≫
        HomologicalComplex.homologyMap (F.mapPairTwistedChainComplexIso P L).hom n :=
  (rfl)

/-- The relative comparison is compatible with the absolute one along the maps
`Hₙ(X; L) ⟶ Hₙ(X, A; L)`. -/
@[reassoc]
lemma map_twistedHomologyπ_comp_mapPairTwistedHomologyIso_hom (n : ℕ) :
    F.map (P.twistedHomologyπ L n) ≫ (F.mapPairTwistedHomologyIso P L n).hom =
      (F.mapTwistedHomologyIso L n).hom ≫ P.twistedHomologyπ (L ⋙ F) n := by
  rw [mapPairTwistedHomologyIso_hom, mapTwistedHomologyIso_hom]
  exact map_homologyMap_comp_comp_homologyMap F _ _ _ _
    (map_twistedChainComplexπ_comp_mapPairTwistedChainComplexIso_hom F P L) n

variable {P L} in
/-- The comparison `F (Hₙ(X, A; L)) ≅ Hₙ(X, A; L ⋙ F)` is natural in the coefficient system. -/
@[reassoc]
lemma mapPairTwistedHomologyIso_hom_naturality
    {K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : L ⟶ K) (n : ℕ) :
    F.map (P.twistedHomologyCoefficientMap η n) ≫ (F.mapPairTwistedHomologyIso P K n).hom =
      (F.mapPairTwistedHomologyIso P L n).hom ≫
        P.twistedHomologyCoefficientMap (whiskerRight η F) n := by
  rw [mapPairTwistedHomologyIso_hom, mapPairTwistedHomologyIso_hom]
  exact map_homologyMap_comp_comp_homologyMap F _ _ _ _
    (mapPairTwistedChainComplexIso_hom_naturality F η) n

variable {P} {Q : TopPair.{v}} (f : P ⟶ Q) (L : LocalCoefficientSystem.{u, v, max v w} R Q.fst)

/-- The comparison `F (Hₙ(X, A; L)) ≅ Hₙ(X, A; L ⋙ F)` is natural in maps of pairs. -/
@[reassoc]
lemma mapPairTwistedHomologyIso_hom_pair_naturality (n : ℕ) :
    F.map (TopPair.twistedHomologyMap f L n) ≫ (F.mapPairTwistedHomologyIso Q L n).hom =
      (F.mapPairTwistedHomologyIso P
          ((LocalCoefficientSystem.pullback (TopPair.Hom.fst f).hom).obj L) n).hom ≫
        TopPair.twistedHomologyMap f (L ⋙ F) n := by
  rw [mapPairTwistedHomologyIso_hom, mapPairTwistedHomologyIso_hom]
  exact map_homologyMap_comp_comp_homologyMap F _ _ _ _
    (mapPairTwistedChainComplexIso_hom_pair_naturality F f L) n

end RelativeHomology

end CategoryTheory.Functor
