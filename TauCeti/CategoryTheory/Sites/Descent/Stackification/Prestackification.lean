/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Sites.Descent.EssSurj
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.HomSheafification

import TauCeti.CategoryTheory.Limits.Shapes.IsTerminal
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# The Hom-sheafification of a pseudofunctor

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and `J` a Grothendieck topology on `C`.
The stackification of `F` is obtained by Hom-sheafification followed by adjoining descent data
(Stacks, Section 02ZM and Lemma 02ZN); the second step, for prestacks, is
`TauCeti.Stack.stackification`. This file makes the fibres `Fiber J F U` of
`TauCeti.CategoryTheory.Sites.Descent.Stackification.HomSheafification`, whose morphisms
`M ⟶ N` are the sections over the terminal object of the sheafification of `F.presheafHom M N`,
into a pseudofunctor `prestackification J F`, the Hom-sheafification of `F`, and proves that it
is a prestack whose presheaves of morphisms are the sheafifications of those of `F`.

The pullback of a morphism along `f : V ⟶ U` restricts the corresponding section to
the terminal object of `Over V` (`CategoryTheory.GrothendieckTopology.restrictSections`, which
needs that the morphisms inverted by sheafification are the locally bijective ones, on the slice
sites involved: the pullback constructions assume this only on those slices, and the
pseudofunctor on every slice site), and
identifies the restricted presheaf of morphisms with that of the pullbacks (Mathlib's
`Pseudofunctor.overMapCompPresheafHomIso`). This pullback is functorial
(`Fiber.pullbackHom_comp`) because the restriction of sections is a natural transformation between
functors preserving finite products, hence monoidal. More generally, the sections over any
`T : Over U` of the sheafified presheaf of morphisms are the morphisms between the pullbacks to
`T.left` (`sheafifyPresheafHomEquiv`, through
`CategoryTheory.GrothendieckTopology.restrictSectionsOver`), compatibly with pullbacks and with
the comparison isomorphisms of `F` (`toFiber_map_comp_pullbackHom_sheafifyPresheafHomEquiv_comp`,
`sheafifyPresheafHomEquiv_mkId`). This gives the naturality of the unit and composition
isomorphisms, which are the images under `toFiber` of those of `F`, and the isomorphism of
presheaves of morphisms; the coherence conditions follow from those of `F`, as `toFiber` is
essentially surjective (`CategoryTheory.Pseudofunctor.EssSurjExtension`).

The comparison functors `toFiber` form a strong transformation `toPrestackification` from `F`,
whose naturality isomorphisms are identities. For a prestack `F` it is an equivalence of
pseudofunctors (`toPrestackificationEquivalence`). In general it is locally fully faithful and
locally essentially surjective (`isLocallyFull_toPrestackification`,
`isLocallyFaithful_toPrestackification`, `isLocallyEssSurj_toPrestackification`). The
Hom-sheafification takes values in the universes of `F`, so no universe lift is needed. The
hypotheses `HasSheafify` and `WEqualsLocallyBijective` on the slice sites hold automatically when
the morphisms of `F` lie in `Type (max u v)` for `C : Type u` with `Category.{v} C`.

## Main declarations

* `TauCeti.Stack.Prestackification.Fiber.pullback`: the pullback functors between the fibres.
* `TauCeti.Stack.Prestackification.sheafifyPresheafHomEquiv`: sections over `T` of the sheafified
  presheaf of morphisms as morphisms between pullbacks.
* `TauCeti.Stack.Prestackification.essSurjExtension`: the fibres and pullback functors as an
  extension of `F` along essentially surjective functors
  (`CategoryTheory.Pseudofunctor.EssSurjExtension`), which gives the pseudofunctor and the
  comparison from `F`.
* `TauCeti.Stack.Prestackification.prestackification`: the Hom-sheafification of `F`.
* `TauCeti.Stack.Prestackification.prestackificationPresheafHomIso`: its presheaves of morphisms
  are the sheafifications of those of `F`, and `isPrestack_prestackification`.
* `TauCeti.Stack.Prestackification.toPrestackification`: the strong transformation from `F` with
  components `toFiber`, and `toPrestackificationEquivalence`, an equivalence for a prestack `F`.

## References

* [Stacks Project, Section 02ZM](https://stacks.math.columbia.edu/tag/02ZM)
* [Stacks Project, Lemma 02ZP](https://stacks.math.columbia.edu/tag/02ZP)
* [Stacks Project, Lemma 02ZN](https://stacks.math.columbia.edu/tag/02ZN)
-/

public section

noncomputable section

universe v' u' v u

open CategoryTheory Limits Opposite MonoidalCategory Bicategory Pseudofunctor
  LocallyDiscreteOpToCat

namespace TauCeti.Stack.Prestackification

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

section pullback

variable {J} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {U V : C} [HasSheafify (J.over U) (Type v')]
  [(J.over U).WEqualsLocallyBijective (Type v')] [HasSheafify (J.over V) (Type v')]
  [(J.over V).WEqualsLocallyBijective (Type v')]

/-- The pullback along `f : V ⟶ U` of a morphism of the fibre over `U` of the Hom-sheafification
of `F`: the restriction of the corresponding section of the sheafified presheaf of morphisms
(`restrictSections`), transported along Mathlib's identification
`Pseudofunctor.overMapCompPresheafHomIso` of the restricted presheaf of morphisms with the
presheaf of morphisms between the pullbacks. -/
def Fiber.pullbackHom (f : V ⟶ U) {M N : Fiber J F U} (s : M ⟶ N) :
    Fiber.mk (J := J) ((F.map f.op.toLoc).toFunctor.obj M.obj) ⟶
      Fiber.mk ((F.map f.op.toLoc).toFunctor.obj N.obj) :=
  (Fiber.homEquiv _ _).symm ((J.sheafifySections V).map
    (F.overMapCompPresheafHomIso M.obj N.obj f).hom
      ((J.restrictSections f).app _ (Fiber.homEquiv M N s)))

@[simp]
lemma Fiber.homEquiv_pullbackHom (f : V ⟶ U) {M N : Fiber J F U} (s : M ⟶ N) :
    Fiber.homEquiv _ _ (Fiber.pullbackHom f s) = (J.sheafifySections V).map
      (F.overMapCompPresheafHomIso M.obj N.obj f).hom
        ((J.restrictSections f).app _ (Fiber.homEquiv M N s)) :=
  Equiv.apply_symm_apply _ _

/-- The pullback of the morphism given by a local morphism `x` is the morphism given by the
pullback of `x`. -/
@[simp]
lemma Fiber.pullbackHom_homMk (f : V ⟶ U) {M N : Fiber J F U}
    (x : (F.presheafHom M.obj N.obj).obj (op (Over.mk (𝟙 U)))) :
    Fiber.pullbackHom f (Fiber.homMk x) = Fiber.homMk
      ((F.overMapCompPresheafHomIso M.obj N.obj f).hom.app _
        ((F.presheafHom M.obj N.obj).map
          (Over.mkIdTerminal.from ((Over.map f).obj (Over.mk (𝟙 V)))).op x)) := by
  ext
  rw [Fiber.homEquiv_pullbackHom, Fiber.homEquiv_homMk,
    GrothendieckTopology.restrictSections_app_toSheafifySections]
  exact (ConcreteCategory.congr_hom ((J.toSheafifySections V).naturality
    (F.overMapCompPresheafHomIso M.obj N.obj f).hom) _).symm.trans (Fiber.homEquiv_homMk _).symm

open Functor.LaxMonoidal in
@[simp, reassoc]
lemma Fiber.pullbackHom_comp (f : V ⟶ U) {M N P : Fiber J F U} (s : M ⟶ N) (t : N ⟶ P) :
    Fiber.pullbackHom f (s ≫ t) = Fiber.pullbackHom f s ≫ Fiber.pullbackHom f t := by
  let R := (Functor.whiskeringLeft (Over V)ᵒᵖ (Over U)ᵒᵖ (Type v')).obj (Over.map f).op
  let _ : R.Monoidal := .ofChosenFiniteProducts _
  -- The monoidal structure of the restriction `R` is the identity, as its components are the
  -- projections (`Functor.Monoidal.μ_fst`, `Functor.Monoidal.μ_snd`).
  have hμ : μ R (F.presheafHom M.obj N.obj) (F.presheafHom N.obj P.obj) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext (X := R.obj (F.presheafHom M.obj N.obj))
      (Y := R.obj (F.presheafHom N.obj P.obj)) _ _
      ((Functor.Monoidal.μ_fst _ _ _).trans (Category.id_comp _).symm)
      ((Functor.Monoidal.μ_snd _ _ _).trans (Category.id_comp _).symm)
  -- Restricting presheaves of morphisms and then identifying them with the presheaves of
  -- morphisms between pullbacks is compatible with composition of local morphisms.
  have key : μ R _ _ ≫ R.map (presheafHomComp M.obj N.obj P.obj) ≫
      (F.overMapCompPresheafHomIso M.obj P.obj f).hom =
      ((F.overMapCompPresheafHomIso M.obj N.obj f).hom ⊗ₘ
        (F.overMapCompPresheafHomIso N.obj P.obj f).hom) ≫ presheafHomComp _ _ _ := by
    ext Z x
    have h : (μ R _ _).app Z x = x := ConcreteCategory.congr_hom (NatTrans.congr_app hμ Z) x
    refine (congrArg (fun y ↦ (F.overMapCompPresheafHomIso M.obj P.obj f).hom.app Z
      ((presheafHomComp M.obj N.obj P.obj).app _ y)) h).trans ?_
    exact (congrArg ((F.overMapCompPresheafHomIso M.obj P.obj f).hom.app Z)
      (presheafHomComp_app_apply _ _ _ _ x)).trans
        ((overMapCompPresheafHomIso_hom_app_comp f Z _ _).trans
          (presheafHomComp_app_apply _ _ _ Z
            (((F.overMapCompPresheafHomIso M.obj N.obj f).hom ⊗ₘ
              (F.overMapCompPresheafHomIso N.obj P.obj f).hom).app Z x)).symm)
  have key' := congrArg (J.sheafifySections V).map key
  simp only [Functor.map_comp] at key'
  -- The same compatibility for the sheafified presheaves, from the monoidality of
  -- `J.restrictSections f`.
  have H : μ (J.sheafifySections U) _ _ ≫
      (J.sheafifySections U).map (presheafHomComp M.obj N.obj P.obj) ≫
        (J.restrictSections f).app _ ≫
          (J.sheafifySections V).map (F.overMapCompPresheafHomIso M.obj P.obj f).hom =
      (((J.restrictSections f).app _ ≫
          (J.sheafifySections V).map (F.overMapCompPresheafHomIso M.obj N.obj f).hom) ⊗ₘ
        ((J.restrictSections f).app _ ≫
          (J.sheafifySections V).map (F.overMapCompPresheafHomIso N.obj P.obj f).hom)) ≫
        μ (J.sheafifySections V) _ _ ≫ (J.sheafifySections V).map (presheafHomComp _ _ _) := by
    rw [NatTrans.naturality_assoc, ← Category.assoc (μ _ _ _),
      NatTrans.IsMonoidal.tensor (τ := J.restrictSections f), comp_μ, Category.assoc,
      Category.assoc, Functor.comp_map, key', ← μ_natural_assoc,
      ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  ext
  rw [Fiber.homEquiv_pullbackHom, Fiber.homEquiv_comp, Fiber.homEquiv_comp,
    Fiber.homEquiv_pullbackHom, Fiber.homEquiv_pullbackHom]
  -- The source of `H` is a tensor product in `Type v'`, which is the product type only after
  -- unfolding, so the pair is ascribed the product type for the anonymous constructor.
  exact ConcreteCategory.congr_hom H (show (J.sheafifySections U).obj (F.presheafHom M.obj N.obj) ×
    (J.sheafifySections U).obj (F.presheafHom N.obj P.obj) from
      (Fiber.homEquiv M N s, Fiber.homEquiv N P t))

open Functor.LaxMonoidal in
@[simp]
lemma Fiber.pullbackHom_id (f : V ⟶ U) (M : Fiber J F U) :
    Fiber.pullbackHom f (𝟙 M) = 𝟙 _ := by
  let R := (Functor.whiskeringLeft (Over V)ᵒᵖ (Over U)ᵒᵖ (Type v')).obj (Over.map f).op
  let _ : R.Monoidal := .ofChosenFiniteProducts _
  have key : ε R ≫ R.map (presheafHomId M.obj) ≫ (F.overMapCompPresheafHomIso M.obj M.obj f).hom =
      presheafHomId _ := by
    ext Z x
    exact (congrArg ((F.overMapCompPresheafHomIso M.obj M.obj f).hom.app Z)
      (presheafHomId_app_apply M.obj _ _)).trans
        ((overMapCompPresheafHomIso_hom_app_id M.obj f Z).trans
          (presheafHomId_app_apply _ Z x).symm)
  have key' := congrArg (J.sheafifySections V).map key
  simp only [Functor.map_comp] at key'
  have H : ε (J.sheafifySections U) ≫ (J.sheafifySections U).map (presheafHomId M.obj) ≫
      (J.restrictSections f).app _ ≫
        (J.sheafifySections V).map (F.overMapCompPresheafHomIso M.obj M.obj f).hom =
      ε (J.sheafifySections V) ≫ (J.sheafifySections V).map (presheafHomId _) := by
    rw [NatTrans.naturality_assoc, ← Category.assoc (ε _),
      NatTrans.IsMonoidal.unit (τ := J.restrictSections f), comp_ε, Category.assoc,
      Functor.comp_map, key']
  ext
  rw [Fiber.homEquiv_pullbackHom, Fiber.homEquiv_id, Fiber.homEquiv_id]
  exact ConcreteCategory.congr_hom H PUnit.unit

variable (J F) in
/-- The pullback functor along `f : V ⟶ U` between the fibres of the Hom-sheafification of `F`. On
objects it is the pullback functor of `F`, and on morphisms it is `Fiber.pullbackHom`. -/
-- The body is exposed so that the pullback functor is that of `F` on objects by definition.
@[expose] def Fiber.pullback (f : V ⟶ U) : Fiber J F U ⥤ Fiber J F V where
  obj M := Fiber.mk ((F.map f.op.toLoc).toFunctor.obj M.obj)
  map := Fiber.pullbackHom f
  map_id := Fiber.pullbackHom_id f
  map_comp := Fiber.pullbackHom_comp f

@[simp]
lemma Fiber.pullback_obj (f : V ⟶ U) (M : Fiber J F U) :
    (Fiber.pullback J F f).obj M = Fiber.mk ((F.map f.op.toLoc).toFunctor.obj M.obj) := (rfl)

@[simp]
lemma Fiber.pullback_map (f : V ⟶ U) {M N : Fiber J F U} (s : M ⟶ N) :
    (Fiber.pullback J F f).map s = Fiber.pullbackHom f s := (rfl)

variable (J) in
/-- The sections over `T : Over U` of the sheafification of the presheaf of morphisms from `M` to
`N` are the morphisms between the pullbacks of `M` and `N` to `T.left` in the fibre of the
Hom-sheafification. -/
def sheafifyPresheafHomEquiv (M N : F.obj (.mk (op U))) (T : Over U)
    [HasSheafify (J.over T.left) (Type v')] [(J.over T.left).WEqualsLocallyBijective (Type v')] :
    (sheafify (J.over U) (F.presheafHom M N)).obj (op T) ≃
      (Fiber.mk (J := J) ((F.map T.hom.op.toLoc).toFunctor.obj M) ⟶
        Fiber.mk ((F.map T.hom.op.toLoc).toFunctor.obj N)) :=
  Equiv.ofBijective (fun t ↦ (Fiber.homEquiv _ _).symm ((J.sheafifySections T.left).map
      (F.overMapCompPresheafHomIso M N T.hom).hom ((J.restrictSectionsOver T).app _ t)))
    ((Fiber.homEquiv _ _).symm.bijective.comp
      ((((J.sheafifySections T.left).mapIso
        (F.overMapCompPresheafHomIso M N T.hom)).toEquiv.bijective).comp
          (GrothendieckTopology.restrictSectionsOver_app_bijective J T _)))

@[simp]
lemma Fiber.homEquiv_sheafifyPresheafHomEquiv (M N : F.obj (.mk (op U))) (T : Over U)
    [HasSheafify (J.over T.left) (Type v')] [(J.over T.left).WEqualsLocallyBijective (Type v')]
    (t : (sheafify (J.over U) (F.presheafHom M N)).obj (op T)) :
    Fiber.homEquiv _ _ (sheafifyPresheafHomEquiv J M N T t) = (J.sheafifySections T.left).map
      (F.overMapCompPresheafHomIso M N T.hom).hom ((J.restrictSectionsOver T).app _ t) :=
  Equiv.apply_symm_apply _ _

/-- The morphism corresponding to the image of a local morphism `x` in the sheafification is the
image of `x` under the comparison functor `toFiber`. -/
lemma sheafifyPresheafHomEquiv_toSheafify (M N : F.obj (.mk (op U))) (T : Over U)
    [HasSheafify (J.over T.left) (Type v')] [(J.over T.left).WEqualsLocallyBijective (Type v')]
    (x : (F.presheafHom M N).obj (op T)) :
    sheafifyPresheafHomEquiv J M N T ((toSheafify (J.over U) (F.presheafHom M N)).app (op T) x) =
      (toFiber J F T.left).map x := by
  apply Fiber.hom_ext
  rw [Fiber.homEquiv_sheafifyPresheafHomEquiv,
    GrothendieckTopology.restrictSectionsOver_app_toSheafify]
  refine (ConcreteCategory.congr_hom ((J.toSheafifySections T.left).naturality
    (F.overMapCompPresheafHomIso M N T.hom).hom) _).symm.trans ?_
  exact (congrArg ((J.toSheafifySections T.left).app _)
    (F.overMapCompPresheafHomIso_hom_app_map_mapObjMkIdHom M N T x)).trans
      (Fiber.homEquiv_homMk _).symm

/-- The pullback along `f` of a morphism of the fibre over `U` corresponds to the restriction of
the corresponding section to `Over.mk f`. -/
lemma Fiber.pullbackHom_eq_sheafifyPresheafHomEquiv (f : V ⟶ U) {M N : Fiber J F U}
    (s : M ⟶ N) :
    Fiber.pullbackHom f s = sheafifyPresheafHomEquiv J M.obj N.obj (Over.mk f)
      ((sheafify (J.over U) (F.presheafHom M.obj N.obj)).map
        (Over.mkIdTerminal.from (Over.mk f)).op (Fiber.homEquiv M N s)) := by
  apply Fiber.hom_ext
  -- The morphisms on the right are typed by `Fiber.mk X` with `(Fiber.mk X).obj = X` only up to
  -- unfolding (`Fiber.obj_mk`), so the steps are chained by `exact`.
  exact (Fiber.homEquiv_pullbackHom f s).trans ((congrArg ((J.sheafifySections V).map
    (F.overMapCompPresheafHomIso M.obj N.obj f).hom)
      (GrothendieckTopology.restrictSections_app J f _)).trans
        (Fiber.homEquiv_sheafifyPresheafHomEquiv M.obj N.obj (Over.mk f) _).symm)

/-- Pulling back the morphism of the fibre over `T.left` corresponding to a section over `T`
along `p.left`, for `p : T' ⟶ T` in `Over U`, gives the morphism corresponding to the restricted
section over `T'`, up to the comparison isomorphisms of `F`. -/
lemma toFiber_map_comp_pullbackHom_sheafifyPresheafHomEquiv_comp (M N : F.obj (.mk (op U)))
    {T T' : Over U} [HasSheafify (J.over T.left) (Type v')]
    [(J.over T.left).WEqualsLocallyBijective (Type v')] [HasSheafify (J.over T'.left) (Type v')]
    [(J.over T'.left).WEqualsLocallyBijective (Type v')] (p : T' ⟶ T)
    (t : (sheafify (J.over U) (F.presheafHom M N)).obj (op T)) :
    (toFiber J F T'.left).map ((F.mapComp' T.hom.op.toLoc p.left.op.toLoc T'.hom.op.toLoc
        (by rw [← Over.w p]; rfl)).hom.toNatTrans.app M) ≫
      Fiber.pullbackHom p.left (sheafifyPresheafHomEquiv J M N T t) ≫
        (toFiber J F T'.left).map ((F.mapComp' T.hom.op.toLoc p.left.op.toLoc T'.hom.op.toLoc
          (by rw [← Over.w p]; rfl)).inv.toNatTrans.app N) =
      sheafifyPresheafHomEquiv J M N T' ((sheafify (J.over U) (F.presheafHom M N)).map p.op t) := by
  -- The comparison isomorphisms of `F` relate the two identifications of local morphisms.
  have key' := congrArg (J.sheafifySections T'.left).map
    (F.overMapCompPresheafHomIso_hom_comp M N p)
  simp only [Functor.map_comp] at key'
  have hθ := ConcreteCategory.congr_hom ((J.restrictSections p.left).naturality
    (F.overMapCompPresheafHomIso M N T.hom).hom) ((J.restrictSectionsOver T).app _ t)
  apply Fiber.hom_ext
  refine (Fiber.homEquiv_toFiber_map_comp _ _).trans ?_
  -- The goal types its morphisms by the objects `(toFiber J F T'.left).obj X` and over the
  -- composite `F.map T.hom.op.toLoc ≫ F.map p.left.op.toLoc`, where these lemmas have `Fiber.mk X`
  -- and `F.map T'.hom.op.toLoc`; these agree only up to unfolding `toFiber_obj` and the
  -- composite, so the rewrites need `erw`.
  erw [Fiber.homEquiv_comp_toFiber_map, Fiber.homEquiv_pullbackHom,
    Fiber.homEquiv_sheafifyPresheafHomEquiv, Fiber.homEquiv_sheafifyPresheafHomEquiv,
    ← GrothendieckTopology.restrictSectionsOver_comp J p]
  simp only [ConcreteCategory.comp_apply] at hθ
  -- For the same reason, `hθ` matches the goal only up to unfolding.
  erw [hθ]
  exact ConcreteCategory.congr_hom key' _

variable (J) in
/-- The morphism of the fibre over `U` corresponding to a section over the terminal object
`Over.mk (𝟙 U)` is the morphism given by that section, up to the unit isomorphisms of `F`. -/
lemma sheafifyPresheafHomEquiv_mkId (M N : F.obj (.mk (op U)))
    (s : (sheafify (J.over U) (F.presheafHom M N)).obj (op (Over.mk (𝟙 U)))) :
    sheafifyPresheafHomEquiv J M N (Over.mk (𝟙 U)) s =
      (toFiber J F U).map ((F.mapId' (𝟙 U).op.toLoc (by simp)).hom.toNatTrans.app M) ≫
        (Fiber.homEquiv (Fiber.mk M) (Fiber.mk N)).symm s ≫
          (toFiber J F U).map ((F.mapId' (𝟙 U).op.toLoc (by simp)).inv.toNatTrans.app N) := by
  apply Fiber.hom_ext
  refine Eq.trans ?_ (Fiber.homEquiv_toFiber_map_comp _ _).symm
  -- The morphisms of the goal are typed by `Fiber.mk ((F.map (Over.mk (𝟙 U)).hom.op.toLoc) ...)`
  -- and `Fiber.mk (𝟙 _ ...)`, which agree with the objects in these lemmas only up to unfolding
  -- `Fiber.obj` and `(Over.mk (𝟙 U)).hom = 𝟙 U`, so the rewrites need `erw`.
  erw [Fiber.homEquiv_comp_toFiber_map, Equiv.apply_symm_apply]
  refine Eq.trans ?_ (congrArg (fun z ↦ (J.sheafifySections U).map
    (F.presheafHomPrecomp ((F.mapId' (𝟙 U).op.toLoc (by simp)).hom.toNatTrans.app M)
      ((F.map (𝟙 U).op.toLoc).toFunctor.obj N))
      ((J.sheafifySections U).map
        (F.presheafHomPostcomp _ ((F.mapId' (𝟙 U).op.toLoc (by simp)).inv.toNatTrans.app N)) z))
          (Equiv.apply_symm_apply (Fiber.homEquiv (Fiber.mk M) (Fiber.mk N)) s).symm)
  conv_rhs => rw [← GrothendieckTopology.restrictSectionsOver_mkId J _ s]
  -- The goal contains `F.overMapCompPresheafHomIso M N (Over.mk (𝟙 U)).hom`, which is the left
  -- side of `overMapCompPresheafHomIso_hom_id` only after reducing `(Over.mk (𝟙 U)).hom` to `𝟙 U`.
  erw [overMapCompPresheafHomIso_hom_id]
  simp only [Functor.map_comp, ConcreteCategory.comp_apply]
  -- The two sides differ only in writing the slice site as over `(Over.mk (𝟙 U)).left` or
  -- over `U`, which are the same object.
  rfl

/-- The pullback functors are compatible with the comparison functors `toFiber`. -/
lemma Fiber.pullbackHom_toFiber_map (f : V ⟶ U) {M N : F.obj (.mk (op U))} (φ : M ⟶ N) :
    Fiber.pullbackHom f ((toFiber J F U).map φ) =
      (toFiber J F V).map ((F.map f.op.toLoc).toFunctor.map φ) :=
  (Fiber.pullbackHom_homMk (M := Fiber.mk M) (N := Fiber.mk N) f _).trans
    (congrArg Fiber.homMk (F.overMapCompPresheafHomIso_hom_app_presheafHomObjHomEquiv f φ))

variable (J F) in
/-- The unit isomorphisms of the pullback functors of the Hom-sheafification, given by the unit
isomorphisms of `F`. -/
def Fiber.pullbackId (U : C) [HasSheafify (J.over U) (Type v')]
    [(J.over U).WEqualsLocallyBijective (Type v')] : Fiber.pullback J F (𝟙 U) ≅ 𝟭 (Fiber J F U) :=
  NatIso.ofComponents (fun M ↦ (toFiber J F U).mapIso
      ((Cat.Hom.toNatIso (F.mapId' (𝟙 U).op.toLoc (by simp))).app M.obj)) fun {M N} s ↦ by
    -- The pullback of `s` along `𝟙 U` is `s` conjugated by the unit isomorphisms of `F`.
    have h := (Fiber.pullbackHom_eq_sheafifyPresheafHomEquiv (𝟙 U) s).trans
      ((congrArg _ (Over.mkIdTerminal.map_from_self_op_apply _ _)).trans
        (sheafifyPresheafHomEquiv_mkId J M.obj N.obj _))
    -- `h` contains `(Fiber.homEquiv (Fiber.mk M.obj) (Fiber.mk N.obj)).symm` applied to
    -- `Fiber.homEquiv M N s`; the two equivalences agree only up to unfolding `Fiber.mk M.obj = M`
    -- (`Fiber.mk_obj`), so the cancellation needs `erw`.
    erw [Equiv.symm_apply_apply] at h
    exact (Iso.eq_comp_inv _).1 (h.trans (Category.assoc _ _ _).symm)

@[simp]
lemma Fiber.pullbackId_hom_app (U : C) [HasSheafify (J.over U) (Type v')]
    [(J.over U).WEqualsLocallyBijective (Type v')] (M : Fiber J F U) :
    (Fiber.pullbackId J F U).hom.app M =
      (toFiber J F U).map ((F.mapId' (𝟙 U).op.toLoc (by simp)).hom.toNatTrans.app M.obj) := (rfl)

@[simp]
lemma Fiber.pullbackId_inv_app (U : C) [HasSheafify (J.over U) (Type v')]
    [(J.over U).WEqualsLocallyBijective (Type v')] (M : Fiber J F U) :
    (Fiber.pullbackId J F U).inv.app M =
      (toFiber J F U).map ((F.mapId' (𝟙 U).op.toLoc (by simp)).inv.toNatTrans.app M.obj) := (rfl)

variable (J F) in
/-- The composition isomorphisms of the pullback functors of the Hom-sheafification, given by the
composition isomorphisms of `F`. -/
def Fiber.pullbackComp {W : C} [HasSheafify (J.over W) (Type v')]
    [(J.over W).WEqualsLocallyBijective (Type v')] (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U)
    (h : g ≫ f = gf) :
    Fiber.pullback J F gf ≅ Fiber.pullback J F f ⋙ Fiber.pullback J F g :=
  NatIso.ofComponents (fun M ↦ (toFiber J F W).mapIso
      ((Cat.Hom.toNatIso (F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (by rw [← h]; rfl))).app M.obj)) fun {M N} s ↦ by
    -- The pullback of `s` along `gf` is the pullback along `g` of its pullback along `f`,
    -- conjugated by the composition isomorphisms of `F`.
    have hK := toFiber_map_comp_pullbackHom_sheafifyPresheafHomEquiv_comp M.obj N.obj
      (Over.homMk g h : Over.mk gf ⟶ Over.mk f)
        ((sheafify (J.over U) (F.presheafHom M.obj N.obj)).map
          (Over.mkIdTerminal.from (Over.mk f)).op (Fiber.homEquiv M N s))
    rw [Over.mkIdTerminal.map_op_map_from_op_apply (sheafify (J.over U)
      (F.presheafHom M.obj N.obj)) (Over.homMk g h : Over.mk gf ⟶ Over.mk f)
        (Fiber.homEquiv M N s), ← Fiber.pullbackHom_eq_sheafifyPresheafHomEquiv,
      ← Fiber.pullbackHom_eq_sheafifyPresheafHomEquiv] at hK
    exact (Iso.eq_comp_inv _).1 (hK.symm.trans (Category.assoc _ _ _).symm)

@[simp]
lemma Fiber.pullbackComp_hom_app {W : C} [HasSheafify (J.over W) (Type v')]
    [(J.over W).WEqualsLocallyBijective (Type v')] (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U)
    (h : g ≫ f = gf) (M : Fiber J F U) :
    (Fiber.pullbackComp J F f g gf h).hom.app M =
      (toFiber J F W).map ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (by rw [← h]; rfl)).hom.toNatTrans.app M.obj) := (rfl)

@[simp]
lemma Fiber.pullbackComp_inv_app {W : C} [HasSheafify (J.over W) (Type v')]
    [(J.over W).WEqualsLocallyBijective (Type v')] (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U)
    (h : g ≫ f = gf) (M : Fiber J F U) :
    (Fiber.pullbackComp J F f g gf h).inv.app M =
      (toFiber J F W).map ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (by rw [← h]; rfl)).inv.toNatTrans.app M.obj) := (rfl)

end pullback

section pseudofunctor

variable [∀ U : C, HasSheafify (J.over U) (Type v')]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type v')] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- The fibres of the Hom-sheafification of `F`, with their pullback functors and the comparison
functors `toFiber`, as an extension of `F` along essentially surjective functors. The unit and
composition isomorphisms are the images under `toFiber` of those of `F`. -/
-- The body is exposed so that the fibres and pullback functors are definitionally `Fiber J F U`
-- and `Fiber.pullback`, as needed to state the component formulas below.
@[expose] def essSurjExtension : F.EssSurjExtension :=
  Pseudofunctor.EssSurjExtension.ofStrict
    (fun U ↦ Cat.of (Fiber J F U.unop))
    (fun U ↦ toFiber J F U.unop)
    (fun U ↦ inferInstanceAs (toFiber J F U.unop).EssSurj)
    (fun _ _ f ↦ Fiber.pullback J F f.unop)
    (fun U ↦ Fiber.pullbackId J F U.unop)
    (fun _ _ _ f g fg h ↦ Fiber.pullbackComp J F f.unop g.unop fg.unop (by rw [← h]; rfl))
    (fun _ _ _ _ ↦ rfl)
    -- The fibre objects agree by definition, so the heterogeneous equalities are homogeneous.
    (fun _ _ f _ _ p ↦ heq_of_eq (Fiber.pullbackHom_toFiber_map (J := J) (F := F) f.unop p).symm)
    (fun _ x ↦ heq_of_eq (Fiber.pullbackId_hom_app _ (Fiber.mk x)))
    (fun _ _ _ f g fg h x ↦ heq_of_eq
      (Fiber.pullbackComp_hom_app f.unop g.unop fg.unop (by rw [← h]; rfl) (Fiber.mk x)))

/-- The values of `essSurjExtension` are the fibres `Fiber`. -/
@[simp]
lemma essSurjExtension_obj (U : Cᵒᵖ) :
    (essSurjExtension J F).obj U = Cat.of (Fiber J F U.unop) :=
  Pseudofunctor.EssSurjExtension.ofStrict_obj ..

/-- The functors from the fibres of `F` are the comparison functors. -/
@[simp]
lemma essSurjExtension_toObj (U : Cᵒᵖ) :
    (essSurjExtension J F).toObj U = toFiber J F U.unop :=
  Pseudofunctor.EssSurjExtension.ofStrict_toObj ..

/-- The functors of `essSurjExtension` are the pullback functors. -/
@[simp]
lemma essSurjExtension_map {U V : Cᵒᵖ} (f : U ⟶ V) :
    (essSurjExtension J F).map f = Fiber.pullback J F f.unop :=
  Pseudofunctor.EssSurjExtension.ofStrict_map ..

/-- The unit isomorphisms of `essSurjExtension` are those of the pullback functors. -/
@[simp]
lemma essSurjExtension_mapId (U : Cᵒᵖ) :
    (essSurjExtension J F).mapId U = Fiber.pullbackId J F U.unop :=
  Pseudofunctor.EssSurjExtension.ofStrict_mapId ..

/-- The composition isomorphisms of `essSurjExtension` are those of the pullback functors. -/
@[simp]
lemma essSurjExtension_mapComp {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) (fg : U ⟶ W)
    (h : f ≫ g = fg) :
    (essSurjExtension J F).mapComp f g fg h =
      Fiber.pullbackComp J F f.unop g.unop fg.unop (by rw [← h]; rfl) :=
  Pseudofunctor.EssSurjExtension.ofStrict_mapComp ..

/-- The comparison isomorphisms of `essSurjExtension` are identities. -/
@[simp]
lemma essSurjExtension_toObjIso_hom_app {U V : Cᵒᵖ} (f : U ⟶ V) (x : F.obj (.mk U)) :
    ((essSurjExtension J F).toObjIso f).hom.app x = 𝟙 _ :=
  (Pseudofunctor.EssSurjExtension.ofStrict_toObjIso_hom_app ..).trans (eqToHom_refl _ _)

/-- The inverse comparison isomorphisms of `essSurjExtension` are identities. -/
@[simp]
lemma essSurjExtension_toObjIso_inv_app {U V : Cᵒᵖ} (f : U ⟶ V) (x : F.obj (.mk U)) :
    ((essSurjExtension J F).toObjIso f).inv.app x = 𝟙 _ :=
  (Pseudofunctor.EssSurjExtension.ofStrict_toObjIso_inv_app ..).trans (eqToHom_refl _ _)

/-- The Hom-sheafification of a pseudofunctor `F` for a Grothendieck topology `J`: its fibre over
`U` is `Fiber J F U`, whose morphisms are the sections over the terminal object of the
sheafifications of the presheaves of morphisms of `F`. Its pullback functors are those of `F`
on objects and restrict sheafified sections on morphisms (`Fiber.pullback`). The unit and
composition isomorphisms are the images under `toFiber` of those of `F` (`Fiber.pullbackId`,
`Fiber.pullbackComp`). It is a prestack (`isPrestack_prestackification`), and its presheaves of
morphisms are the sheafifications of those of `F` (`prestackificationPresheafHomIso`). -/
@[expose] def prestackification : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'} :=
  (essSurjExtension J F).pseudofunctor

/-- The fibre of the Hom-sheafification over `U` is `Fiber J F U.as.unop`. -/
@[simp]
lemma prestackification_obj (U : LocallyDiscrete Cᵒᵖ) :
    (prestackification J F).obj U = Cat.of (Fiber J F U.as.unop) :=
  ((essSurjExtension J F).pseudofunctor_obj U).trans (essSurjExtension_obj ..)

/-- The pullback functors of the Hom-sheafification are the functors `Fiber.pullback`. -/
@[simp]
lemma prestackification_map_toFunctor {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V) :
    ((prestackification J F).map f).toFunctor = Fiber.pullback J F f.as.unop :=
  ((essSurjExtension J F).pseudofunctor_map_toFunctor f).trans (essSurjExtension_map ..)

/-- The unit isomorphisms of the Hom-sheafification are the images of those of `F`. -/
@[simp]
lemma prestackification_mapId_hom_toNatTrans_app (U : LocallyDiscrete Cᵒᵖ)
    (M : Fiber J F U.as.unop) :
    ((prestackification J F).mapId U).hom.toNatTrans.app M =
      (toFiber J F U.as.unop).map
        ((F.mapId' (𝟙 U.as.unop).op.toLoc (by simp)).hom.toNatTrans.app M.obj) :=
  ((essSurjExtension J F).pseudofunctor_mapId_hom_toNatTrans_app U M).trans
    ((congrArg (fun e : Fiber.pullback J F (𝟙 U.as.unop) ≅ 𝟭 _ ↦ e.hom.app M)
      (essSurjExtension_mapId J F U.as)).trans (Fiber.pullbackId_hom_app U.as.unop M))

/-- The inverse unit isomorphisms of the Hom-sheafification are the images of those of `F`. -/
@[simp]
lemma prestackification_mapId_inv_toNatTrans_app (U : LocallyDiscrete Cᵒᵖ)
    (M : Fiber J F U.as.unop) :
    ((prestackification J F).mapId U).inv.toNatTrans.app M =
      (toFiber J F U.as.unop).map
        ((F.mapId' (𝟙 U.as.unop).op.toLoc (by simp)).inv.toNatTrans.app M.obj) :=
  ((essSurjExtension J F).pseudofunctor_mapId_inv_toNatTrans_app U M).trans
    ((congrArg (fun e : Fiber.pullback J F (𝟙 U.as.unop) ≅ 𝟭 _ ↦ e.inv.app M)
      (essSurjExtension_mapId J F U.as)).trans (Fiber.pullbackId_inv_app U.as.unop M))

/-- The comparison isomorphisms `mapComp'` of the Hom-sheafification are the images of those of
`F`. -/
@[simp]
lemma prestackification_mapComp'_hom_toNatTrans_app {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (fg : U ⟶ W) (h : f ≫ g = fg) (M : Fiber J F U.as.unop) :
    ((prestackification J F).mapComp' f g fg h).hom.toNatTrans.app M =
      (toFiber J F W.as.unop).map ((F.mapComp' f g fg h).hom.toNatTrans.app M.obj) :=
  (essSurjExtension J F).pseudofunctor_mapComp'_hom_toNatTrans_app f g fg h M

/-- The inverse comparison isomorphisms `mapComp'` of the Hom-sheafification are the images of
those of `F`. -/
@[simp]
lemma prestackification_mapComp'_inv_toNatTrans_app {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (fg : U ⟶ W) (h : f ≫ g = fg) (M : Fiber J F U.as.unop) :
    ((prestackification J F).mapComp' f g fg h).inv.toNatTrans.app M =
      (toFiber J F W.as.unop).map ((F.mapComp' f g fg h).inv.toNatTrans.app M.obj) :=
  (essSurjExtension J F).pseudofunctor_mapComp'_inv_toNatTrans_app f g fg h M

/-- The strong transformation from `F` to its Hom-sheafification, with components the comparison
functors `toFiber` and identity naturality isomorphisms. -/
@[expose] def toPrestackification : StrongTrans F (prestackification J F) :=
  (essSurjExtension J F).strongTrans

/-- The component of `toPrestackification` at `U` is the comparison functor `toFiber`. -/
@[simp]
lemma toPrestackification_app_toFunctor (a : LocallyDiscrete Cᵒᵖ) :
    ((toPrestackification J F).app a).toFunctor = toFiber J F a.as.unop :=
  ((essSurjExtension J F).strongTrans_app_toFunctor a).trans (essSurjExtension_toObj ..)

/-- The naturality isomorphisms of `toPrestackification` are identities. -/
@[simp]
lemma toPrestackification_naturality_hom_toNatTrans_app {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (M : F.obj a) : ((toPrestackification J F).naturality f).hom.toNatTrans.app M = 𝟙 _ :=
  ((essSurjExtension J F).strongTrans_naturality_hom_toNatTrans_app f M).trans
    (essSurjExtension_toObjIso_hom_app ..)

/-- The inverse naturality isomorphisms of `toPrestackification` are identities. -/
@[simp]
lemma toPrestackification_naturality_inv_toNatTrans_app {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (M : F.obj a) : ((toPrestackification J F).naturality f).inv.toNatTrans.app M = 𝟙 _ :=
  ((essSurjExtension J F).strongTrans_naturality_inv_toNatTrans_app f M).trans
    (essSurjExtension_toObjIso_inv_app ..)

/-- On morphisms between pullbacks, `toPrestackification` is the comparison functor `toFiber`. -/
@[simp]
lemma toPrestackification_mapPullHom
    ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄ ⦃Y : C⦄
    ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂) :
    (toPrestackification J F).mapPullHom φ = (toFiber J F Y).map φ := by
  simp only [StrongTrans.mapPullHom_def, toPrestackification_naturality_inv_toNatTrans_app,
    toPrestackification_naturality_hom_toNatTrans_app]
  -- The identity naturality components are over objects that agree only definitionally
  -- with the pullbacks in the Hom-sheafification.
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The presheaves of morphisms of the Hom-sheafification of `F` are the sheafifications of the
presheaves of morphisms of `F`. -/
def prestackificationPresheafHomIso {U : C} (M N : F.obj (.mk (op U))) :
    sheafify (J.over U) (F.presheafHom M N) ≅
      (prestackification J F).presheafHom (S := U) (Fiber.mk (J := J) M) (Fiber.mk (J := J) N) :=
  (essSurjExtension J F).presheafHomIso _ _ _ (fun T ↦ sheafifyPresheafHomEquiv J M N T)
    fun p t ↦ toFiber_map_comp_pullbackHom_sheafifyPresheafHomEquiv_comp M N p t

/-- The components of `prestackificationPresheafHomIso` are the bijections
`sheafifyPresheafHomEquiv`. -/
@[simp]
lemma prestackificationPresheafHomIso_hom_app_apply {U : C} (M N : F.obj (.mk (op U)))
    (T : (Over U)ᵒᵖ) (t : (sheafify (J.over U) (F.presheafHom M N)).obj T) :
    (prestackificationPresheafHomIso J F M N).hom.app T t =
      sheafifyPresheafHomEquiv J M N T.unop t := (rfl)

/-- The components of the inverse of `prestackificationPresheafHomIso` are the inverses of the
bijections `sheafifyPresheafHomEquiv`. -/
@[simp]
lemma prestackificationPresheafHomIso_inv_app_apply {U : C} (M N : F.obj (.mk (op U)))
    (T : (Over U)ᵒᵖ)
    (φ : ((prestackification J F).presheafHom (S := U) (Fiber.mk (J := J) M)
      (Fiber.mk (J := J) N)).obj T) :
    (prestackificationPresheafHomIso J F M N).inv.app T φ =
      (sheafifyPresheafHomEquiv J M N T.unop).symm φ := (rfl)

/-- The Hom-sheafification of `F` is a prestack for `J`: its presheaves of morphisms are
sheafifications (`prestackificationPresheafHomIso`). -/
instance isPrestack_prestackification : (prestackification J F).IsPrestack J :=
  (essSurjExtension J F).isPrestack J fun M N ↦
    (Presheaf.isSheaf_of_iso_iff (prestackificationPresheafHomIso J F M N)).1
      ((presheafToSheaf (J.over _) (Type v')).obj _).property

/-- The comparison with the Hom-sheafification is locally full: the morphisms of the
Hom-sheafification are locally given by morphisms of `F`. -/
instance isLocallyFull_toPrestackification : (toPrestackification J F).IsLocallyFull J where
  exists_covering_lift {U M N} z := by
    obtain ⟨R, hR, h⟩ := J.exists_mem_forall_mkIdTerminal_from (Presheaf.imageSieve_mem (J.over U)
      (toSheafify (J.over U) (F.presheafHom M N)) (U := op (Over.mk (𝟙 U)))
        (Fiber.homEquiv (Fiber.mk (J := J) M) (Fiber.mk N) z))
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨y, hy⟩ := h f hf
    exact ⟨y, (toPrestackification_mapPullHom J F y).trans
      ((sheafifyPresheafHomEquiv_toSheafify M N (Over.mk f) y).symm.trans
        ((congrArg (sheafifyPresheafHomEquiv J M N (Over.mk f)) hy).trans
          (Fiber.pullbackHom_eq_sheafifyPresheafHomEquiv f z).symm))⟩

/-- Sheafifying the Hom presheaves of a groupoid-valued pseudofunctor preserves
invertibility of all morphisms. -/
instance isGroupoid_prestackification_obj [∀ T : C, IsGroupoid (F.obj (.mk (op T)))]
    (a : LocallyDiscrete Cᵒᵖ) : IsGroupoid ((prestackification J F).obj a) where
  all_isIso {M N} z := by
    -- Hom-sheafification leaves objects unchanged, so both endpoints are in the image.
    obtain ⟨R, hR, h⟩ := StrongTrans.IsLocallyFull.exists_covering_lift
      (η := toPrestackification J F) (J := J) (U := a.as.unop)
      (M := Fiber.obj (J := J) (F := F) M) (N := Fiber.obj (J := J) (F := F) N) z
    refine IsPrestack.isIso_of_isIso_map (F := prestackification J F) hR z fun V f hf ↦ ?_
    obtain ⟨y, hy⟩ := h f hf
    exact (congrArg IsIso hy).mp (by infer_instance)

/-- The comparison with the Hom-sheafification is locally faithful: morphisms of `F` with the same
image in the Hom-sheafification agree locally. -/
instance isLocallyFaithful_toPrestackification :
    (toPrestackification J F).IsLocallyFaithful J where
  exists_covering_map_eq {U M N} y y' hy := by
    have hy' := (Fiber.homEquiv_homMk (J := J) (M := Fiber.mk M) (N := Fiber.mk N) _).symm.trans
      ((congrArg (Fiber.homEquiv (Fiber.mk (J := J) M) (Fiber.mk N)) hy).trans
        (Fiber.homEquiv_homMk (J := J) (M := Fiber.mk M) (N := Fiber.mk N) _))
    rw [GrothendieckTopology.toSheafifySections_app] at hy'
    obtain ⟨R, hR, h⟩ := J.exists_mem_forall_mkIdTerminal_from (Presheaf.equalizerSieve_mem
      (J.over U) (toSheafify (J.over U) (F.presheafHom M N)) (X := op (Over.mk (𝟙 U)))
        (F.presheafHomObjHomEquiv y) (F.presheafHomObjHomEquiv y') hy')
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    have e := h f hf
    rw [Presheaf.equalizerSieve_apply] at e
    exact (F.presheafHom_map_presheafHomObjHomEquiv y _).symm.trans
      (e.trans (F.presheafHom_map_presheafHomObjHomEquiv y' _))

/-- The comparison with the Hom-sheafification is the identity on objects, so it is locally
essentially surjective. -/
instance isLocallyEssSurj_toPrestackification :
    (toPrestackification J F).IsLocallyEssSurj J :=
  StrongTrans.isLocallyEssSurj_of_essSurj _ fun _ ↦ essSurj_toFiber

instance isEquivalence_toPrestackification_app [F.IsPrestack J] (a : LocallyDiscrete Cᵒᵖ) :
    ((toPrestackification J F).app a).toFunctor.IsEquivalence := by
  rw [toPrestackification_app_toFunctor, ← toFiberEquivalence_functor]
  exact (toFiberEquivalence J F a.as.unop).isEquivalence_functor

open scoped Pseudofunctor.StrongTrans in
/-- For a prestack `F`, the strong transformation from `F` to its Hom-sheafification is an
equivalence of pseudofunctors, with components the equivalences `toFiberEquivalence`. -/
def toPrestackificationEquivalence [F.IsPrestack J] :
    Bicategory.Equivalence F (prestackification J F) :=
  (toPrestackification J F).equivalenceOfIsEquivalence

open scoped Pseudofunctor.StrongTrans in
@[simp]
lemma toPrestackificationEquivalence_hom [F.IsPrestack J] :
    (toPrestackificationEquivalence J F).hom = toPrestackification J F := (rfl)

end pseudofunctor

end TauCeti.Stack.Prestackification
