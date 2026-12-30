/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.MonoOver
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Lattice.Quotient

/-!
# The tower of quotients by a free action

Let `X` be a sheaf of sets on a site with a free action of a sheaf of groups `G`. For each
monomorphism `i : K ⟶ G` of sheaves of groups, the sheaf of `K`-lattices in `X` is the quotient
`X / K`. This file constructs the maps between these quotients. They are all cases of one
construction, `latticeMap κ u`. It takes a morphism `κ : K ⟶ K'` and a morphism of sheaves
`u : X ⟶ Y`, where `G'` acts freely on `Y`, with `u (k • p) = κ k • u p`, and gives the morphism
`X / K ⟶ Y / K'` with `K · p ↦ K' · u p`. The image of a lattice `L` is the only `K'`-lattice which
contains the images of the sections of `L`.

* For `u = 𝟙 X` and `K ≤ K'` this is the transition map `X / K ⟶ X / K'`, which is locally
  surjective. The transition maps form a functor on the monomorphisms to `G`, the tower of `X`, with
  a cone from `X`.
* Translation by a global section `s` of `G` is an isomorphism `X / K ≅ X / s K s⁻¹`.
* A `G`-equivariant morphism `X ⟶ Y` induces a morphism `X / K ⟶ Y / K`, functorially. In particular
  the automorphisms of `X` act on `X / K`. This action commutes with the transition maps and with
  translations.

Extension of the structure group of a torsor is another case, in
`TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Lattice`.

## Main definitions

* `CategoryTheory.Sheaf.MulActionSheaf.latticeMap κ u hu`, and
  `CategoryTheory.Sheaf.MulActionSheaf.latticeMapIso` for isomorphisms `κ` and `u`.
* `CategoryTheory.Sheaf.MulActionSheaf.levelTower X`: the tower `K ↦ X / K`, as a functor on the
  monomorphisms to `G`.
* `CategoryTheory.Sheaf.MulActionSheaf.levelTowerCone X`: the cone on it with point `X`.
* `CategoryTheory.Sheaf.MulActionSheaf.latticeTranslationIso X s`: translation by `s`.
* `CategoryTheory.Sheaf.MulActionSheaf.latticeSheafMap i a`: the morphism `X / K ⟶ Y / K` induced by
  a `G`-equivariant morphism `a : X ⟶ Y`.

## Main results

* `CategoryTheory.Sheaf.MulActionSheaf.latticeMap_hom_app_eq_iff`: the image of a lattice is the
  only one containing the images of its sections.
* `CategoryTheory.Sheaf.MulActionSheaf.isLocallySurjective_levelTower_map`: the transition maps are
  locally surjective.
* `CategoryTheory.Sheaf.MulActionSheaf.latticeMap_comp_latticeMap`: composites of the maps on
  lattices.
* `CategoryTheory.Sheaf.MulActionSheaf.latticeSheafMap_comp_latticeTranslationIso_hom` and
  `CategoryTheory.Sheaf.MulActionSheaf.levelTower_map_comp_latticeSheafMap`: equivariant morphisms
  commute with translations and with the transition maps.
* `CategoryTheory.Sheaf.MulActionSheaf.latticeTranslationIso_trans` and
  `CategoryTheory.Sheaf.MulActionSheaf.levelTower_map_comp_latticeTranslationIso_hom`: composites of
  translations are translations, and translations commute with the transition maps.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), §23.3, for the tower of moduli spaces of shtukas, which has this shape.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326.
-/

public noncomputable section

open CategoryTheory Limits Opposite

universe w v u

namespace CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K G K' G' K'' G'' : Sheaf J GrpCat.{max u v w}} {i : K ⟶ G} {i' : K' ⟶ G'} {i'' : K'' ⟶ G''}
  [Mono i] [Mono i'] [Mono i''] {X : MulActionSheaf G}
  [∀ U, IsCancelSMul (G.obj.obj U) (X.sheaf.obj.obj U)] {Y : MulActionSheaf G'}
  [∀ U, IsCancelSMul (G'.obj.obj U) (Y.sheaf.obj.obj U)] {Z : MulActionSheaf G''}
  [∀ U, IsCancelSMul (G''.obj.obj U) (Z.sheaf.obj.obj U)]

section LatticeMap

variable (κ : K ⟶ K') (u : X.sheaf ⟶ Y.sheaf)
  (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : X.sheaf.obj.obj U),
    u.hom.app U (i.hom.app U k • p) = i'.hom.app U (κ.hom.app U k) • u.hom.app U p)

/-- The morphism `X / K ⟶ Y / K'` of sheaves of lattices with `K · p ↦ K' · u p`, for a morphism of
sheaves `u : X ⟶ Y` which is equivariant along `κ : K ⟶ K'`. -/
def latticeMap : latticeSheaf i X ⟶ latticeSheaf i' Y :=
  latticeDesc (u ≫ toLatticeSheaf i' Y) fun U k p ↦ by
    rw [comp_hom_app_apply, comp_hom_app_apply, eq_comm, toLatticeSheaf_hom_app_eq_iff]
    exact ⟨κ.hom.app U k, (hu U k p).symm⟩

/-- The projections to the sheaves of lattices intertwine `u` and `latticeMap κ u hu`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeMap :
    toLatticeSheaf i X ≫ latticeMap κ u hu = u ≫ toLatticeSheaf i' Y :=
  toLatticeSheaf_latticeDesc _ _

/-- The morphism `latticeMap κ u hu` sends the lattice generated by `p` to that generated by
`u p`. -/
@[simp]
lemma latticeMap_hom_app_ofSection {U : Cᵒᵖ} (p : X.sheaf.obj.obj U) :
    (latticeMap κ u hu).hom.app U (Lattice.ofSection i p) =
      Lattice.ofSection i' (u.hom.app U p) := by
  rw [latticeMap, latticeDesc_hom_app_ofSection, comp_hom_app_apply, toLatticeSheaf_hom_app_apply]

/-- The image of a lattice `L` under `latticeMap κ u` contains the images of the sections of `L`. -/
lemma mem_latticeMap_hom_app_carrier {U V : C} (L : Lattice i X U) {f : V ⟶ U}
    {p : X.sheaf.obj.obj (op V)} (hp : p ∈ L.carrier f) :
    u.hom.app (op V) p ∈ Lattice.carrier ((latticeMap κ u hu).hom.app (op U) L) f := by
  have h := (latticeSheaf_hom_app_restrict (latticeMap κ u hu) f L).trans
    (latticeSheaf_obj_map_apply i' Y f.op _)
  refine Lattice.ofSection_eq_restrict_iff.1 (Eq.trans ?_ h)
  rw [← Lattice.ofSection_eq_restrict_iff.2 hp, latticeMap_hom_app_ofSection]

/-- The image of a lattice `L` under `latticeMap κ u` is the only `K'`-lattice which contains the
images of the sections of `L`. -/
lemma latticeMap_hom_app_eq_iff {U : C} (L : Lattice i X U) (L' : Lattice i' Y U) :
    (latticeMap κ u hu).hom.app (op U) L = L' ↔
      ∀ ⦃V : C⦄ (f : V ⟶ U), Set.MapsTo (u.hom.app (op V)) (L.carrier f) (L'.carrier f) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl V f p hp
    exact mem_latticeMap_hom_app_carrier κ u hu L hp
  · have : Presheaf.IsLocallySurjective J (toLatticeSheaf i X).hom :=
      isLocallySurjective_toLatticeSheaf i X
    refine Presheaf.ext_of_isLocallySurjective J (toLatticeSheaf i X).hom (Z := latticeSheaf i' Y) L
      fun V f p hp ↦ ?_
    replace hp : p ∈ L.carrier f := toLatticeSheaf_hom_app_eq_map_iff.1 hp
    exact (toLatticeSheaf_hom_app_eq_map_iff.2
      (mem_latticeMap_hom_app_carrier κ u hu L hp)).symm.trans <|
        toLatticeSheaf_hom_app_eq_map_iff.2 (h f hp)

/-- If `u` is locally surjective, then so is the induced morphism on sheaves of lattices. -/
instance isLocallySurjective_latticeMap [IsLocallySurjective u] :
    IsLocallySurjective (latticeMap κ u hu) := by
  have : Presheaf.IsLocallySurjective J (u ≫ toLatticeSheaf i' Y).hom :=
    isLocallySurjective_comp u (toLatticeSheaf i' Y)
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
    (congrArg (·.hom) (toLatticeSheaf_latticeMap κ u hu))

/-- The identity of `X` induces the identity on lattices, for any endomorphism `κ` of `K` along
which it is equivariant. -/
lemma latticeMap_eq_id {κ : K ⟶ K} {u : X.sheaf ⟶ X.sheaf} (h : u = 𝟙 X.sheaf)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : X.sheaf.obj.obj U),
      u.hom.app U (i.hom.app U k • p) = i.hom.app U (κ.hom.app U k) • u.hom.app U p) :
    latticeMap κ u hu = 𝟙 _ :=
  latticeSheaf_hom_ext.{w} (by simp [h])

/-- The composite of the morphisms of sheaves of lattices induced by `u` and by `u'` is the one
induced by any `u''` equal to `u ≫ u'`, for any morphism `κ''` along which it is equivariant. -/
@[reassoc]
lemma latticeMap_comp_latticeMap (κ' : K' ⟶ K'') (u' : Y.sheaf ⟶ Z.sheaf)
    (hu' : ∀ (U : Cᵒᵖ) (k : K'.obj.obj U) (p : Y.sheaf.obj.obj U),
      u'.hom.app U (i'.hom.app U k • p) = i''.hom.app U (κ'.hom.app U k) • u'.hom.app U p)
    {κ'' : K ⟶ K''} {u'' : X.sheaf ⟶ Z.sheaf} (h : u ≫ u' = u'')
    (hu'' : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : X.sheaf.obj.obj U),
      u''.hom.app U (i.hom.app U k • p) = i''.hom.app U (κ''.hom.app U k) • u''.hom.app U p) :
    latticeMap κ u hu ≫ latticeMap κ' u' hu' = latticeMap κ'' u'' hu'' :=
  latticeSheaf_hom_ext.{w} (by simp [← h])

end LatticeMap

/-- The isomorphism `X / K ≅ Y / K'` with `K · p ↦ K' · u p`, for an isomorphism of sheaves
`u : X ≅ Y` which is equivariant along an isomorphism `κ : K ≅ K'`. -/
def latticeMapIso (κ : K ≅ K') (u : X.sheaf ≅ Y.sheaf)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : X.sheaf.obj.obj U),
      u.hom.hom.app U (i.hom.app U k • p) =
        i'.hom.app U (κ.hom.hom.app U k) • u.hom.hom.app U p) :
    latticeSheaf i X ≅ latticeSheaf i' Y where
  hom := latticeMap κ.hom u.hom hu
  inv := latticeMap κ.inv u.inv fun U k p ↦ by
    have hκ : κ.hom.hom.app U (κ.inv.hom.app U k) = k := by
      simp [← comp_hom_app_apply]
    have hu₁ (q) : u.inv.hom.app U (u.hom.hom.app U q) = q := by
      simp [← comp_hom_app_apply]
    have hu₂ : u.hom.hom.app U (u.inv.hom.app U p) = p := by
      simp [← comp_hom_app_apply]
    rw [← hu₁ (_ • _), hu, hκ, hu₂]
  hom_inv_id := latticeSheaf_hom_ext.{w} (by simp)
  inv_hom_id := latticeSheaf_hom_ext.{w} (by simp)

/-- The isomorphism `latticeMapIso κ u hu` is `latticeMap κ.hom u.hom hu`. -/
@[simp]
lemma latticeMapIso_hom (κ : K ≅ K') (u : X.sheaf ≅ Y.sheaf)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : X.sheaf.obj.obj U),
      u.hom.hom.app U (i.hom.app U k • p) =
        i'.hom.app U (κ.hom.hom.app U k) • u.hom.hom.app U p) :
    (latticeMapIso κ u hu).hom = latticeMap κ.hom u.hom hu :=
  (rfl)

/-- A section `p` of `X` belongs to a lattice `L` if and only if `u p` belongs to the image of `L`
under `latticeMapIso κ u hu`. -/
lemma mem_latticeMapIso_hom_hom_app_carrier_iff (κ : K ≅ K') (u : X.sheaf ≅ Y.sheaf)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : X.sheaf.obj.obj U),
      u.hom.hom.app U (i.hom.app U k • p) =
        i'.hom.app U (κ.hom.hom.app U k) • u.hom.hom.app U p)
    {U V : C} (L : Lattice i X U) {f : V ⟶ U} {p : X.sheaf.obj.obj (op V)} :
    u.hom.hom.app (op V) p ∈ Lattice.carrier ((latticeMapIso κ u hu).hom.hom.app (op U) L) f ↔
      p ∈ L.carrier f := by
  refine ⟨fun h ↦ ?_, mem_latticeMap_hom_app_carrier κ.hom u.hom hu L⟩
  have hinj : Function.Injective ((latticeMapIso κ u hu).hom.hom.app (op V)) :=
    injective_app_of_mono (latticeMapIso κ u hu).hom (op V)
  exact Lattice.ofSection_eq_restrict_iff.1 <| hinj <|
    (latticeMap_hom_app_ofSection κ.hom u.hom hu p).trans <|
      (Lattice.ofSection_eq_restrict_iff.2 h).trans <|
        ((latticeSheaf_hom_app_restrict _ f L).trans (latticeSheaf_obj_map_apply i' Y f.op _)).symm

/-- The projections to the sheaves of lattices intertwine `u.inv` and the inverse of
`latticeMapIso κ u hu`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeMapIso_inv (κ : K ≅ K') (u : X.sheaf ≅ Y.sheaf)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : X.sheaf.obj.obj U),
      u.hom.hom.app U (i.hom.app U k • p) =
        i'.hom.app U (κ.hom.hom.app U k) • u.hom.hom.app U p) :
    toLatticeSheaf i' Y ≫ (latticeMapIso κ u hu).inv = u.inv ≫ toLatticeSheaf i X := by
  rw [Iso.comp_inv_eq, latticeMapIso_hom, Category.assoc, toLatticeSheaf_latticeMap,
    Iso.inv_hom_id_assoc]

/-- The inverse of `latticeMapIso κ u hu` sends the lattice generated by `p` to that generated by
`u.inv p`. -/
@[simp]
lemma latticeMapIso_inv_hom_app_ofSection (κ : K ≅ K') (u : X.sheaf ≅ Y.sheaf)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : X.sheaf.obj.obj U),
      u.hom.hom.app U (i.hom.app U k • p) =
        i'.hom.app U (κ.hom.hom.app U k) • u.hom.hom.app U p)
    {U : Cᵒᵖ} (p : Y.sheaf.obj.obj U) :
    (latticeMapIso κ u hu).inv.hom.app U (Lattice.ofSection i' p) =
      Lattice.ofSection i (u.inv.hom.app U p) := by
  rw [← toLatticeSheaf_hom_app_apply, ← comp_hom_app_apply, toLatticeSheaf_latticeMapIso_inv,
    comp_hom_app_apply, toLatticeSheaf_hom_app_apply]

variable (X) in
/-- **Translation changes the level by conjugation.** For a global section `s` of `G`, the
isomorphism `X / K ≅ X / s K s⁻¹` with `K · p ↦ (s K s⁻¹) · (s • p)`. The conjugate level is given
by any monomorphism `i₁ : K' ⟶ G` and isomorphism `κ : K ≅ K'` with `i₁ (κ k) = s * i k * s⁻¹`. -/
def latticeTranslationIso {i₁ : K' ⟶ G} [Mono i₁]
    (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k)) :
    latticeSheaf i X ≅ latticeSheaf i₁ X :=
  latticeMapIso κ (X.sheafTranslationIso s) fun U k p ↦ by
    rw [hκ, MulAut.conj_apply, sheafTranslationIso_hom, sheafTranslationHom_hom_app,
      sheafTranslationHom_hom_app, mul_smul, mul_smul, inv_smul_smul]

/-- The projections to the sheaves of lattices intertwine translation by `s` on `X` and
`latticeTranslationIso X s`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeTranslationIso_hom {i₁ : K' ⟶ G} [Mono i₁]
    (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k)) :
    toLatticeSheaf.{w} i X ≫ (latticeTranslationIso.{w} X s κ hκ).hom =
      X.sheafTranslationHom s ≫ toLatticeSheaf.{w} i₁ X := by
  rw [latticeTranslationIso, latticeMapIso_hom, toLatticeSheaf_latticeMap, sheafTranslationIso_hom]

/-- The projections to the sheaves of lattices intertwine translation by `s⁻¹` on `X` and the
inverse of `latticeTranslationIso X s`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeTranslationIso_inv {i₁ : K' ⟶ G} [Mono i₁]
    (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k)) :
    toLatticeSheaf.{w} i₁ X ≫ (latticeTranslationIso.{w} X s κ hκ).inv =
      X.sheafTranslationHom s⁻¹ ≫ toLatticeSheaf.{w} i X := by
  rw [latticeTranslationIso, toLatticeSheaf_latticeMapIso_inv, sheafTranslationIso_inv]

/-- Translation by `s` sends the lattice generated by `p` to that generated by `s • p`. -/
@[simp]
lemma latticeTranslationIso_hom_hom_app_ofSection {i₁ : K' ⟶ G} [Mono i₁]
    (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k))
    {U : Cᵒᵖ} (p : X.sheaf.obj.obj U) :
    (latticeTranslationIso.{w} X s κ hκ).hom.hom.app U (Lattice.ofSection i p) =
      Lattice.ofSection i₁ (GrpCat.sectionsπMonoidHom G.obj U s • p) := by
  rw [latticeTranslationIso, latticeMapIso_hom, latticeMap_hom_app_ofSection,
    sheafTranslationIso_hom, sheafTranslationHom_hom_app]

/-- The inverse of translation by `s` sends the lattice generated by `p` to that generated by
`s⁻¹ • p`. -/
@[simp]
lemma latticeTranslationIso_inv_hom_app_ofSection {i₁ : K' ⟶ G} [Mono i₁]
    (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k))
    {U : Cᵒᵖ} (p : X.sheaf.obj.obj U) :
    (latticeTranslationIso.{w} X s κ hκ).inv.hom.app U (Lattice.ofSection i₁ p) =
      Lattice.ofSection i (GrpCat.sectionsπMonoidHom G.obj U s⁻¹ • p) := by
  rw [latticeTranslationIso, latticeMapIso_inv_hom_app_ofSection, sheafTranslationIso_inv,
    sheafTranslationHom_hom_app]

/-- Translation by `s` sends a `K`-lattice `L` to the only lattice for the conjugate level which
contains the translates by `s` of the sections of `L`. -/
lemma latticeTranslationIso_hom_hom_app_eq_iff {i₁ : K' ⟶ G} [Mono i₁]
    (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k))
    {U : C} (L : Lattice i X U) (L' : Lattice i₁ X U) :
    (latticeTranslationIso.{w} X s κ hκ).hom.hom.app (op U) L = L' ↔
      ∀ ⦃V : C⦄ (f : V ⟶ U), Set.MapsTo (GrpCat.sectionsπMonoidHom G.obj (op V) s • ·)
        (L.carrier f) (L'.carrier f) := by
  rw [latticeTranslationIso, latticeMapIso_hom, latticeMap_hom_app_eq_iff]
  simp only [sheafTranslationIso_hom, Set.MapsTo, sheafTranslationHom_hom_app]

/-- Translation by the unit section is the identity, for any automorphism `κ` of `K` along which it
is defined. -/
@[simp]
lemma latticeTranslationIso_one (κ : K ≅ K)
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U 1) (i.hom.app U k)) :
    latticeTranslationIso.{w} X 1 κ hκ = Iso.refl _ :=
  Iso.ext <| latticeSheaf_hom_ext.{w} (by simp)

/-- Translation by `s` and then by `t` is translation by `t * s`, for any isomorphism `κ''` along
which the latter is defined. -/
lemma latticeTranslationIso_trans {i₁ : K' ⟶ G} [Mono i₁] {i₂ : K'' ⟶ G} [Mono i₂]
    (s t : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k)) (κ' : K' ≅ K'')
    (hκ' : ∀ (U : Cᵒᵖ) (k : K'.obj.obj U), i₂.hom.app U (κ'.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U t) (i₁.hom.app U k)) (κ'' : K ≅ K'')
    (hκ'' : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₂.hom.app U (κ''.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U (t * s)) (i.hom.app U k)) :
    latticeTranslationIso.{w} X s κ hκ ≪≫ latticeTranslationIso.{w} X t κ' hκ' =
      latticeTranslationIso.{w} X (t * s) κ'' hκ'' :=
  Iso.ext <| latticeSheaf_hom_ext.{w} (by simp)

section LatticeSheafMap

variable {Y : MulActionSheaf G} [∀ U, IsCancelSMul (G.obj.obj U) (Y.sheaf.obj.obj U)]

variable (i) in
/-- The morphism `X / K ⟶ Y / K` induced by a `G`-equivariant morphism `X ⟶ Y`. It is functorial by
`latticeSheafMap_id` and `latticeSheafMap_comp`. -/
def latticeSheafMap (a : X ⟶ Y) : latticeSheaf i X ⟶ latticeSheaf i Y :=
  latticeMap (𝟙 K) a.hom fun U _ p ↦ a.map_smul U _ p

/-- The morphism `latticeSheafMap i a` is the case `κ = 𝟙 K` of `latticeMap`. -/
lemma latticeSheafMap_eq_latticeMap (a : X ⟶ Y) :
    latticeSheafMap.{w} i a = latticeMap.{w} (𝟙 K) a.hom fun U _ p ↦ a.map_smul U _ p :=
  (rfl)

/-- The projections to the sheaves of lattices are natural in the sheaf with an action of `G`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeSheafMap (a : X ⟶ Y) :
    toLatticeSheaf.{w} i X ≫ latticeSheafMap.{w} i a = a.hom ≫ toLatticeSheaf.{w} i Y :=
  toLatticeSheaf_latticeMap (𝟙 K) a.hom fun U _ p ↦ a.map_smul U _ p

/-- The identity of `X` induces the identity on lattices. -/
@[simp]
lemma latticeSheafMap_id : latticeSheafMap.{w} i (𝟙 X) = 𝟙 _ :=
  latticeMap_eq_id.{w} rfl _

/-- Composites of equivariant morphisms induce composites on lattices. -/
@[reassoc, simp]
lemma latticeSheafMap_comp {Z : MulActionSheaf G}
    [∀ U, IsCancelSMul (G.obj.obj U) (Z.sheaf.obj.obj U)] (a : X ⟶ Y) (b : Y ⟶ Z) :
    latticeSheafMap.{w} i (a ≫ b) = latticeSheafMap.{w} i a ≫ latticeSheafMap.{w} i b :=
  (latticeMap_comp_latticeMap.{w} _ _ _ _ _ _ rfl _).symm

/-- The morphism `X / K ⟶ Y / K` induced by an equivariant morphism `a` sends the lattice generated
by `p` to that generated by `a p`. -/
@[simp]
lemma latticeSheafMap_hom_app_ofSection (a : X ⟶ Y) {U : Cᵒᵖ} (p : X.sheaf.obj.obj U) :
    (latticeSheafMap.{w} i a).hom.app U (Lattice.ofSection i p) =
      Lattice.ofSection i (a.hom.hom.app U p) :=
  latticeMap_hom_app_ofSection (𝟙 K) a.hom (fun U _ p ↦ a.map_smul U _ p) p

/-- The morphism `X / K ⟶ Y / K` induced by an equivariant morphism `a` sends a lattice `L` to the
only `K`-lattice which contains the images under `a` of the sections of `L`. -/
lemma latticeSheafMap_hom_app_eq_iff (a : X ⟶ Y) {U : C} (L : Lattice i X U) (L' : Lattice i Y U) :
    (latticeSheafMap.{w} i a).hom.app (op U) L = L' ↔
      ∀ ⦃V : C⦄ (f : V ⟶ U), Set.MapsTo (a.hom.hom.app (op V)) (L.carrier f) (L'.carrier f) :=
  latticeMap_hom_app_eq_iff (𝟙 K) a.hom (fun U _ p ↦ a.map_smul U _ p) L L'

/-- Equivariant morphisms commute with translation by a global section of `G` on lattices. -/
@[reassoc]
lemma latticeSheafMap_comp_latticeTranslationIso_hom (a : X ⟶ Y) {i₁ : K' ⟶ G} [Mono i₁]
    (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k)) :
    latticeSheafMap.{w} i a ≫ (latticeTranslationIso.{w} Y s κ hκ).hom =
      (latticeTranslationIso.{w} X s κ hκ).hom ≫ latticeSheafMap.{w} i₁ a :=
  latticeSheaf_hom_ext.{w} (by simp [sheafTranslationHom_naturality_assoc])

end LatticeSheafMap

/-- A morphism `κ : K ⟶ K'` over `G` does not change the image in `G` of a section of `K`. -/
lemma monoOver_arrow_hom_app_hom_left {G : Sheaf J GrpCat.{w}} {K K' : MonoOver G} (κ : K ⟶ K')
    (U : Cᵒᵖ) (k : K.obj.left.obj.obj U) :
    K'.arrow.hom.app U (κ.hom.left.hom.app U k) = K.arrow.hom.app U k := by
  rw [← comp_hom_app_apply, MonoOver.w]

omit [∀ U, IsCancelSMul (G.obj.obj U) (X.sheaf.obj.obj U)] in
/-- For `κ : K ⟶ K'` over `G`, the identity of `X` is equivariant along `κ`. -/
lemma id_hom_app_monoOver_smul {K K' : MonoOver G} (κ : K ⟶ K') (U : Cᵒᵖ)
    (k : K.obj.left.obj.obj U) (p : X.sheaf.obj.obj U) :
    (𝟙 X.sheaf : X.sheaf ⟶ X.sheaf).hom.app U (K.arrow.hom.app U k • p) =
      K'.arrow.hom.app U (κ.hom.left.hom.app U k) •
        (𝟙 X.sheaf : X.sheaf ⟶ X.sheaf).hom.app U p := by
  rw [monoOver_arrow_hom_app_hom_left]
  simp

variable (X) in
/-- **The tower of quotients by a free action.** The functor sending a monomorphism `K ⟶ G` to the
sheaf of `K`-lattices in `X`, which is the quotient `X / K`, and an inclusion `K ≤ K'` to the
transition map `X / K ⟶ X / K'`, `K · p ↦ K' · p`. It is implicitly reducible so that `simp` can
identify its values with the sheaves of lattices when it composes morphisms. -/
@[expose, implicit_reducible, simps obj]
def levelTower : MonoOver G ⥤ Sheaf J (Type (max u v w)) where
  obj K := latticeSheaf K.arrow X
  map κ := latticeMap.{w} κ.hom.left (𝟙 X.sheaf) (id_hom_app_monoOver_smul κ)
  map_id _ := latticeMap_eq_id.{w} rfl _
  map_comp _ _ := (latticeMap_comp_latticeMap.{w} _ _ _ _ _ _ (Category.id_comp _) _).symm

/-- The transition map `X / K ⟶ X / K'` is compatible with the projections from `X`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_levelTower_map {K K' : MonoOver G} (κ : K ⟶ K') :
    toLatticeSheaf.{w} K.arrow X ≫ (levelTower.{w} X).map κ = toLatticeSheaf.{w} K'.arrow X :=
  (toLatticeSheaf_latticeMap κ.hom.left (𝟙 X.sheaf) (id_hom_app_monoOver_smul κ)).trans
    (Category.id_comp _)

/-- The transition map `X / K ⟶ X / K'` sends the lattice generated by `p` to that generated by
`p`. The objects are given explicitly to put the left-hand side in simp normal form. -/
@[simp]
lemma levelTower_map_hom_app_ofSection {K K' : MonoOver G} (κ : K ⟶ K') {U : Cᵒᵖ}
    (p : X.sheaf.obj.obj U) :
    (InducedCategory.Hom.hom (X := latticeSheaf K.arrow X) (Y := latticeSheaf K'.arrow X)
      ((levelTower.{w} X).map κ)).app U (Lattice.ofSection K.arrow p) =
      Lattice.ofSection K'.arrow p :=
  (latticeMap_hom_app_ofSection κ.hom.left (𝟙 X.sheaf) (id_hom_app_monoOver_smul κ) p).trans <|
    congrArg (Lattice.ofSection K'.arrow)
      (by simp : (𝟙 X.sheaf : X.sheaf ⟶ X.sheaf).hom.app U p = p)

/-- The transition map `X / K ⟶ X / K'` is locally surjective. -/
instance isLocallySurjective_levelTower_map {K K' : MonoOver G} (κ : K ⟶ K') :
    IsLocallySurjective ((levelTower.{w} X).map κ) :=
  isLocallySurjective_latticeMap κ.hom.left (𝟙 X.sheaf) (id_hom_app_monoOver_smul κ)

/-- The transition map `X / K ⟶ X / K'` sends a `K`-lattice `L` to the only `K'`-lattice which
contains `L`. -/
lemma levelTower_map_hom_app_eq_iff {K K' : MonoOver G} (κ : K ⟶ K') {U : C}
    (L : Lattice K.arrow X U) (L' : Lattice K'.arrow X U) :
    ((levelTower.{w} X).map κ).hom.app (op U) L = L' ↔
      ∀ ⦃V : C⦄ (f : V ⟶ U), L.carrier f ⊆ L'.carrier f :=
  (latticeMap_hom_app_eq_iff κ.hom.left (𝟙 X.sheaf) (id_hom_app_monoOver_smul κ) L L').trans
    (by simp [Set.MapsTo, Set.subset_def])

/-- Equivariant morphisms commute with the transition maps of the towers. -/
@[reassoc]
lemma levelTower_map_comp_latticeSheafMap {Y : MulActionSheaf G}
    [∀ U, IsCancelSMul (G.obj.obj U) (Y.sheaf.obj.obj U)] (a : X ⟶ Y) {K K' : MonoOver G}
    (κ : K ⟶ K') : (levelTower.{w} X).map κ ≫ latticeSheafMap.{w} K'.arrow a =
      latticeSheafMap.{w} K.arrow a ≫ (levelTower.{w} Y).map κ :=
  latticeSheaf_hom_ext.{w} (by simp)

/-- Translation by a global section of `G` commutes with the transition maps of the tower. The
conjugates of the levels `K₁ ≤ K₂` are `K₁' ≤ K₂'`. -/
@[reassoc]
lemma levelTower_map_comp_latticeTranslationIso_hom {K₁ K₂ K₁' K₂' : MonoOver G} (a : K₁ ⟶ K₂)
    (b : K₁' ⟶ K₂') (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections)
    (κ₁ : K₁.obj.left ≅ K₁'.obj.left)
    (hκ₁ : ∀ (U : Cᵒᵖ) (k : K₁.obj.left.obj.obj U), K₁'.arrow.hom.app U (κ₁.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (K₁.arrow.hom.app U k))
    (κ₂ : K₂.obj.left ≅ K₂'.obj.left)
    (hκ₂ : ∀ (U : Cᵒᵖ) (k : K₂.obj.left.obj.obj U), K₂'.arrow.hom.app U (κ₂.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (K₂.arrow.hom.app U k)) :
    (levelTower.{w} X).map a ≫ (latticeTranslationIso.{w} X s κ₂ hκ₂).hom =
      (latticeTranslationIso.{w} X s κ₁ hκ₁).hom ≫ (levelTower.{w} X).map b :=
  latticeSheaf_hom_ext.{w} (by simp)

variable (X) in
/-- The cone on the tower `levelTower X` with point `X`, given by the projections `X ⟶ X / K`. -/
@[expose, simps]
def levelTowerCone : Cone (levelTower.{w} X) where
  pt := X.sheaf
  π :=
    { app K := toLatticeSheaf K.arrow X
      naturality _ _ κ := (Category.id_comp _).trans (toLatticeSheaf_levelTower_map κ).symm }

end CategoryTheory.Sheaf.MulActionSheaf
