/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.MonoOver
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Automorphisms
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Lattice.Quotient

/-!
# The tower of quotients of a torsor by subgroups

Let `P` be a torsor under a sheaf of groups `G` on a site. For each monomorphism `i : K ⟶ G` of
sheaves of groups, the sheaf of `K`-lattices in `P` is the quotient `P / K`. This file constructs
the maps between these quotients. They are all cases of one construction, `latticeMap κ u`. It takes
a morphism `κ : K ⟶ K'` and a morphism of sheaves `u : P ⟶ R` from a `G`-torsor to a `G'`-torsor
with `u (k • p) = κ k • u p`, and gives the morphism `P / K ⟶ R / K'` with `K · p ↦ K' · u p`. The
image of a lattice `L` is the only `K'`-lattice which contains the images of the sections of `L`.

* For `u = 𝟙 P` and `K ≤ K'` this is the transition map `P / K ⟶ P / K'`, which is locally
  surjective. The transition maps form a functor on the monomorphisms to `G`, the tower of `P`, with
  a cone from `P`.
* Translation by a global section `s` of `G` is an isomorphism `P / K ≅ P / s K s⁻¹`.
* A morphism of `G`-torsors `P ⟶ R` induces a morphism `P / K ⟶ R / K`, functorially. In particular
  the automorphisms of `P` act on `P / K`. This action commutes with the transition maps and with
  translations.
* For `φ : G ⟶ G'` with `φ K ⊆ K'`, extension of the structure group is a morphism from `P / K` to
  the quotient by `K'` of the `G'`-torsor induced from `P`.

## Main definitions

* `CategoryTheory.Sheaf.Torsor.latticeMap κ u hu`, and `CategoryTheory.Sheaf.Torsor.latticeMapIso`
  for isomorphisms `κ` and `u`.
* `CategoryTheory.Sheaf.Torsor.levelTower P`: the tower `K ↦ P / K`, as a functor on the
  monomorphisms to `G`.
* `CategoryTheory.Sheaf.Torsor.levelTowerCone P`: the cone on it with point `P`.
* `CategoryTheory.Sheaf.Torsor.latticeTranslationIso P s`: translation by `s`.
* `CategoryTheory.Sheaf.Torsor.latticeSheafFunctor i`: the functor `P ↦ P / K` on `G`-torsors.
* `CategoryTheory.Sheaf.Torsor.latticeSheafToMap P φ`: extension of the structure group.

## Main results

* `CategoryTheory.Sheaf.Torsor.latticeMap_hom_app_eq_iff`: the image of a lattice is the only one
  containing the images of its sections.
* `CategoryTheory.Sheaf.Torsor.isLocallySurjective_levelTower_map`: the transition maps are locally
  surjective.
* `CategoryTheory.Sheaf.Torsor.latticeMap_comp_latticeMap`: composites of the maps on lattices.
* `CategoryTheory.Sheaf.Torsor.latticeSheafFunctor_map_comp_latticeTranslationIso_hom` and
  `CategoryTheory.Sheaf.Torsor.levelTower_map_comp_latticeSheafFunctor_map`: morphisms of
  `G`-torsors commute with translations and with the transition maps.
* `CategoryTheory.Sheaf.Torsor.latticeTranslationIso_trans` and
  `CategoryTheory.Sheaf.Torsor.levelTower_map_comp_latticeTranslationIso_hom`: composites of
  translations are translations, and translations commute with the transition maps.
* `CategoryTheory.Sheaf.Torsor.levelTower_map_comp_latticeSheafToMap`: extension of the structure
  group commutes with the transition maps.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), §23.3, for the tower of moduli spaces of shtukas, which has this shape.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326.
-/

public noncomputable section

open CategoryTheory Limits Opposite

universe w v u

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K G K' G' K'' G'' : Sheaf J GrpCat.{max u v w}} {i : K ⟶ G} {i' : K' ⟶ G'} {i'' : K'' ⟶ G''}
  [Mono i] [Mono i'] [Mono i''] {P : Torsor G} {R : Torsor G'} {T : Torsor G''}

section LatticeMap

variable (κ : K ⟶ K') (u : P.sheaf ⟶ R.sheaf)
  (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : P.sheaf.obj.obj U),
    u.hom.app U (i.hom.app U k • p) = i'.hom.app U (κ.hom.app U k) • u.hom.app U p)

/-- The morphism `P / K ⟶ R / K'` of sheaves of lattices with `K · p ↦ K' · u p`, for a morphism of
sheaves `u : P ⟶ R` from a `G`-torsor to a `G'`-torsor which is equivariant along `κ : K ⟶ K'`. -/
def latticeMap : latticeSheaf i P ⟶ latticeSheaf i' R :=
  latticeDesc (u ≫ toLatticeSheaf i' R) fun U k p ↦ by
    rw [comp_hom_app_apply, comp_hom_app_apply, eq_comm, toLatticeSheaf_hom_app_eq_iff]
    exact ⟨κ.hom.app U k, (hu U k p).symm⟩

/-- The projections to the sheaves of lattices intertwine `u` and `latticeMap κ u hu`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeMap :
    toLatticeSheaf i P ≫ latticeMap κ u hu = u ≫ toLatticeSheaf i' R :=
  toLatticeSheaf_latticeDesc _ _

/-- The morphism `latticeMap κ u hu` sends the lattice generated by `p` to that generated by
`u p`. -/
@[simp]
lemma latticeMap_hom_app_ofSection {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) :
    (latticeMap κ u hu).hom.app U (Lattice.ofSection i p) =
      Lattice.ofSection i' (u.hom.app U p) := by
  rw [latticeMap, latticeDesc_hom_app_ofSection, comp_hom_app_apply, toLatticeSheaf_hom_app_apply]

/-- The image of a lattice `L` under `latticeMap κ u` contains the images of the sections of `L`. -/
lemma mem_latticeMap_hom_app_carrier {U V : C} (L : Lattice i P U) {f : V ⟶ U}
    {p : P.sheaf.obj.obj (op V)} (hp : p ∈ L.carrier f) :
    u.hom.app (op V) p ∈ Lattice.carrier ((latticeMap κ u hu).hom.app (op U) L) f := by
  have h : (latticeMap κ u hu).hom.app (op V) (L.restrict f) =
      Lattice.restrict ((latticeMap κ u hu).hom.app (op U) L) f :=
    (congrArg _ (latticeSheaf_obj_map_apply i P f.op L).symm).trans <|
      (NatTrans.naturality_apply (latticeMap κ u hu).hom f.op L).trans
        (latticeSheaf_obj_map_apply i' R f.op _)
  refine Lattice.ofSection_eq_restrict_iff.1 (Eq.trans ?_ h)
  rw [← Lattice.ofSection_eq_restrict_iff.2 hp, latticeMap_hom_app_ofSection]

/-- The image of a lattice `L` under `latticeMap κ u` is the only `K'`-lattice which contains the
images of the sections of `L`. -/
lemma latticeMap_hom_app_eq_iff {U : C} (L : Lattice i P U) (L' : Lattice i' R U) :
    (latticeMap κ u hu).hom.app (op U) L = L' ↔
      ∀ ⦃V : C⦄ (f : V ⟶ U), Set.MapsTo (u.hom.app (op V)) (L.carrier f) (L'.carrier f) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl V f p hp
    exact mem_latticeMap_hom_app_carrier κ u hu L hp
  · have : Presheaf.IsLocallySurjective J (toLatticeSheaf i P).hom :=
      isLocallySurjective_toLatticeSheaf i P
    refine Presheaf.ext_of_isLocallySurjective J (toLatticeSheaf i P).hom (Z := latticeSheaf i' R) L
      fun V f p hp ↦ ?_
    replace hp : p ∈ L.carrier f := Lattice.ofSection_eq_restrict_iff.1 <|
      (toLatticeSheaf_hom_app_apply i P p).symm.trans <|
        hp.trans (latticeSheaf_obj_map_apply i P f.op L)
    exact (latticeSheaf_obj_map_apply i' R f.op _).trans <|
      (Lattice.ofSection_eq_restrict_iff.2
        (mem_latticeMap_hom_app_carrier κ u hu L hp)).symm.trans <|
        (Lattice.ofSection_eq_restrict_iff.2 (h f hp)).trans
          (latticeSheaf_obj_map_apply i' R f.op L').symm

/-- If `u` is locally surjective, then so is the induced morphism on sheaves of lattices. -/
instance isLocallySurjective_latticeMap [IsLocallySurjective u] :
    IsLocallySurjective (latticeMap κ u hu) := by
  have : Presheaf.IsLocallySurjective J (u ≫ toLatticeSheaf i' R).hom :=
    isLocallySurjective_comp u (toLatticeSheaf i' R)
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
    (congrArg (·.hom) (toLatticeSheaf_latticeMap κ u hu))

/-- The identity of `P` induces the identity on lattices, for any endomorphism `κ` of `K` along
which it is equivariant. -/
lemma latticeMap_eq_id {κ : K ⟶ K} {u : P.sheaf ⟶ P.sheaf} (h : u = 𝟙 P.sheaf)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : P.sheaf.obj.obj U),
      u.hom.app U (i.hom.app U k • p) = i.hom.app U (κ.hom.app U k) • u.hom.app U p) :
    latticeMap κ u hu = 𝟙 _ :=
  latticeSheaf_hom_ext.{w} (by simp [h])

/-- The composite of the morphisms of sheaves of lattices induced by `u` and by `u'` is the one
induced by any `u''` equal to `u ≫ u'`, for any morphism `κ''` along which it is equivariant. -/
@[reassoc]
lemma latticeMap_comp_latticeMap (κ' : K' ⟶ K'') (u' : R.sheaf ⟶ T.sheaf)
    (hu' : ∀ (U : Cᵒᵖ) (k : K'.obj.obj U) (p : R.sheaf.obj.obj U),
      u'.hom.app U (i'.hom.app U k • p) = i''.hom.app U (κ'.hom.app U k) • u'.hom.app U p)
    {κ'' : K ⟶ K''} {u'' : P.sheaf ⟶ T.sheaf} (h : u ≫ u' = u'')
    (hu'' : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : P.sheaf.obj.obj U),
      u''.hom.app U (i.hom.app U k • p) = i''.hom.app U (κ''.hom.app U k) • u''.hom.app U p) :
    latticeMap κ u hu ≫ latticeMap κ' u' hu' = latticeMap κ'' u'' hu'' :=
  latticeSheaf_hom_ext.{w} (by simp [← h])

end LatticeMap

/-- The isomorphism `P / K ≅ R / K'` with `K · p ↦ K' · u p`, for an isomorphism of sheaves
`u : P ≅ R` which is equivariant along an isomorphism `κ : K ≅ K'`. -/
def latticeMapIso (κ : K ≅ K') (u : P.sheaf ≅ R.sheaf)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : P.sheaf.obj.obj U),
      u.hom.hom.app U (i.hom.app U k • p) =
        i'.hom.app U (κ.hom.hom.app U k) • u.hom.hom.app U p) :
    latticeSheaf i P ≅ latticeSheaf i' R where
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
lemma latticeMapIso_hom (κ : K ≅ K') (u : P.sheaf ≅ R.sheaf)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : P.sheaf.obj.obj U),
      u.hom.hom.app U (i.hom.app U k • p) =
        i'.hom.app U (κ.hom.hom.app U k) • u.hom.hom.app U p) :
    (latticeMapIso κ u hu).hom = latticeMap κ.hom u.hom hu :=
  (rfl)

/-- The projections to the sheaves of lattices intertwine `u.inv` and the inverse of
`latticeMapIso κ u hu`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeMapIso_inv (κ : K ≅ K') (u : P.sheaf ≅ R.sheaf)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : P.sheaf.obj.obj U),
      u.hom.hom.app U (i.hom.app U k • p) =
        i'.hom.app U (κ.hom.hom.app U k) • u.hom.hom.app U p) :
    toLatticeSheaf i' R ≫ (latticeMapIso κ u hu).inv = u.inv ≫ toLatticeSheaf i P := by
  rw [Iso.comp_inv_eq, latticeMapIso_hom, Category.assoc, toLatticeSheaf_latticeMap,
    Iso.inv_hom_id_assoc]

/-- The inverse of `latticeMapIso κ u hu` sends the lattice generated by `p` to that generated by
`u.inv p`. -/
@[simp]
lemma latticeMapIso_inv_hom_app_ofSection (κ : K ≅ K') (u : P.sheaf ≅ R.sheaf)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (p : P.sheaf.obj.obj U),
      u.hom.hom.app U (i.hom.app U k • p) =
        i'.hom.app U (κ.hom.hom.app U k) • u.hom.hom.app U p)
    {U : Cᵒᵖ} (p : R.sheaf.obj.obj U) :
    (latticeMapIso κ u hu).inv.hom.app U (Lattice.ofSection i' p) =
      Lattice.ofSection i (u.inv.hom.app U p) := by
  rw [← toLatticeSheaf_hom_app_apply, ← comp_hom_app_apply, toLatticeSheaf_latticeMapIso_inv,
    comp_hom_app_apply, toLatticeSheaf_hom_app_apply]

variable (P) in
/-- **Translation changes the level by conjugation.** For a global section `s` of `G`, the
isomorphism `P / K ≅ P / s K s⁻¹` with `K · p ↦ (s K s⁻¹) · (s • p)`. The conjugate level is given
by any monomorphism `i₁ : K' ⟶ G` and isomorphism `κ : K ≅ K'` with `i₁ (κ k) = s * i k * s⁻¹`. -/
def latticeTranslationIso {i₁ : K' ⟶ G} [Mono i₁]
    (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k)) :
    latticeSheaf i P ≅ latticeSheaf i₁ P :=
  latticeMapIso κ (P.sheafTranslationIso s) fun U k p ↦ by
    rw [hκ, MulAut.conj_apply, sheafTranslationIso_hom, sheafTranslationHom_hom_app,
      sheafTranslationHom_hom_app, mul_smul, mul_smul, inv_smul_smul]

/-- The projections to the sheaves of lattices intertwine translation by `s` on `P` and
`latticeTranslationIso P s`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeTranslationIso_hom {i₁ : K' ⟶ G} [Mono i₁]
    (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k)) :
    toLatticeSheaf.{w} i P ≫ (latticeTranslationIso.{w} P s κ hκ).hom =
      P.sheafTranslationHom s ≫ toLatticeSheaf.{w} i₁ P := by
  rw [latticeTranslationIso, latticeMapIso_hom, toLatticeSheaf_latticeMap, sheafTranslationIso_hom]

/-- The projections to the sheaves of lattices intertwine translation by `s⁻¹` on `P` and the
inverse of `latticeTranslationIso P s`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeTranslationIso_inv {i₁ : K' ⟶ G} [Mono i₁]
    (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k)) :
    toLatticeSheaf.{w} i₁ P ≫ (latticeTranslationIso.{w} P s κ hκ).inv =
      P.sheafTranslationHom s⁻¹ ≫ toLatticeSheaf.{w} i P := by
  rw [latticeTranslationIso, toLatticeSheaf_latticeMapIso_inv, sheafTranslationIso_inv]

/-- Translation by `s` sends the lattice generated by `p` to that generated by `s • p`. -/
@[simp]
lemma latticeTranslationIso_hom_hom_app_ofSection {i₁ : K' ⟶ G} [Mono i₁]
    (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k))
    {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) :
    (latticeTranslationIso.{w} P s κ hκ).hom.hom.app U (Lattice.ofSection i p) =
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
    {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) :
    (latticeTranslationIso.{w} P s κ hκ).inv.hom.app U (Lattice.ofSection i₁ p) =
      Lattice.ofSection i (GrpCat.sectionsπMonoidHom G.obj U s⁻¹ • p) := by
  rw [latticeTranslationIso, latticeMapIso_inv_hom_app_ofSection, sheafTranslationIso_inv,
    sheafTranslationHom_hom_app]

/-- Translation by `s` sends a `K`-lattice `L` to the only lattice for the conjugate level which
contains the translates by `s` of the sections of `L`. -/
lemma latticeTranslationIso_hom_hom_app_eq_iff {i₁ : K' ⟶ G} [Mono i₁]
    (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k))
    {U : C} (L : Lattice i P U) (L' : Lattice i₁ P U) :
    (latticeTranslationIso.{w} P s κ hκ).hom.hom.app (op U) L = L' ↔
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
    latticeTranslationIso.{w} P 1 κ hκ = Iso.refl _ :=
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
    latticeTranslationIso.{w} P s κ hκ ≪≫ latticeTranslationIso.{w} P t κ' hκ' =
      latticeTranslationIso.{w} P (t * s) κ'' hκ'' :=
  Iso.ext <| latticeSheaf_hom_ext.{w} (by simp)

section Extension

variable (P) in
/-- **Extension of the structure group on lattices.** Let `φ : G ⟶ G'` be a morphism of sheaves of
groups which restricts to `κ : K ⟶ K'`. Then `p ↦ [p, 1]` induces a morphism from the quotient of
`P` by `K` to the quotient by `K'` of the `G'`-torsor `P.map φ`. -/
def latticeSheafToMap (φ : G ⟶ G') (κ : K ⟶ K') (hκ : κ ≫ i' = i ≫ φ) :
    latticeSheaf i P ⟶ latticeSheaf i' (P.map φ) :=
  latticeMap κ (P.toMap φ) fun U k p ↦ by
    rw [P.toMap_smul, ← comp_hom_app_apply, ← comp_hom_app_apply, hκ]

/-- The projections to the sheaves of lattices intertwine `P.toMap φ` and extension of the structure
group. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeSheafToMap (φ : G ⟶ G') (κ : K ⟶ K') (hκ : κ ≫ i' = i ≫ φ) :
    toLatticeSheaf i P ≫ latticeSheafToMap P φ κ hκ = P.toMap φ ≫ toLatticeSheaf i' (P.map φ) :=
  toLatticeSheaf_latticeMap _ _ _

/-- Extension of the structure group sends the lattice generated by `p` to that generated by
`[p, 1]`. -/
@[simp]
lemma latticeSheafToMap_hom_app_ofSection (φ : G ⟶ G') (κ : K ⟶ K') (hκ : κ ≫ i' = i ≫ φ) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) :
    (latticeSheafToMap P φ κ hκ).hom.app U (Lattice.ofSection i p) =
      Lattice.ofSection i' ((P.toMap φ).hom.app U p) :=
  latticeMap_hom_app_ofSection _ _ _ p

/-- Extension of the structure group sends a `K`-lattice `L` in `P` to the only `K'`-lattice in
`P.map φ` which contains the images `[p, 1]` of the sections `p` of `L`. -/
lemma latticeSheafToMap_hom_app_eq_iff (φ : G ⟶ G') (κ : K ⟶ K') (hκ : κ ≫ i' = i ≫ φ) {U : C}
    (L : Lattice i P U) (L' : Lattice i' (P.map φ) U) :
    (latticeSheafToMap P φ κ hκ).hom.app (op U) L = L' ↔
      ∀ ⦃V : C⦄ (f : V ⟶ U), Set.MapsTo ((P.toMap φ).hom.app (op V)) (L.carrier f)
        (L'.carrier f) :=
  latticeMap_hom_app_eq_iff _ _ _ L L'

end Extension

variable (i) in
/-- The functor `P ↦ P / K` from `G`-torsors to sheaves of sets. It is implicitly reducible so that
`simp` can identify its values with the sheaves of lattices when it composes morphisms. -/
@[expose, implicit_reducible, simps obj]
def latticeSheafFunctor : Torsor G ⥤ Sheaf J (Type (max u v w)) where
  obj P := latticeSheaf i P
  map a := latticeMap (𝟙 K) a.hom fun U _ p ↦ a.map_smul U _ p
  map_id _ := latticeMap_eq_id.{w} rfl _
  map_comp _ _ := (latticeMap_comp_latticeMap.{w} _ _ _ _ _ _ rfl _).symm

/-- The projections to the sheaves of lattices are natural in the torsor. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_latticeSheafFunctor_map {Q : Torsor G} (a : P ⟶ Q) :
    toLatticeSheaf.{w} i P ≫ (latticeSheafFunctor.{w} i).map a =
      a.hom ≫ toLatticeSheaf.{w} i Q :=
  toLatticeSheaf_latticeMap (𝟙 K) a.hom fun U _ p ↦ a.map_smul U _ p

/-- The morphism `P / K ⟶ Q / K` induced by a morphism of torsors `a` sends the lattice generated by
`p` to that generated by `a p`. The objects are given explicitly to put the left-hand side in simp
normal form. -/
@[simp]
lemma latticeSheafFunctor_map_hom_app_ofSection {Q : Torsor G} (a : P ⟶ Q) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) :
    (InducedCategory.Hom.hom (X := latticeSheaf i P) (Y := latticeSheaf i Q)
      ((latticeSheafFunctor.{w} i).map a)).app U (Lattice.ofSection i p) =
      Lattice.ofSection i (a.hom.hom.app U p) :=
  latticeMap_hom_app_ofSection (𝟙 K) a.hom (fun U _ p ↦ a.map_smul U _ p) p

/-- The morphism `P / K ⟶ Q / K` induced by a morphism of torsors `a` sends a lattice `L` to the
only `K`-lattice which contains the images under `a` of the sections of `L`. -/
lemma latticeSheafFunctor_map_hom_app_eq_iff {Q : Torsor G} (a : P ⟶ Q) {U : C}
    (L : Lattice i P U) (L' : Lattice i Q U) :
    ((latticeSheafFunctor.{w} i).map a).hom.app (op U) L = L' ↔
      ∀ ⦃V : C⦄ (f : V ⟶ U), Set.MapsTo (a.hom.hom.app (op V)) (L.carrier f) (L'.carrier f) :=
  latticeMap_hom_app_eq_iff (𝟙 K) a.hom (fun U _ p ↦ a.map_smul U _ p) L L'

/-- Morphisms of `G`-torsors commute with translation by a global section of `G` on lattices. -/
@[reassoc]
lemma latticeSheafFunctor_map_comp_latticeTranslationIso_hom {Q : Torsor G} (a : P ⟶ Q)
    {i₁ : K' ⟶ G} [Mono i₁] (s : (G.obj ⋙ forget GrpCat.{max u v w}).sections) (κ : K ≅ K')
    (hκ : ∀ (U : Cᵒᵖ) (k : K.obj.obj U), i₁.hom.app U (κ.hom.hom.app U k) =
      MulAut.conj (GrpCat.sectionsπMonoidHom G.obj U s) (i.hom.app U k)) :
    (latticeSheafFunctor.{w} i).map a ≫ (latticeTranslationIso.{w} Q s κ hκ).hom =
      (latticeTranslationIso.{w} P s κ hκ).hom ≫ (latticeSheafFunctor.{w} i₁).map a :=
  latticeSheaf_hom_ext.{w} (by simp [sheafTranslationHom_naturality_assoc])

/-- For `κ : K ⟶ K'` over `G`, the identity of `P` is equivariant along `κ`. -/
lemma id_hom_app_monoOver_smul {K K' : MonoOver G} (κ : K ⟶ K') (U : Cᵒᵖ)
    (k : K.obj.left.obj.obj U) (p : P.sheaf.obj.obj U) :
    (𝟙 P.sheaf : P.sheaf ⟶ P.sheaf).hom.app U (K.arrow.hom.app U k • p) =
      K'.arrow.hom.app U (κ.hom.left.hom.app U k) •
        (𝟙 P.sheaf : P.sheaf ⟶ P.sheaf).hom.app U p := by
  rw [← comp_hom_app_apply, MonoOver.w]
  simp

variable (P) in
/-- **The tower of quotients of a torsor.** The functor sending a monomorphism `K ⟶ G` to the sheaf
of `K`-lattices in `P`, which is the quotient `P / K`, and an inclusion `K ≤ K'` to the transition
map `P / K ⟶ P / K'`, `K · p ↦ K' · p`. It is implicitly reducible for the same reason as
`latticeSheafFunctor`. -/
@[expose, implicit_reducible, simps obj]
def levelTower : MonoOver G ⥤ Sheaf J (Type (max u v w)) where
  obj K := latticeSheaf K.arrow P
  map κ := latticeMap.{w} κ.hom.left (𝟙 P.sheaf) (id_hom_app_monoOver_smul κ)
  map_id _ := latticeMap_eq_id.{w} rfl _
  map_comp _ _ := (latticeMap_comp_latticeMap.{w} _ _ _ _ _ _ (Category.id_comp _) _).symm

/-- The transition map `P / K ⟶ P / K'` is compatible with the projections from `P`. -/
@[reassoc (attr := simp)]
lemma toLatticeSheaf_levelTower_map {K K' : MonoOver G} (κ : K ⟶ K') :
    toLatticeSheaf.{w} K.arrow P ≫ (levelTower.{w} P).map κ = toLatticeSheaf.{w} K'.arrow P :=
  (toLatticeSheaf_latticeMap κ.hom.left (𝟙 P.sheaf) (id_hom_app_monoOver_smul κ)).trans
    (Category.id_comp _)

/-- The transition map `P / K ⟶ P / K'` sends the lattice generated by `p` to that generated by
`p`. The objects are given explicitly to put the left-hand side in simp normal form. -/
@[simp]
lemma levelTower_map_hom_app_ofSection {K K' : MonoOver G} (κ : K ⟶ K') {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) :
    (InducedCategory.Hom.hom (X := latticeSheaf K.arrow P) (Y := latticeSheaf K'.arrow P)
      ((levelTower.{w} P).map κ)).app U (Lattice.ofSection K.arrow p) =
      Lattice.ofSection K'.arrow p :=
  (latticeMap_hom_app_ofSection κ.hom.left (𝟙 P.sheaf) (id_hom_app_monoOver_smul κ) p).trans <|
    congrArg (Lattice.ofSection K'.arrow)
      (by simp : (𝟙 P.sheaf : P.sheaf ⟶ P.sheaf).hom.app U p = p)

/-- The transition map `P / K ⟶ P / K'` is locally surjective. -/
instance isLocallySurjective_levelTower_map {K K' : MonoOver G} (κ : K ⟶ K') :
    IsLocallySurjective ((levelTower.{w} P).map κ) :=
  isLocallySurjective_latticeMap κ.hom.left (𝟙 P.sheaf) (id_hom_app_monoOver_smul κ)

/-- The transition map `P / K ⟶ P / K'` sends a `K`-lattice `L` to the only `K'`-lattice which
contains `L`. -/
lemma levelTower_map_hom_app_eq_iff {K K' : MonoOver G} (κ : K ⟶ K') {U : C}
    (L : Lattice K.arrow P U) (L' : Lattice K'.arrow P U) :
    ((levelTower.{w} P).map κ).hom.app (op U) L = L' ↔
      ∀ ⦃V : C⦄ (f : V ⟶ U), L.carrier f ⊆ L'.carrier f :=
  (latticeMap_hom_app_eq_iff κ.hom.left (𝟙 P.sheaf) (id_hom_app_monoOver_smul κ) L L').trans
    (by simp [Set.MapsTo, Set.subset_def])

/-- Morphisms of `G`-torsors commute with the transition maps of their towers. -/
@[reassoc]
lemma levelTower_map_comp_latticeSheafFunctor_map {Q : Torsor G} (a : P ⟶ Q) {K K' : MonoOver G}
    (κ : K ⟶ K') : (levelTower.{w} P).map κ ≫ (latticeSheafFunctor.{w} K'.arrow).map a =
      (latticeSheafFunctor.{w} K.arrow).map a ≫ (levelTower.{w} Q).map κ :=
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
    (levelTower.{w} P).map a ≫ (latticeTranslationIso.{w} P s κ₂ hκ₂).hom =
      (latticeTranslationIso.{w} P s κ₁ hκ₁).hom ≫ (levelTower.{w} P).map b :=
  latticeSheaf_hom_ext.{w} (by simp)

/-- **Extension of the structure group is a map of towers.** For levels `K₁ ≤ K₂` of `G` and
`K₁' ≤ K₂'` of `G'` with `φ K₁ ⊆ K₁'` and `φ K₂ ⊆ K₂'`, the morphisms `latticeSheafToMap` commute
with the transition maps. -/
@[reassoc]
lemma levelTower_map_comp_latticeSheafToMap (φ : G ⟶ G') {K₁ K₂ : MonoOver G} (a : K₁ ⟶ K₂)
    {K₁' K₂' : MonoOver G'} (b : K₁' ⟶ K₂') (κ₁ : K₁.obj.left ⟶ K₁'.obj.left)
    (hκ₁ : κ₁ ≫ K₁'.arrow = K₁.arrow ≫ φ) (κ₂ : K₂.obj.left ⟶ K₂'.obj.left)
    (hκ₂ : κ₂ ≫ K₂'.arrow = K₂.arrow ≫ φ) :
    (levelTower.{w} P).map a ≫ latticeSheafToMap P φ κ₂ hκ₂ =
      latticeSheafToMap P φ κ₁ hκ₁ ≫ (levelTower.{w} (P.map φ)).map b :=
  latticeSheaf_hom_ext.{w} (by simp)

variable (P) in
/-- The cone on the tower `levelTower P` with point `P`, given by the projections `P ⟶ P / K`. -/
@[expose, simps]
def levelTowerCone : Cone (levelTower.{w} P) where
  pt := P.sheaf
  π :=
    { app K := toLatticeSheaf K.arrow P
      naturality _ _ κ := (Category.id_comp _).trans (toLatticeSheaf_levelTower_map κ).symm }

end CategoryTheory.Sheaf.Torsor
