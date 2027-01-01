/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Lattice.Map
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Bitorsor.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap.Basic

import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.Data.Set.Function
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Lattice.Carrier
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.Subsheaf

/-!
# Lattices and torsors with an equivariant map

Let `i : K ⟶ G` be a morphism of sheaves of groups on a site. Let `G` act on a sheaf `X`.
A torsor under `K` on the slice over `U`, with an equivariant map to `X` restricted along `i`
that is monic on underlying presheaves, determines a lattice in `X` over `U`.
The sections of the lattice are precisely the images of sections of the torsor, even when the
torsor has no section over `U`.

Conversely, if the restricted action of `K` on `X` is free on sections, the sections of a lattice
form such a torsor. Hence lattices in `X` over `U` classify `K`-torsors over `U` with an
equivariant map to `X`, without a choice of a section.

## Main declarations

* `imageLatticeOfMono` gives the lattice of a single monic map.
* For a restricted action free on sections, `imageLattice` applies this construction to
  every torsor map. This gives `imageLatticeFunctor` to the discrete category of lattices.
* `imageLatticeOfMono_overMapPullback_obj` gives compatibility with restriction to a smaller
  slice for each monic map. `imageLattice_overMapPullback_obj` specializes it to free actions.
* `latticeMap_hom_app_imageLattice` gives compatibility with a map equivariant for the
  restricted actions. Here the group maps are monic, the ambient actions are free and the
  values lie in a universe containing the site. `latticeSheafMap_hom_app_imageLattice`
  specializes this to an equivariant map for the ambient group.
* `mem_latticeSheafMap_twistMap_imageLattice_carrier_iff` describes transport for a bitorsor.
  Under the hypotheses for lattice transport, with weak sheafification of sets and the
  locally bijective criterion, its automorphism bitorsor case gives the change of source
  for frames.
* `Lattice.toTorsorWithMap` is the torsor of sections of a lattice with its inclusion, for a
  restricted action free on sections. Under the same hypothesis,
  `TorsorWithMap.imageLatticeEquivalence` is the equivalence with functor `imageLatticeFunctor`
  and inverse `Lattice.toTorsorWithMap`, and `Lattice.toTorsorWithMapRestrictIso` gives
  compatibility with restriction to a smaller slice.
* `Lattice.toTorsorWithMapSectionsEquiv` identifies the sections of this torsor over `f : V ⟶ U`
  with `L.carrier f`. The simp lemmas after it compute the map to `X`, the action, the restriction
  maps and both directions of `Lattice.toTorsorWithMapRestrictIso` on these sections.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Proposition 23.3.3
  and Remark 23.3.4, p. 220, for lattices in the generic trivialization torsor.
* The Stacks Project, [Tag 04UV](https://stacks.math.columbia.edu/tag/04UV), for the description
  of the quotient stack by torsors with a map.
-/

public noncomputable section

open Opposite

universe w v u

namespace CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {U V : C}

/-- Postcomposition acts on the image of each torsor section by the given map on sections. -/
private lemma map_obj_hom_hom_hom_app {K : Sheaf J GrpCat.{w}} {Z Z' : MulActionSheaf K}
    (A : TorsorWithMap Z U) (a : Z ⟶ Z') (f : V ⟶ U)
    (p : A.left.sheaf.obj.obj (op (Over.mk f))) :
    ((CostructuredArrow.map ((overFunctor U).map a)).obj A).hom.hom.hom.app (op (Over.mk f)) p =
      a.hom.hom.app (op V) (A.hom.hom.hom.app (op (Over.mk f)) p) :=
  Sheaf.comp_hom_app_apply A.hom.hom ((overFunctor U).map a).hom (W := op (Over.mk f)) p

/-- The sectionwise range of this torsor map is already a sheaf on the slice. -/
private lemma isSheaf_range_hom {K : Sheaf J GrpCat.{w}} {Z : MulActionSheaf K}
    (A : TorsorWithMap Z U) [Mono A.hom.hom.hom] :
    Presieve.IsSheaf (J.over U) (Subfunctor.range A.hom.hom.hom).toFunctor :=
  Presieve.isSheaf_iso _ (asIso (Subfunctor.toRange A.hom.hom.hom))
    ((isSheaf_iff_isSheaf_of_type _ _).1 A.left.sheaf.property)

section Image

variable {K G : Sheaf J GrpCat.{w}} {i : K ⟶ G} {X : MulActionSheaf G}
  (A : TorsorWithMap ((compHomFunctor i).obj X) U)
  [hA : Mono A.hom.hom.hom]

/-- The lattice of images of sections of the `K`-torsor `A.left` under an equivariant map
`A.hom` that is monic on underlying presheaves. -/
def imageLatticeOfMono : Lattice i X U where
  carrier _ f := Set.range (A.hom.hom.hom.app (op (Over.mk f)))
  map_mem _ _ f g _ hp :=
    (Subfunctor.range A.hom.hom.hom).map
      (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f).op hp
  smul_mem := by
    rintro V f k _ ⟨p, rfl⟩
    exact ⟨_, map_smul_app A (op (Over.mk f)) k p⟩
  exists_smul_eq := by
    rintro V f _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    let T := op (Over.mk f)
    refine ⟨A.left.sdiv (U := T) q p, ?_⟩
    exact (map_smul_app A T (A.left.sdiv (U := T) q p) p).symm.trans
      (congrArg (A.hom.hom.hom.app T) (A.left.sdiv_smul (U := T) q p))
  exists_mem_nonempty := by
    obtain ⟨R, hR, h⟩ :=
      J.exists_mem_forall_mkIdTerminal_from (A.left.coversTop (Over.mk (𝟙 U)))
    refine ⟨R, hR, ?_⟩
    intro V f hf
    obtain ⟨⟨W, ⟨p⟩⟩, ⟨b⟩⟩ := h f hf
    exact ⟨_, A.left.sheaf.obj.map b.op p, rfl⟩
  mem_of_locally V f p S hS hp := by
    refine Subfunctor.mem_obj_of_sieveOfSection_mem (T := op (Over.mk f))
      ((isSheaf_iff_isSheaf_of_type _ _).1 ((X.sheaf.over U).property)).isSeparated
      (isSheaf_range_hom A) ((J.mem_over_iff _).2 (J.superset_covering ?_ hS))
    exact fun W g hg ↦ (Sieve.overEquiv_iff _ _).2 (hp g hg)

/-- Sections over `f` form the range of the map on sections over the corresponding slice object. -/
@[simp]
lemma imageLatticeOfMono_carrier (f : V ⟶ U) :
    (imageLatticeOfMono A).carrier f = Set.range (A.hom.hom.hom.app (op (Over.mk f))) :=
  (rfl)

/-- A morphism over the same target identifies the two image lattices. -/
lemma imageLatticeOfMono_eq_of_hom {A B : TorsorWithMap ((compHomFunctor i).obj X) U}
    [hA : Mono A.hom.hom.hom] [hB : Mono B.hom.hom.hom] (a : A ⟶ B) :
    imageLatticeOfMono A = imageLatticeOfMono B := by
  refine Lattice.eq_of_forall_carrier_subset fun V f ↦ ?_
  rw [imageLatticeOfMono_carrier, imageLatticeOfMono_carrier, ← left_hom_comp_hom_hom a]
  exact Subfunctor.range_comp_le a.left.hom.hom B.hom.hom.hom (op (Over.mk f))

/-- The image lattice of a monic map restricts to the image lattice of its pullback. -/
@[simp]
lemma imageLatticeOfMono_overMapPullback_obj (a : V ⟶ U) :
    imageLatticeOfMono ((overMapPullback a).obj A)
      (hA := mono_overMapPullback_obj_hom_hom_hom a A) = (imageLatticeOfMono A).restrict a := by
  refine Lattice.eq_of_forall_carrier_subset fun W f ↦ ?_
  rw [imageLatticeOfMono_carrier, Lattice.restrict_carrier, imageLatticeOfMono_carrier,
    overMapPullback_obj_hom, overMapPullback_map_hom]
  -- The slice pullback evaluates at the composite arrow by definition.
  exact Set.Subset.rfl

end Image

section Functor

variable {K G : Sheaf J GrpCat.{w}} {i : K ⟶ G} {X : MulActionSheaf G}
  (A : TorsorWithMap ((compHomFunctor i).obj X) U)
  [∀ T, IsCancelSMul (K.obj.obj T) (((compHomFunctor i).obj X).sheaf.obj.obj T)]

/-- The image lattice for a restricted action free on sections. Freeness makes the map
monic, so the construction applies to every object of the category of torsors with a map. -/
def imageLattice : Lattice i X U :=
  imageLatticeOfMono A
    (hA := mono_hom_hom_hom (G := K) (X := (compHomFunctor i).obj X) (U := U) A)

/-- Sections of the image lattice are exactly the images of torsor sections. -/
@[simp]
lemma imageLattice_carrier (f : V ⟶ U) :
    (imageLattice A).carrier f = Set.range (A.hom.hom.hom.app (op (Over.mk f))) :=
  imageLatticeOfMono_carrier A (hA := mono_hom_hom_hom A) f

/-- A morphism over a free restricted action identifies the two image lattices. -/
lemma imageLattice_eq_of_hom {A B : TorsorWithMap ((compHomFunctor i).obj X) U} (a : A ⟶ B) :
    imageLattice A = imageLattice B :=
  imageLatticeOfMono_eq_of_hom (hA := mono_hom_hom_hom A) (hB := mono_hom_hom_hom B) a

variable (U i X) in
/-- The functor from `K`-torsors over `U` with an equivariant map to `X` to the discrete
category of `K`-lattices, for a sectionwise free restricted action of `K` on `X`. -/
def imageLatticeFunctor :
    TorsorWithMap ((compHomFunctor i).obj X) U ⥤ Discrete (Lattice i X U) where
  obj B := Discrete.mk (imageLattice B)
  map a := Discrete.eqToHom' (imageLattice_eq_of_hom a)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The value of the image functor on a torsor with a map. -/
@[simp]
lemma imageLatticeFunctor_obj :
    (imageLatticeFunctor U i X).obj A = Discrete.mk (imageLattice A) :=
  (rfl)

/-- Taking the image lattice commutes with restriction along `a : V ⟶ U`. -/
@[simp]
lemma imageLattice_overMapPullback_obj (a : V ⟶ U) :
    imageLattice ((overMapPullback a).obj A) = (imageLattice A).restrict a :=
  imageLatticeOfMono_overMapPullback_obj A (hA := mono_hom_hom_hom A) a

end Functor

section Trivial

variable {K G : Sheaf J GrpCat.{w}} {i : K ⟶ G} {X : MulActionSheaf G}
  [Mono i] [∀ T, IsCancelSMul (G.obj.obj T) (X.sheaf.obj.obj T)]

/-- The orbit map of a section has the lattice generated by that section as its image. -/
@[simp]
lemma imageLattice_trivial (x : X.sheaf.obj.obj (op U)) :
    imageLattice (trivial ((compHomFunctor i).obj X) x) = Lattice.ofSection i x := by
  apply Eq.symm
  apply Lattice.ofSection_eq_iff.mpr
  rw [imageLattice_carrier]
  refine ⟨(1 : K.obj.obj (op U)), ?_⟩
  let Z := (compHomFunctor i).obj X
  let y : Z.sheaf.obj.obj (op U) := x
  have h := congrArg (trivialTorsorHomEquiv Z U)
    (trivialTorsorHomEquiv_symm_apply Z U y).symm
  exact (trivialTorsorHomEquiv_apply Z U (trivial Z y).hom).symm.trans
    (h.trans ((trivialTorsorHomEquiv Z U).apply_symm_apply y))

end Trivial

section Transport

variable {K G : Sheaf J GrpCat.{max u v w}} {i : K ⟶ G} [Mono i]
  {X : MulActionSheaf G} [∀ T, IsCancelSMul (G.obj.obj T) (X.sheaf.obj.obj T)]

/-- For monic group maps and sectionwise free ambient actions, a map equivariant for the
restricted `K`-actions transports the image lattice to the image of the composite. -/
lemma latticeMap_hom_app_imageLattice {H : Sheaf J GrpCat.{max u v w}} {j : K ⟶ H} [Mono j]
    {Z : MulActionSheaf H} [∀ T, IsCancelSMul (H.obj.obj T) (Z.sheaf.obj.obj T)]
    (a : (compHomFunctor i).obj X ⟶ (compHomFunctor j).obj Z)
    (A : TorsorWithMap ((compHomFunctor i).obj X) U) :
    (latticeMap.{w} (i := i) (i' := j) (X := X) (Y := Z) (𝟙 K) a.hom
      (fun T k x ↦ a.map_smul T k x)).hom.app (op U) (imageLattice A) =
      imageLattice (i := j) (X := Z) (U := U)
        ((CostructuredArrow.map ((overFunctor U).map a)).obj A) := by
  refine (latticeMap_hom_app_eq_iff.{w} (i := i) (i' := j) (X := X) (Y := Z)
    (𝟙 K) a.hom (fun T k x ↦ a.map_smul T k x) _ _).2 fun V f ↦ ?_
  let D : TorsorWithMap ((compHomFunctor j).obj Z) U :=
    (CostructuredArrow.map ((overFunctor U).map a)).obj A
  let g : A.left.sheaf.obj.obj (op (Over.mk f)) → X.sheaf.obj.obj (op V) :=
    A.hom.hom.hom.app (op (Over.mk f))
  let h : A.left.sheaf.obj.obj (op (Over.mk f)) → Z.sheaf.obj.obj (op V) :=
    D.hom.hom.hom.app (op (Over.mk f))
  have hr : Set.MapsTo (a.hom.hom.app (op V)) (Set.range g) (Set.range h) :=
    Set.mapsTo_range_iff.mpr fun p ↦ ⟨p, map_obj_hom_hom_hom_app A a f p⟩
  exact (congrArg₂ (fun (s : Set (X.sheaf.obj.obj (op V))) (t : Set (Z.sheaf.obj.obj (op V))) ↦
    Set.MapsTo (a.hom.hom.app (op V)) s t) (imageLattice_carrier (i := i) (X := X) A f)
      (imageLattice_carrier (i := j) (X := Z) D f)).mpr hr

variable {Y : MulActionSheaf G} [∀ T, IsCancelSMul (G.obj.obj T) (Y.sheaf.obj.obj T)]

/-- For monic `i` and sectionwise free actions on `X` and `Y`, transport of the image lattice
along an equivariant map `a` gives the image lattice of the composite. -/
@[simp]
lemma latticeSheafMap_hom_app_imageLattice (a : X ⟶ Y)
    (A : TorsorWithMap ((compHomFunctor i).obj X) U) :
    (latticeSheafMap.{w} i a).hom.app (op U) (imageLattice A) =
      imageLattice (i := i) (X := Y) (U := U)
        ((CostructuredArrow.map ((overFunctor U).map ((compHomFunctor i).map a))).obj A) := by
  rw [latticeSheafMap_eq_latticeMap]
  exact latticeMap_hom_app_imageLattice (j := i) (Z := Y) ((compHomFunctor i).map a) A

end Transport

section Frames

variable {G H K : Sheaf J GrpCat.{max u v w}} [HasWeakSheafify J (Type (max u v w))]
  [J.WEqualsLocallyBijective (Type (max u v w))] {S S' : Torsor G}
  {i : K ⟶ H} [Mono i]

/-- For a bitorsor `B` under `G` and `H` and monic `i : K ⟶ H`, let `A` be a `K`-torsor over
`U` mapping equivariantly to `Isom(S, B.left)`. Under a morphism `φ : S ⟶ S'`, a frame over
`f : V ⟶ U` belongs to the transported lattice precisely when it is the inverse precomposition
of the image of a section of `A`. -/
lemma mem_latticeSheafMap_twistMap_imageLattice_carrier_iff (B : Bitorsor G H) (φ : S ⟶ S')
    (A : TorsorWithMap ((compHomFunctor i).obj
      ((Torsor.toMulActionSheaf _).obj (B.twist S))) U)
    (f : V ⟶ U) (x : (B.twist S').sheaf.obj.obj (op V)) :
    x ∈ ((latticeSheafMap.{w} i
      ((Torsor.toMulActionSheaf _).map (B.twistMap φ))).hom.app
        (op U) (imageLattice A)).carrier f ↔
      ∃ p : A.left.sheaf.obj.obj (op (Over.mk f)),
        (Torsor.isomSheafMap φ (𝟙 B.left)).hom.app (op V)
          (A.hom.hom.hom.app (op (Over.mk f)) p) = x := by
  rw [latticeSheafMap_hom_app_imageLattice]
  let Z := (Torsor.toMulActionSheaf H).obj (B.twist S')
  let D : TorsorWithMap ((compHomFunctor i).obj Z) U :=
    (CostructuredArrow.map ((overFunctor U).map
      ((compHomFunctor i).map ((Torsor.toMulActionSheaf H).map (B.twistMap φ))))).obj A
  let g : A.left.sheaf.obj.obj (op (Over.mk f)) → (B.twist S').sheaf.obj.obj (op V) :=
    D.hom.hom.hom.app (op (Over.mk f))
  have hm : x ∈ (imageLattice (i := i) (X := Z) D).carrier f ↔ x ∈ Set.range g :=
    iff_of_eq (congrArg (fun t : Set ((B.twist S').sheaf.obj.obj (op V)) ↦ x ∈ t)
      (imageLattice_carrier (i := i) (X := Z) D f))
  refine (hm.trans (Set.mem_range (f := g) (x := x))).trans ?_
  refine exists_congr fun p ↦ ?_
  have h := map_obj_hom_hom_hom_app A
    ((compHomFunctor i).map ((Torsor.toMulActionSheaf _).map (B.twistMap φ))) f p
  simp only [compHomFunctor_map_hom, Torsor.toMulActionSheaf_map_hom, Bitorsor.twistMap_hom] at h
  exact Eq.congr_left h

end Frames

end CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap

namespace CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {U V : C}
  {K G : Sheaf J GrpCat.{w}} {i : K ⟶ G} {X : MulActionSheaf G}

namespace Lattice

variable (L : Lattice i X U)

variable [∀ T, IsCancelSMul (K.obj.obj T) (((compHomFunctor i).obj X).sheaf.obj.obj T)]

/-- The sections of a lattice, as a torsor on the slice. -/
private def carrierTorsor : Torsor (K.over U) where
  sheaf := ⟨L.carrierSubfunctor.toFunctor,
    (isSheaf_iff_isSheaf_of_type _ _).2 L.isSheaf_carrierSubfunctor⟩
  mulAction _ := inferInstance
  map_smul _ _ a k p := Subtype.ext <|
    (congrArg ((((compHomFunctor i).obj X).over U).sheaf.obj.map a)
      (L.coe_smul_carrierSubfunctor k p)).trans
      (((((compHomFunctor i).obj X).over U).map_smul a k p.val).trans
        (L.coe_smul_carrierSubfunctor ((K.over U).obj.map a k)
          (L.carrierSubfunctor.toFunctor.map a p)).symm)
  coversTop := L.coversTop_carrierSubfunctor
  bijective T := by
    constructor
    · rintro ⟨k, p⟩ ⟨l, q⟩ e
      obtain ⟨h, rfl⟩ := Prod.ext_iff.1 e
      exact Prod.ext (IsCancelSMul.right_cancel (G := K.obj.obj (op T.unop.left))
        (P := ((compHomFunctor i).obj X).sheaf.obj.obj (op T.unop.left)) k l p.val
        ((L.coe_smul_carrierSubfunctor k p).symm.trans
          ((congrArg Subtype.val h).trans (L.coe_smul_carrierSubfunctor l p)))) rfl
    · rintro ⟨q, p⟩
      obtain ⟨k, hk⟩ := L.exists_smul_eq T.unop.hom ((L.carrierSubfunctor_obj T).le p.property)
        ((L.carrierSubfunctor_obj T).le q.property)
      exact ⟨(k, p), Prod.ext (Subtype.ext ((L.coe_smul_carrierSubfunctor k p).trans hk)) rfl⟩

/-- For a restricted action free on sections, the sections of a lattice `L` over `U` form a
`K`-torsor on the slice over `U`. Its map to `X` is the inclusion. -/
def toTorsorWithMap : TorsorWithMap ((compHomFunctor i).obj X) U :=
  CostructuredArrow.mk (Y := L.carrierTorsor)
    { hom := ObjectProperty.homMk L.carrierSubfunctor.ι
      map_smul _ k p := L.coe_smul_carrierSubfunctor k p }

/-- For a restricted action free on sections, the sections over `f : V ⟶ U` of the torsor of `L`
are the sections of `L` over `f`. -/
def toTorsorWithMapSectionsEquiv (f : V ⟶ U) :
    L.toTorsorWithMap.left.sheaf.obj.obj (op (Over.mk f)) ≃ L.carrier f :=
  Set.equivOfEq (L.carrierSubfunctor_obj (op (Over.mk f)))

/-- The map of the torsor of `L` to `X` is the inclusion of the sections of `L`. -/
@[simp]
lemma toTorsorWithMap_hom_hom_hom_app (f : V ⟶ U)
    (p : L.toTorsorWithMap.left.sheaf.obj.obj (op (Over.mk f))) :
    dsimp% only [Torsor.toMulActionSheaf_obj_sheaf]
        L.toTorsorWithMap.hom.hom.hom.app (op (Over.mk f)) p =
      (L.toTorsorWithMapSectionsEquiv f p).val :=
  (rfl)

/-- The sections of `L` correspond to sections of its torsor compatibly with the action of `K`. -/
@[simp]
lemma coe_toTorsorWithMapSectionsEquiv_smul (f : V ⟶ U)
    (k : (K.over U).obj.obj (op (Over.mk f)))
    (p : L.toTorsorWithMap.left.sheaf.obj.obj (op (Over.mk f))) :
    (L.toTorsorWithMapSectionsEquiv f (k • p)).val =
      i.hom.app (op V) k • (L.toTorsorWithMapSectionsEquiv f p).val :=
  L.toTorsorWithMap.hom.map_smul (op (Over.mk f)) k p

/-- The sections of `L` correspond to sections of its torsor compatibly with restriction. -/
@[simp]
lemma coe_toTorsorWithMapSectionsEquiv_map (f : V ⟶ U) {W : C} (g : W ⟶ V)
    (p : L.toTorsorWithMap.left.sheaf.obj.obj (op (Over.mk f))) :
    (L.toTorsorWithMapSectionsEquiv (g ≫ f) (L.toTorsorWithMap.left.sheaf.obj.map
      (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f).op p)).val =
      X.sheaf.obj.map g.op (L.toTorsorWithMapSectionsEquiv f p).val :=
  (rfl)

/-- For a restricted action free on sections, the lattice `L` is the image lattice of its
torsor of sections. -/
@[simp]
lemma imageLattice_toTorsorWithMap : TorsorWithMap.imageLattice L.toTorsorWithMap = L := by
  refine eq_of_forall_carrier_subset fun V f ↦ ?_
  rw [TorsorWithMap.imageLattice_carrier]
  rintro _ ⟨p, rfl⟩
  exact Set.mem_of_eq_of_mem (L.toTorsorWithMap_hom_hom_hom_app f p)
    (L.toTorsorWithMapSectionsEquiv f p).property

end Lattice

namespace TorsorWithMap

variable [∀ T, IsCancelSMul (K.obj.obj T) (((compHomFunctor i).obj X).sheaf.obj.obj T)]

/-- The map of a torsor to `X`, with values in the torsor of sections of its image lattice. -/
private def toImage (A : TorsorWithMap ((compHomFunctor i).obj X) U) :
    A ⟶ (imageLattice A).toTorsorWithMap :=
  have h : Subfunctor.range A.hom.hom.hom ≤ (imageLattice A).carrierSubfunctor :=
    -- Every object of the slice is the arrow to `U` given by its structure map.
    fun T ↦ ((Lattice.carrierSubfunctor_obj _ T).trans (imageLattice_carrier A T.unop.hom)).symm.le
  CostructuredArrow.homMk
    ⟨ObjectProperty.homMk (Subfunctor.lift A.hom.hom.hom h),
      fun T k p ↦ Subtype.ext ((A.hom.map_smul T k p).trans
        (Lattice.coe_smul_carrierSubfunctor _ k ((Subfunctor.lift A.hom.hom.hom h).app T p)).symm)⟩
    (hom_ext (ObjectProperty.hom_ext _ (Subfunctor.lift_ι A.hom.hom.hom h)))

variable (U i X) in
/-- **Lattices classify torsors with an equivariant map.** For a restricted action of `K` on `X`
free on sections, the image lattice gives an equivalence from the category of `K`-torsors over
`U` with an equivariant map to `X` to the discrete category of `K`-lattices in `X` over `U`. The
inverse sends a lattice to its torsor of sections. -/
def imageLatticeEquivalence :
    TorsorWithMap ((compHomFunctor i).obj X) U ≌ Discrete (Lattice i X U) where
  functor := imageLatticeFunctor U i X
  inverse := Discrete.functor fun L : Lattice i X U ↦ L.toTorsorWithMap
  unitIso := NatIso.ofComponents
    (fun A ↦ asIso (toImage A) ≪≫ eqToIso (by simp)) fun _ ↦ Subsingleton.elim _ _
  counitIso := Discrete.natIso fun L ↦ eqToIso (by simp)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- The functor of `imageLatticeEquivalence` is the image lattice functor. -/
@[simp]
lemma imageLatticeEquivalence_functor :
    (imageLatticeEquivalence U i X).functor = imageLatticeFunctor U i X :=
  (rfl)

/-- The inverse of `imageLatticeEquivalence` sends a lattice to its torsor of sections. -/
@[simp]
lemma imageLatticeEquivalence_inverse_obj (L : Discrete (Lattice i X U)) :
    (imageLatticeEquivalence U i X).inverse.obj L = L.as.toTorsorWithMap :=
  (rfl)

/-- The image lattice functor is an equivalence if the restricted action is free on sections. -/
instance : (imageLatticeFunctor U i X).IsEquivalence :=
  (imageLatticeEquivalence U i X).isEquivalence_functor

end TorsorWithMap

namespace Lattice

variable [∀ T, IsCancelSMul (K.obj.obj T) (((compHomFunctor i).obj X).sheaf.obj.obj T)]
  (L : Lattice i X U)

/-- For a restricted action free on sections, the pullback along `a : V ⟶ U` of the torsor of
sections of `L` is the torsor of sections of the restriction of `L`. By freeness, this is the only
isomorphism over `X`. -/
def toTorsorWithMapRestrictIso (a : V ⟶ U) :
    (TorsorWithMap.overMapPullback a).obj L.toTorsorWithMap ≅ (L.restrict a).toTorsorWithMap :=
  (TorsorWithMap.imageLatticeFunctor V i X).preimageIso (eqToIso (by simp))

/-- Over `f : W ⟶ V`, the isomorphism `L.toTorsorWithMapRestrictIso a` is the identity on the
sections of `L` over `f ≫ a`. -/
@[simp]
lemma coe_toTorsorWithMapSectionsEquiv_restrictIso_hom (a : V ⟶ U) {W : C} (f : W ⟶ V)
    (p : L.toTorsorWithMap.left.sheaf.obj.obj (op (Over.mk (f ≫ a)))) :
    ((L.restrict a).toTorsorWithMapSectionsEquiv f
      ((L.toTorsorWithMapRestrictIso a).hom.left.hom.hom.app (op (Over.mk f)) p)).val =
      (L.toTorsorWithMapSectionsEquiv (f ≫ a) p).val :=
  congrArg (fun φ ↦ φ.hom.app (op (Over.mk f)) p)
    (TorsorWithMap.left_hom_comp_hom_hom (L.toTorsorWithMapRestrictIso a).hom)

/-- Over `f : W ⟶ V`, the inverse of `L.toTorsorWithMapRestrictIso a` is the identity on the
sections of `L` over `f ≫ a`. -/
@[simp]
lemma coe_toTorsorWithMapSectionsEquiv_restrictIso_inv (a : V ⟶ U) {W : C} (f : W ⟶ V)
    (p : (L.restrict a).toTorsorWithMap.left.sheaf.obj.obj (op (Over.mk f))) :
    (L.toTorsorWithMapSectionsEquiv (f ≫ a)
      ((L.toTorsorWithMapRestrictIso a).inv.left.hom.hom.app (op (Over.mk f)) p)).val =
      ((L.restrict a).toTorsorWithMapSectionsEquiv f p).val :=
  congrArg (fun φ ↦ φ.hom.app (op (Over.mk f)) p)
    (TorsorWithMap.left_hom_comp_hom_hom (L.toTorsorWithMapRestrictIso a).inv)

end Lattice

end CategoryTheory.Sheaf.MulActionSheaf
