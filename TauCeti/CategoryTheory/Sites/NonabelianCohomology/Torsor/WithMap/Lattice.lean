/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.CompHom
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Lattice.Map
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Bitorsor.Aut
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap.Basic

import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.Subsheaf

/-!
# Lattices from torsors with an equivariant map

Let `i : K ⟶ G` be a monomorphism of sheaves of groups on a site and let `G` act freely on the
sections of a sheaf `X` over every object. A torsor under `K` on the slice over `U`, with an
equivariant map to `X` restricted along `i`, determines a lattice in `X` over `U`. The sections
of the lattice are precisely the images of sections of the torsor, even when the torsor has
no section over `U`.

## Main declarations

* `imageLattice` and `imageLatticeFunctor` give the lattice and the functor to the discrete
  category of lattices under these hypotheses.
* `imageLattice_overMapPullback_obj` gives compatibility with restriction to a smaller slice.
* `latticeSheafMap_hom_app_imageLattice` gives compatibility with an equivariant map to another
  such sheaf when the values of the sheaves lie in a universe containing the site.
* `mem_latticeSheafMap_twistMap_imageLattice_carrier_iff` describes the resulting sections for
  the sheaf of isomorphisms of two torsors under a change of source torsor.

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

section Image

variable {K G : Sheaf J GrpCat.{w}} {i : K ⟶ G} {X : MulActionSheaf G}
  (A : TorsorWithMap ((compHomFunctor i).obj X) U)

/-- Equivariance on the slice in terms of the original action on `X`. The type ascription
selects this action on the same section. -/
private lemma map_smul_app (T : (Over U)ᵒᵖ) (k : (K.over U).obj.obj T)
    (p : A.left.sheaf.obj.obj T) :
    A.hom.hom.hom.app T (k • p) = i.hom.app (op T.unop.left) k •
      (show X.sheaf.obj.obj (op T.unop.left) from A.hom.hom.hom.app T p) := by
  rw [A.hom.map_smul, over_smul, compHomFunctor_obj_smul]

/-- Postcomposition acts on the image of each torsor section by the original map on sections. -/
private lemma map_obj_hom_hom_hom_app {Y : MulActionSheaf G} (a : X ⟶ Y) (f : V ⟶ U)
    (p : A.left.sheaf.obj.obj (op (Over.mk f))) :
    ((CostructuredArrow.map ((overFunctor U).map ((compHomFunctor i).map a))).obj A).hom.hom.hom.app
        (op (Over.mk f)) p =
      a.hom.hom.app (op V) (A.hom.hom.hom.app (op (Over.mk f)) p) :=
  Sheaf.comp_hom_app_apply A.hom.hom ((overFunctor U).map ((compHomFunctor i).map a)).hom
    (W := op (Over.mk f)) p

variable [Mono i] [∀ T, IsCancelSMul (G.obj.obj T) (X.sheaf.obj.obj T)]

/-- The equivariant map from the torsor to the restriction of `X` is injective on sections
when `i` is monic and the action of `G` on sections of `X` is free. -/
lemma injective_hom_hom_hom_app (T : (Over U)ᵒᵖ) :
    Function.Injective (A.hom.hom.hom.app T) := by
  intro p q h
  have he := map_smul_app A T (A.left.sdiv (U := T) q p) p
  rw [A.left.sdiv_smul] at he
  have hk : A.left.sdiv (U := T) q p = 1 := by
    apply Sheaf.injective_app_of_mono i (op T.unop.left)
    -- Specify the original section type to select the action of G for cancellation.
    apply IsCancelSMul.right_cancel _ _
      (show X.sheaf.obj.obj (op T.unop.left) from A.hom.hom.hom.app T p)
    have h1 := map_smul_app A T 1 p
    rw [one_smul] at h1
    exact he.symm.trans (h.symm.trans h1)
  simpa only [hk, one_smul] using A.left.sdiv_smul (U := T) q p

/-- The sectionwise range of this torsor map is already a sheaf on the slice. -/
private lemma isSheaf_range_hom :
    Presieve.IsSheaf (J.over U) (Subfunctor.range A.hom.hom.hom).toFunctor := by
  have : Mono A.hom.hom.hom := (NatTrans.mono_iff_mono_app _).2 fun T ↦
    (mono_iff_injective _).2 (injective_hom_hom_hom_app A T)
  exact Presieve.isSheaf_iso _ (asIso (Subfunctor.toRange A.hom.hom.hom))
    ((isSheaf_iff_isSheaf_of_type _ _).1 A.left.sheaf.property)

/-- For monic `i` and a sectionwise free action on `X`, the lattice of images of sections of
the `K`-torsor `A.left` under the equivariant map `A.hom` over `U`. -/
def imageLattice : Lattice i X U where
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
    refine ⟨_, (J.mem_over_iff _).1 (A.left.coversTop (Over.mk (𝟙 U))), ?_⟩
    intro V f hf
    obtain ⟨⟨W, ⟨p⟩⟩, ⟨b⟩⟩ := (Sieve.overEquiv_iff _ _).1 hf
    let a : Over.mk f ⟶ W := Over.homMk b.left (by simp)
    exact ⟨_, A.left.sheaf.obj.map a.op p, rfl⟩
  mem_of_locally V f p S hS hp := by
    refine Subfunctor.mem_obj_of_sieveOfSection_mem (T := op (Over.mk f))
      ((isSheaf_iff_isSheaf_of_type _ _).1 ((X.sheaf.over U).property)).isSeparated
      (isSheaf_range_hom A) ((J.mem_over_iff _).2 (J.superset_covering ?_ hS))
    exact fun W g hg ↦ (Sieve.overEquiv_iff _ _).2 (hp g hg)

/-- Sections over `f` form the range of the map on sections over the corresponding slice object. -/
@[simp]
lemma imageLattice_carrier (f : V ⟶ U) :
    (imageLattice A).carrier f = Set.range (A.hom.hom.hom.app (op (Over.mk f))) :=
  (rfl)

/-- A section of `X` lies in the lattice over `f` precisely when it lifts to a section of the
torsor over the corresponding object on the slice. The carrier simp lemma already exposes the
range, so this typed form is for direct use. -/
lemma mem_imageLattice_carrier_iff {f : V ⟶ U} {x : X.sheaf.obj.obj (op V)} :
    x ∈ (imageLattice A).carrier f ↔ ∃ p : A.left.sheaf.obj.obj (op (Over.mk f)),
      A.hom.hom.hom.app (op (Over.mk f)) p = x := by
  rw [imageLattice_carrier]
  exact Set.mem_range

/-- A morphism over the same target identifies the two image lattices. -/
lemma imageLattice_eq_of_hom {A B : TorsorWithMap ((compHomFunctor i).obj X) U} (a : A ⟶ B) :
    imageLattice A = imageLattice B := by
  refine Lattice.eq_of_forall_carrier_subset fun V f ↦ ?_
  rw [imageLattice_carrier, imageLattice_carrier, ← left_hom_comp_hom_hom a]
  rintro _ ⟨p, rfl⟩
  exact ⟨_, (Sheaf.comp_hom_app_apply a.left.hom B.hom.hom p).symm⟩

variable (U i X) in
/-- The functor from `K`-torsors over `U` with an equivariant map to `X` to the discrete
category of `K`-lattices, for monic `i` and sectionwise free action on `X`. -/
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
    imageLattice ((overMapPullback a).obj A) = (imageLattice A).restrict a := by
  refine Lattice.eq_of_forall_carrier_subset fun W f ↦ ?_
  rw [imageLattice_carrier, Lattice.restrict_carrier, imageLattice_carrier,
    overMapPullback_obj_hom, overMapPullback_map_hom]
  -- The slice pullback evaluates at the composite arrow by definition.
  exact Set.Subset.rfl

/-- The orbit map of a section has the lattice generated by that section as its image. -/
@[simp]
lemma imageLattice_trivial (x : X.sheaf.obj.obj (op U)) :
    imageLattice (trivial ((compHomFunctor i).obj X) x) = Lattice.ofSection i x := by
  apply Eq.symm
  apply Lattice.ofSection_eq_iff.mpr
  rw [imageLattice_carrier]
  refine ⟨(1 : K.obj.obj (op U)), ?_⟩
  exact (trivial_hom_hom_hom_app (X := (compHomFunctor i).obj X) x (op (Over.mk (𝟙 U))) 1).trans
    ((one_smul (K.obj.obj (op U)) (((compHomFunctor i).obj X).sheaf.obj.map (𝟙 (op U)) x)).trans
      (Functor.map_id_apply ((compHomFunctor i).obj X).sheaf.obj (op U) x))

end Image

section Transport

variable {K G : Sheaf J GrpCat.{max u v w}} {i : K ⟶ G} [Mono i]
  {X Y : MulActionSheaf G} [∀ T, IsCancelSMul (G.obj.obj T) (X.sheaf.obj.obj T)]
  [∀ T, IsCancelSMul (G.obj.obj T) (Y.sheaf.obj.obj T)]

/-- For monic `i` and sectionwise free actions on `X` and `Y`, transport of the image lattice
along an equivariant map `a` gives the image lattice of the composite. -/
@[simp]
lemma latticeSheafMap_hom_app_imageLattice (a : X ⟶ Y)
    (A : TorsorWithMap ((compHomFunctor i).obj X) U) :
    (latticeSheafMap.{w} i a).hom.app (op U) (imageLattice A) =
      imageLattice (i := i) (X := Y) (U := U)
        ((CostructuredArrow.map ((overFunctor U).map ((compHomFunctor i).map a))).obj A) := by
  refine (latticeSheafMap_hom_app_eq_iff.{w} a _ _).2 fun V f ↦ ?_
  intro x hx
  obtain ⟨p, rfl⟩ := (mem_imageLattice_carrier_iff A).mp hx
  refine (mem_imageLattice_carrier_iff (i := i) (X := Y) _ (f := f)).mpr ⟨p, ?_⟩
  exact map_obj_hom_hom_hom_app A a f p

end Transport

section Frames

variable {G K : Sheaf J GrpCat.{max u v w}} [HasWeakSheafify J (Type (max u v w))]
  [J.WEqualsLocallyBijective (Type (max u v w))] {P S S' : Torsor G}
  {i : K ⟶ P.autSheaf} [Mono i]

/-- For monic `i : K ⟶ Aut(P)`, let `A` be a `K`-torsor over `U` mapping equivariantly to
`Isom(S, P)`. Under a morphism `φ : S ⟶ S'`, a frame over `f : V ⟶ U` belongs to the transported
lattice precisely when it is the inverse precomposition of the image of a section of `A`. -/
lemma mem_latticeSheafMap_twistMap_imageLattice_carrier_iff (φ : S ⟶ S')
    (A : TorsorWithMap ((compHomFunctor i).obj
      ((Torsor.toMulActionSheaf _).obj (P.autBitorsor.twist S))) U)
    (f : V ⟶ U) (x : (P.autBitorsor.twist S').sheaf.obj.obj (op V)) :
    x ∈ ((latticeSheafMap.{w} i
      ((Torsor.toMulActionSheaf _).map (P.autBitorsor.twistMap φ))).hom.app
        (op U) (imageLattice A)).carrier f ↔
      ∃ p : A.left.sheaf.obj.obj (op (Over.mk f)),
        (Torsor.isomSheafMap φ (𝟙 P)).hom.app (op V)
          (A.hom.hom.hom.app (op (Over.mk f)) p) = x := by
  rw [latticeSheafMap_hom_app_imageLattice]
  refine (mem_imageLattice_carrier_iff (i := i) (X := (Torsor.toMulActionSheaf _).obj
    (P.autBitorsor.twist S')) _ (f := f) (x := x)).trans ?_
  refine exists_congr fun p ↦ ?_
  have h := map_obj_hom_hom_hom_app A
    ((Torsor.toMulActionSheaf _).map (P.autBitorsor.twistMap φ)) f p
  simp only [Torsor.toMulActionSheaf_map_hom, Bitorsor.twistMap_hom] at h
  exact Eq.congr_left h

end Frames

end CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap
