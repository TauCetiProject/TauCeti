/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Sifted
public import TauCeti.Algebra.Category.Grp.FilteredColimits
public import TauCeti.Algebra.Category.ModuleCat.Colimits

import TauCeti.Algebra.Category.ModuleCat.SiftedColimits

/-!
# Filtered colimits of modules with independent universe levels

The forgetful functor from `ModuleCat.{u} R` to `Type u` preserves filtered colimits with no
constraint between the ring universe `v` and the module universe `u`
(`ModuleCat.forget_preservesFilteredColimits`), factoring through `AddCommGrpCat.{u}`.

It also records a recognition criterion with no universe constraints at all: a cocone of modules
is colimiting as soon as its legs are jointly surjective and any two elements with the same image
in the apex already have a common image somewhere deeper in the diagram
(`TauCeti.ModuleCat.isColimitOfJointlySurjective`). It is the criterion for abelian groups,
`TauCeti.AddCommGrpCat.isColimitOfJointlySurjective`, reflected along the forgetful functor to
`AddCommGrpCat`, which reflects colimits whatever the universes of the ring and the modules. This
covers modules of chains with local coefficients, whose universe is that of the space rather than
that of the ring. Over a directed order, injectivity only needs checking on elements mapped to zero
in the apex (`TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero`). In particular a
subdiagram that eventually exhausts a directed diagram has the same colimit
(`TauCeti.ModuleCat.isColimitPrecomposeOfInjective`).

Conversely, every element of a filtered colimit of modules comes from some member of the diagram
(`TauCeti.ModuleCat.colimit_exists_rep`), again with no universe constraints, and an element
vanishing in the colimit already vanishes further along the diagram
(`TauCeti.ModuleCat.colimit_rep_eq_zero`), when the forgetful functor preserves the colimit.
Finally, a family of bilinear maps `M j × N j → P j` natural in `j` induces a bilinear map of the
filtered colimits, `TauCeti.ModuleCat.colimitMap₂`, computed on the images of two elements by
multiplying them at any common later member of the diagram (`TauCeti.ModuleCat.colimitMap₂_ι_ι`).
This is how products on the members of a directed system, such as cup products on the Čech
cohomologies of the covers of a space, pass to the colimit.
-/

public noncomputable section

open CategoryTheory Limits

namespace ModuleCat

universe u v

/-- Forgetting modules preserves filtered colimits with no constraint between the ring universe
and the module universe. -/
instance forget_preservesFilteredColimits (R : Type v) [Ring R] :
    PreservesFilteredColimits (CategoryTheory.forget (ModuleCat.{u} R)) where
  preserves_filtered_colimits _ _ _ :=
    Limits.comp_preservesColimitsOfShape
      (CategoryTheory.forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
      (CategoryTheory.forget AddCommGrpCat.{u})

end ModuleCat

namespace TauCeti.ModuleCat

universe u v w

variable {R : Type*} [Ring R] {J : Type u} [Category.{w} J] {F : J ⥤ _root_.ModuleCat.{v} R}

/-- A cocone on a diagram of modules is colimiting as soon as its legs are jointly surjective and
any two elements with the same image in the apex have a common image somewhere deeper in the
diagram. There are no universe bounds on the index category, the ring or the modules. -/
def isColimitOfJointlySurjective (t : Cocone F)
    (hsurj : ∀ x : t.pt, ∃ (j : J) (y : F.obj j), (t.ι.app j).hom y = x)
    (hinj : ∀ (i j : J) (xi : F.obj i) (xj : F.obj j),
      (t.ι.app i).hom xi = (t.ι.app j).hom xj →
        ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), (F.map f).hom xi = (F.map g).hom xj) :
    IsColimit t := by
  let Φ := forget₂ (_root_.ModuleCat.{v} R) _root_.AddCommGrpCat.{v}
  let hc : IsColimit (Φ.mapCocone t) :=
    AddCommGrpCat.isColimitOfJointlySurjective (Φ.mapCocone t) hsurj hinj
  have : HasColimit (F ⋙ Φ) := ⟨⟨_, hc⟩⟩
  exact isColimitOfReflects Φ hc

/-- A cocone on a diagram of modules indexed by a directed order is colimiting as soon as its legs
are jointly surjective and every element mapped to zero in the apex is already mapped to zero
somewhere further along the diagram. -/
def isColimitOfJointlySurjectiveOfMapEqZero {ι : Type u} [Preorder ι] [IsDirectedOrder ι]
    {F : ι ⥤ _root_.ModuleCat.{v} R} (t : Cocone F)
    (hsurj : ∀ x : t.pt, ∃ (j : ι) (y : F.obj j), (t.ι.app j).hom y = x)
    (hzero : ∀ (i : ι) (x : F.obj i), (t.ι.app i).hom x = 0 →
      ∃ (j : ι) (hij : i ≤ j), (F.map (homOfLE hij)).hom x = 0) :
    IsColimit t :=
  isColimitOfJointlySurjective t hsurj fun i j xi xj hij ↦ by
    obtain ⟨l, hil, hjl⟩ := exists_ge_ge i j
    -- the difference of the two images at a common upper bound vanishes in the apex
    obtain ⟨m, hlm, hm⟩ := hzero l ((F.map (homOfLE hil)).hom xi - (F.map (homOfLE hjl)).hom xj)
      (by rwa [map_sub, sub_eq_zero, ← ConcreteCategory.comp_apply, Cocone.w,
        ← ConcreteCategory.comp_apply, Cocone.w])
    refine ⟨m, homOfLE (hil.trans hlm), homOfLE (hjl.trans hlm), ?_⟩
    rwa [map_sub, sub_eq_zero, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← F.map_comp, ← F.map_comp] at hm

/-! ### Elements and bilinear maps of filtered colimits -/

section Bilinear

/-- **Every element of a filtered colimit of modules comes from some member of the diagram.**
There are no universe bounds on the index category, the ring or the modules; unlike
`CategoryTheory.Limits.Concrete.colimit_exists_rep`, no instance that the forgetful functor
preserves the colimit is needed. -/
theorem colimit_exists_rep [IsFiltered J] [HasColimit F] (x : ↑(colimit F)) :
    ∃ (j : J) (y : F.obj j), (colimit.ι F j).hom y = x :=
  have : Nonempty J := IsFiltered.nonempty
  _root_.ModuleCat.exists_ι_apply_eq_of_cocone_objs IsFilteredOrEmpty.cocone_objs
    (colimit.isColimit F) x

/-- **An element vanishing in a filtered colimit of modules vanishes further along the diagram.**
Like `CategoryTheory.Limits.Concrete.colimit_rep_eq_zero`, this assumes that the forgetful functor
preserves the colimit. The only difference is that the universe bound is dropped: for `J : Type w`
Mathlib's lemma needs modules in `ModuleCat.{max t w} R`, while here the universes of the index
category and of the modules are independent. -/
theorem colimit_rep_eq_zero [IsFiltered J] [HasColimit F]
    [PreservesColimit F (forget (_root_.ModuleCat.{v} R))] {i : J} (x : F.obj i)
    (hx : (colimit.ι F i).hom x = 0) : ∃ (j : J) (f : i ⟶ j), (F.map f).hom x = 0 := by
  obtain ⟨j, f, _, h⟩ :=
    Concrete.colimit_exists_of_rep_eq F x (0 : F.obj i) (hx.trans (map_zero _).symm)
  exact ⟨j, f, h.trans (map_zero _)⟩

end Bilinear

/-! ### Subdiagrams exhausting a filtered diagram -/

section Subdiagram

variable {ι : Type u} [Preorder ι] [IsDirectedOrder ι] {F G : ι ⥤ _root_.ModuleCat.{v} R}

/-- **A subdiagram that eventually exhausts a directed diagram of modules has the same colimit.**
Let `β : F ⟶ G` be a morphism of diagrams of modules over a directed order, injective at every
member, such that every element of a member of `G` lands in the range of `β` further along the
diagram. Then a colimit cocone of `G`, precomposed with `β`, is a colimit cocone of `F`. -/
def isColimitPrecomposeOfInjective (β : F ⟶ G) {t : Cocone G} (ht : IsColimit t)
    [PreservesColimit G (forget (_root_.ModuleCat.{v} R))]
    (hinj : ∀ i, Function.Injective (β.app i).hom)
    (hrange : ∀ (i : ι) (z : G.obj i),
      ∃ (j : ι) (hij : i ≤ j), (G.map (homOfLE hij)).hom z ∈ LinearMap.range (β.app j).hom) :
    IsColimit ((Cocone.precompose β).obj t) :=
  isColimitOfJointlySurjectiveOfMapEqZero _
    (fun x ↦ by
      obtain ⟨i, z, rfl⟩ := Concrete.isColimit_exists_rep G ht x
      obtain ⟨j, hij, y, hy⟩ := hrange i z
      refine ⟨j, y, ?_⟩
      -- the leg of the precomposed cocone is `β` followed by the leg of `t`
      rw [Cocone.precompose_obj_ι, NatTrans.comp_app, _root_.ModuleCat.hom_comp,
        LinearMap.comp_apply, hy, ← ConcreteCategory.comp_apply, t.w])
    fun i x hx ↦ by
      have : Nonempty ι := ⟨i⟩
      -- `β x` vanishes in the colimit of `G`, hence further along `G`
      obtain ⟨k, f, g, h⟩ := Concrete.isColimit_exists_of_rep_eq G ht ((β.app i).hom x) 0
        (hx.trans (map_zero _).symm)
      rw [map_zero] at h
      refine ⟨k, leOfHom f, hinj k ?_⟩
      rw [map_zero, Subsingleton.elim (homOfLE (leOfHom f)) f, ← ConcreteCategory.comp_apply,
        β.naturality, ConcreteCategory.comp_apply, h]

end Subdiagram

end TauCeti.ModuleCat

namespace TauCeti.ModuleCat

section Bilinear

universe u v w

variable {R : Type*} [CommRing R] {J : Type u} [Category.{w} J] [IsSiftedOrEmpty J]
  {M N P : J ⥤ _root_.ModuleCat.{v} R} (μ : ∀ j, M.obj j →ₗ[R] N.obj j →ₗ[R] P.obj j)
  (hμ : ∀ ⦃j k : J⦄ (f : j ⟶ k) (x : M.obj j) (y : N.obj j),
    μ k ((M.map f).hom x) ((N.map f).hom y) = (P.map f).hom (μ j x y))

omit [IsSiftedOrEmpty J] in
include hμ in
/-- The products with values in the colimit of `P` are compatible with the transition maps. -/
private lemma compr₂_colimit_ι_map [HasColimit P] {j k : J} (f : j ⟶ k) (x : M.obj j)
    (y : N.obj j) :
    (μ k).compr₂ (colimit.ι P k).hom ((M.map f).hom x) ((N.map f).hom y) =
      (μ j).compr₂ (colimit.ι P j).hom x y := by
  rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply, hμ, ← ConcreteCategory.comp_apply, colimit.w]

include hμ in
/-- **Bilinear maps of sifted colimits of modules.** A family of bilinear maps
`μ j : M j × N j → P j`, natural in `j`, induces a bilinear map `colim M × colim N → colim P` of
the colimits over an index category that is sifted or empty, for example a filtered one. It sends
the images of `x : M j` and `y : N k` to the image of the product of `x` and `y` computed at any
common later member of the diagram (`TauCeti.ModuleCat.colimitMap₂_ι_ι`). -/
noncomputable def colimitMap₂ [HasColimit M] [HasColimit N] [HasColimit P] :
    ↑(colimit M) →ₗ[R] ↑(colimit N) →ₗ[R] ↑(colimit P) :=
  _root_.ModuleCat.bilinearOfIsSifted (colimit.isColimit M) (colimit.isColimit N)
    (fun j ↦ (μ j).compr₂ (colimit.ι P j).hom) (compr₂_colimit_ι_map μ hμ)

include hμ in
/-- `colimitMap₂ μ hμ` sends the images of `x : M j` and `y : N j` to the image of `μ j x y`. -/
@[simp]
theorem colimitMap₂_ι [HasColimit M] [HasColimit N] [HasColimit P] (j : J) (x : M.obj j)
    (y : N.obj j) :
    colimitMap₂ μ hμ ((colimit.ι M j).hom x) ((colimit.ι N j).hom y) =
      (colimit.ι P j).hom (μ j x y) :=
  _root_.ModuleCat.bilinearOfIsSifted_ι_apply (colimit.isColimit M) (colimit.isColimit N) _
    (compr₂_colimit_ι_map μ hμ) j x y

include hμ in
/-- **The bilinear map of colimits on images.** `colimitMap₂ μ hμ` sends the images of `x : M j`
and `y : N k` to the image of `μ l x y`, after moving `x` and `y` to any common later member `l`
of the diagram. -/
theorem colimitMap₂_ι_ι [HasColimit M] [HasColimit N] [HasColimit P] {j k l : J} (f : j ⟶ l)
    (g : k ⟶ l) (x : M.obj j) (y : N.obj k) :
    colimitMap₂ μ hμ ((colimit.ι M j).hom x) ((colimit.ι N k).hom y) =
      (colimit.ι P l).hom (μ l ((M.map f).hom x) ((N.map g).hom y)) := by
  rw [← colimitMap₂_ι μ hμ l, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    colimit.w, colimit.w]

end Bilinear

end TauCeti.ModuleCat
