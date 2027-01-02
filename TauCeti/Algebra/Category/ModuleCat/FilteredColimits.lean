/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.Algebra.Category.Grp.FilteredColimits
public import TauCeti.Algebra.Category.ModuleCat.Colimits

/-!
# Filtered colimits of modules with independent universe levels

The forgetful functor from `ModuleCat.{u} R` to `Type u` preserves filtered colimits with no
constraint between the ring universe `v` and the module universe `u`
(`ModuleCat.forget_preservesFilteredColimits`), factoring through `AddCommGrpCat.{u}`. It also
preserves the filtered colimits indexed by a category in a smaller universe
(`ModuleCat.forget_preservesColimitsOfShape`).

It also records a recognition criterion with no universe constraints at all: a cocone of modules
is colimiting as soon as its legs are jointly surjective and any two elements with the same image
in the apex already have a common image somewhere deeper in the diagram
(`TauCeti.ModuleCat.isColimitOfJointlySurjective`). It is the criterion for abelian groups,
`TauCeti.AddCommGrpCat.isColimitOfJointlySurjective`, reflected along the forgetful functor to
`AddCommGrpCat`, which reflects colimits whatever the universes of the ring and the modules. This
covers modules of chains with local coefficients, whose universe is that of the space rather than
that of the ring. Over a directed order, injectivity only needs checking on elements mapped to zero
in the apex (`TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero`), again by reflecting the
criterion for abelian groups. In particular a
subdiagram that eventually exhausts a directed diagram has the same colimit
(`TauCeti.ModuleCat.isColimitPrecomposeOfInjective`).

Conversely, every element of a filtered colimit of modules comes from some member of the diagram
(`TauCeti.ModuleCat.colimit_exists_rep`), again with no universe constraints. When the forgetful
functor preserves the colimit, an element vanishes in the colimit exactly when it vanishes further
along the diagram (`CategoryTheory.Limits.IsColimit.ι_apply_eq_zero_iff`,
`TauCeti.ModuleCat.colimit_rep_eq_zero`). Over a directed order in `Type`, such as `ℕ`, the
forgetful functor preserves the colimits of modules in every universe, so this holds for every
colimit cocone (`CategoryTheory.Limits.IsColimit.ι_apply_eq_zero_iff_of_isDirectedOrder`).
For an ideal `K`, membership in `K • ⊤` in the colimit is already visible at a stage
(`TauCeti.ModuleCat.exists_map_mem_smul_top_of_isColimit`).
Bilinear maps of these colimits are in `TauCeti.Algebra.Category.ModuleCat.SiftedColimits`.
-/

public noncomputable section

open CategoryTheory Limits

namespace ModuleCat

universe u v w w'

/-- Forgetting modules preserves filtered colimits with no constraint between the ring universe
and the module universe. -/
instance forget_preservesFilteredColimits (R : Type v) [Ring R] :
    PreservesFilteredColimits (CategoryTheory.forget (ModuleCat.{u} R)) where
  preserves_filtered_colimits _ _ _ :=
    Limits.comp_preservesColimitsOfShape
      (CategoryTheory.forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
      (CategoryTheory.forget AddCommGrpCat.{u})

/-- Forgetting modules preserves the filtered colimits indexed by a category whose objects and
morphisms lie in universes smaller than that of the modules. Use it with explicit universes, as
unification does not find them. -/
theorem forget_preservesColimitsOfShape (R : Type v) [Ring R] (J : Type w) [Category.{w'} J]
    [IsFiltered J] :
    PreservesColimitsOfShape J (CategoryTheory.forget (ModuleCat.{max u w w'} R)) :=
  have := preservesFilteredColimitsOfSize_shrink.{w, max u w w', w', max u w w'}
    (CategoryTheory.forget (ModuleCat.{max u w w'} R))
  PreservesFilteredColimitsOfSize.preserves_filtered_colimits J

end ModuleCat

namespace CategoryTheory.Limits.IsColimit

universe u v w

variable {R : Type*} [Ring R]

/-- **An element of a filtered colimit of modules vanishes in the colimit exactly when it vanishes
further along the diagram.** This holds for every colimit cocone which the forgetful functor to
types preserves. The universes of the index category, the ring and the modules are independent. -/
theorem ι_apply_eq_zero_iff {J : Type u} [Category.{w} J] {F : J ⥤ ModuleCat.{v} R}
    [IsFiltered J] [PreservesColimit F (forget (ModuleCat.{v} R))] {c : Cocone F}
    (hc : IsColimit c) {i : J} (x : F.obj i) :
    c.ι.app i x = 0 ↔ ∃ (j : J) (f : i ⟶ j), F.map f x = 0 := by
  constructor
  · intro hx
    obtain ⟨j, f, _, h⟩ :=
      Concrete.isColimit_exists_of_rep_eq F hc x (0 : F.obj i) (hx.trans (map_zero _).symm)
    exact ⟨j, f, h.trans (map_zero _)⟩
  · rintro ⟨j, f, hx⟩
    rw [← c.w f, ConcreteCategory.comp_apply, hx, map_zero]

/-- **An element of a directed colimit of modules vanishes in the colimit exactly when it vanishes
at a later index**: `CategoryTheory.Limits.IsColimit.ι_apply_eq_zero_iff` for an order in `Type`,
such as `ℕ`. The forgetful functor preserves these colimits for modules in every universe, so this
is not a hypothesis. This is a converse of
`TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero`. -/
theorem ι_apply_eq_zero_iff_of_isDirectedOrder {ι : Type} [Preorder ι] [IsDirectedOrder ι]
    {F : ι ⥤ ModuleCat.{v} R} {c : Cocone F} (hc : IsColimit c) {i : ι} (x : F.obj i) :
    c.ι.app i x = 0 ↔ ∃ (j : ι) (hij : i ≤ j), F.map (homOfLE hij) x = 0 := by
  have : Nonempty ι := ⟨i⟩
  have := ModuleCat.forget_preservesColimitsOfShape.{v} R ι
  exact (hc.ι_apply_eq_zero_iff x).trans
    ⟨fun ⟨j, f, h⟩ ↦ ⟨j, leOfHom f, h⟩, fun ⟨j, hij, h⟩ ↦ ⟨j, homOfLE hij, h⟩⟩

end CategoryTheory.Limits.IsColimit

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
    IsColimit t := by
  let Φ := forget₂ (_root_.ModuleCat.{v} R) _root_.AddCommGrpCat.{v}
  let hc : IsColimit (Φ.mapCocone t) :=
    -- by definition, `Φ` keeps the elements of the modules and the values of the maps
    AddCommGrpCat.isColimitOfJointlySurjectiveOfMapEqZero (Φ.mapCocone t) hsurj fun i x hx ↦
      let ⟨j, hij, h⟩ := hzero i x hx
      ⟨j, homOfLE hij, h⟩
  have : HasColimit (F ⋙ Φ) := ⟨⟨_, hc⟩⟩
  exact isColimitOfReflects Φ hc

/-! ### Elements of filtered colimits -/

section Elements

/-- **Every element of a filtered colimit of modules comes from some member of the diagram.**
There are no universe bounds on the index category, the ring or the modules; unlike
`CategoryTheory.Limits.Concrete.colimit_exists_rep`, no instance that the forgetful functor
preserves the colimit is needed. -/
theorem colimit_exists_rep [IsFiltered J] [HasColimit F] (x : ↑(colimit F)) :
    ∃ (j : J) (y : F.obj j), (colimit.ι F j).hom y = x :=
  have : Nonempty J := IsFiltered.nonempty
  (colimit.isColimit F).exists_ι_apply_eq_of_cocone_objs IsFilteredOrEmpty.cocone_objs x

/-- **An element vanishing in a filtered colimit of modules vanishes further along the diagram.**
Like `CategoryTheory.Limits.Concrete.colimit_rep_eq_zero`, this assumes that the forgetful functor
preserves the colimit. The only difference is that the universe bound is dropped: for `J : Type w`
Mathlib's lemma needs modules in `ModuleCat.{max t w} R`, while here the universes of the index
category and of the modules are independent. -/
theorem colimit_rep_eq_zero [IsFiltered J] [HasColimit F]
    [PreservesColimit F (forget (_root_.ModuleCat.{v} R))] {i : J} (x : F.obj i)
    (hx : (colimit.ι F i).hom x = 0) : ∃ (j : J) (f : i ⟶ j), (F.map f).hom x = 0 :=
  ((colimit.isColimit F).ι_apply_eq_zero_iff x).1 hx

/-- In a filtered colimit of modules, if the image in the colimit of an element `x` of a stage lies
in `K • ⊤` for an ideal `K`, then this holds for the image of `x` at some later stage. -/
theorem exists_map_mem_smul_top_of_isColimit {K : Ideal R} {c : Cocone F} [IsFiltered J]
    [PreservesColimit F (forget (_root_.ModuleCat.{v} R))] (hc : IsColimit c) {j : J}
    (x : F.obj j) (hx : c.ι.app j x ∈ (K • ⊤ : Submodule R c.pt)) :
    ∃ (k : J) (a : j ⟶ k), F.map a x ∈ (K • ⊤ : Submodule R (F.obj k)) := by
  let S (k : J) : Submodule R c.pt := (K • ⊤ : Submodule R (F.obj k)).map (c.ι.app k).hom
  have hS : Directed (· ≤ ·) S := fun k l ↦ by
    have key {i m : J} (f : i ⟶ m) : S i ≤ S m := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨F.map f y, Submodule.smul_top_le_comap_smul_top _ (F.map f).hom hy, ?_⟩
      exact ConcreteCategory.congr_hom (c.w f) y
    exact ⟨IsFiltered.max k l, key (IsFiltered.leftToMax k l), key (IsFiltered.rightToMax k l)⟩
  have hle : (K • ⊤ : Submodule R c.pt) ≤ ⨆ k, S k := by
    rw [← iSup_range_eq_top_of_isColimit hc, Submodule.smul_iSup]
    simp only [S, Submodule.map_smul'', Submodule.map_top, le_rfl]
  have : Nonempty J := ⟨j⟩
  obtain ⟨k, y, hy, hyx⟩ := (Submodule.mem_iSup_of_directed S hS).1 (hle hx)
  obtain ⟨l, f, g, h⟩ := Concrete.isColimit_exists_of_rep_eq F hc x y hyx.symm
  exact ⟨l, f, h ▸ Submodule.smul_top_le_comap_smul_top _ (F.map g).hom hy⟩

end Elements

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
