/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.Hom
public import TauCeti.CategoryTheory.Pro.Reindex
public import TauCeti.CategoryTheory.Filtered.CofiniteDirected
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Level representations of morphisms and chains of pro-objects

A morphism of pro-objects is in general only a compatible family of germs of stage maps, so it
need not come from a natural transformation of the given presentations. This file shows that,
after reindexing both presentations along initial functors from one common index, it does.

For small cofiltered diagrams `Y : I ⥤ C`, `Z : J ⥤ C` and a morphism `f : mk Y ⟶ mk Z`, the
*level index* `Pro.LevelIndex f` is the category of triples `(i, j, g)` with
`g : Y.obj i ⟶ Z.obj j` a stage representative of `f`, that is,
`π Y i ≫ const.map g = f ≫ π Z j`. It is the comma category of
`Pro.toStructuredArrow Y : I ⥤ StructuredArrow (mk Y) const` and the analogous functor for `Z`
followed by precomposition with `f`. The first functor is initial (`Pro.initial_toStructuredArrow`),
so the level index is cofiltered and both projections to `I` and `J` are initial. The chosen
representatives form a natural transformation `Pro.levelMap f`, and reindexing identifies `f`
with the induced pro-morphism (`Pro.levelArrowIso`).

Every pro-object has a presentation by a small cofiltered diagram (`Pro.exists_nonempty_iso_mk`,
in `TauCeti.CategoryTheory.Pro.Basic`). Combining the two facts, every finite chain of composable
morphisms of pro-objects is isomorphic to the image of a chain of natural transformations of
diagrams over one small cofiltered index (`Pro.exists_nonempty_iso_comp_lim`), and that index may
be taken to be the opposite of a cofinite directed partial order
(`Pro.exists_cofinite_directed_nonempty_iso_comp_lim`). The case of a single morphism is
`Pro.exists_nonempty_arrow_mk_iso_lim_map`.

## Main definitions

* `TauCeti.Pro.toStructuredArrow Y`: the stages of `Y`, as morphisms out of `mk Y`.
* `TauCeti.Pro.LevelIndex f`: the category of stage representatives of `f`.
* `TauCeti.Pro.levelMap f`: the natural transformation of chosen representatives.
* `TauCeti.Pro.levelArrowIso f`: the isomorphism of arrows from `f` to `lim.map (levelMap f)`.

## Main results

* `TauCeti.Pro.exists_nonempty_iso_comp_lim`: composable chains have level representations.
* `TauCeti.Pro.exists_cofinite_directed_nonempty_iso_comp_lim`: with a cofinite directed index.

## References

* M. Artin and B. Mazur, *Étale homotopy*, Lecture Notes in Math. 100, Appendix, §3.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Proposition 6.1.13, by duality.
* D. C. Isaksen, *Calculating limits and colimits in pro-categories*, Fund. Math. 175 (2002), §3.
* Mathlib's `Ind.exists_nonempty_arrow_mk_iso_ind_lim`, whose comma-category argument this file
  dualizes and refines to chains.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti

namespace Pro

universe v u

variable {C : Type u} [Category.{v} C]

variable {I J : Type v} [SmallCategory I] [IsCofiltered I] [SmallCategory J] [IsCofiltered J]

section ToStructuredArrow

variable (Y : I ⥤ C)

/-- The stages of a presentation, as morphisms out of the presented pro-object: the stage `i` is
the projection `π Y i : mk Y ⟶ const.obj (Y.obj i)`. -/
-- Exposed so that the right components of the stage objects are `Y.obj` by definition, which
-- is how `levelMap` is typed.
@[expose, simps! obj_right obj_hom map_right]
def toStructuredArrow : I ⥤ StructuredArrow (mk Y) const where
  obj i := StructuredArrow.mk (π Y i)
  map u := StructuredArrow.homMk (Y.map u) (π_naturality Y u)

/-- The stages of a presentation are initial among morphisms from the presented pro-object to
constant pro-objects: every such morphism factors through a stage, and two factorizations through
the same stage agree at an earlier stage. -/
instance initial_toStructuredArrow : (toStructuredArrow Y).Initial := by
  refine Functor.initial_of_exists_of_isCofiltered _ (fun h ↦ ?_) (fun {h i} s s' ↦ ?_)
  · obtain ⟨i, g, hg⟩ := exists_π_comp_const_map_eq Y h.hom
    exact ⟨i, ⟨StructuredArrow.homMk g hg⟩⟩
  · obtain ⟨k, a, b, hab⟩ := (π_comp_const_map_eq_iff Y s.right s'.right).1
      ((StructuredArrow.w s).trans (StructuredArrow.w s').symm)
    refine ⟨_, IsCofiltered.eqHom a b ≫ a, StructuredArrow.hom_ext _ _ ?_⟩
    have key (x y : Y.obj i ⟶ h.right) (hxy : Y.map a ≫ x = Y.map b ≫ y) :
        Y.map (IsCofiltered.eqHom a b ≫ a) ≫ x = Y.map (IsCofiltered.eqHom a b ≫ a) ≫ y := by
      rw [Functor.map_comp_assoc, hxy, ← Functor.map_comp_assoc, ← IsCofiltered.eq_condition]
    -- The right components of `toStructuredArrow Y` are `Y.obj` and `Y.map` by definition.
    exact key _ _ hab

end ToStructuredArrow

section LevelIndex

variable {Y : I ⥤ C} {Z : J ⥤ C} (f : mk Y ⟶ mk Z)

/-- The level index of a morphism `f : mk Y ⟶ mk Z` of presented pro-objects. Its objects are
triples `(i, j, g)` with `g : Y.obj i ⟶ Z.obj j` a stage representative of `f`, meaning
`π Y i ≫ const.map g = f ≫ π Z j`; its morphisms `(i, j, g) ⟶ (i', j', g')` are pairs of index
maps `u : i ⟶ i'` and `v : j ⟶ j'` with `Y.map u ≫ g' = g ≫ Z.map v`. -/
abbrev LevelIndex : Type v :=
  Comma (toStructuredArrow Y) (toStructuredArrow Z ⋙ StructuredArrow.map f)

/-- The level index of a morphism of presented pro-objects is cofiltered. -/
instance : IsCofiltered (LevelIndex f) := Comma.isCofiltered_of_initial _ _

/-- The chosen stage representatives of `f`, as a natural transformation between the
restrictions of the two presentations to the level index. -/
def levelMap : Comma.fst _ _ ⋙ Y ⟶ (Comma.snd _ _ ⋙ Z : LevelIndex f ⥤ C) where
  app k := k.hom.right
  naturality _ _ u := congrArg CommaMorphism.right u.w

/-- The component of `levelMap f` at `(i, j, g)` is the stage representative `g`. -/
@[simp]
theorem levelMap_app (k : LevelIndex f) : (levelMap f).app k = k.hom.right := (rfl)

/-- Each component of `levelMap f` is a stage representative of `f`. -/
@[reassoc]
theorem π_comp_const_map_levelMap_app (k : LevelIndex f) :
    π Y k.left ≫ const.map ((levelMap f).app k) = f ≫ π Z k.right :=
  StructuredArrow.w k.hom

/-- Reindexing the source and target presentations to the level index turns `f` into the
pro-morphism induced by `levelMap f`. -/
@[reassoc]
theorem reindex_fst_comp_lim_map_levelMap :
    reindex (Comma.fst _ _) Y ≫ lim.map (levelMap f) = f ≫ reindex (Comma.snd _ _) Z :=
  hom_ext fun k ↦ by
    simp only [Category.assoc, lim_map_π, reindex_π_assoc, reindex_π]
    exact π_comp_const_map_levelMap_app f k

/-- **Level representation of a morphism.** After reindexing the presentations along the
(initial) projections from the level index, the morphism `f` is the pro-morphism induced by the
natural transformation `levelMap f`. -/
def levelArrowIso : Arrow.mk f ≅ Arrow.mk (lim.map (levelMap f)) :=
  Arrow.isoMk (asIso (reindex (Comma.fst _ _) Y)) (asIso (reindex (Comma.snd _ _) Z))
    (reindex_fst_comp_lim_map_levelMap f)

/-- The source component of `levelArrowIso f` is reindexing along the first projection. -/
@[simp]
theorem levelArrowIso_hom_left :
    (levelArrowIso f).hom.left = reindex (Comma.fst _ _) Y := (rfl)

/-- The target component of `levelArrowIso f` is reindexing along the second projection. -/
@[simp]
theorem levelArrowIso_hom_right :
    (levelArrowIso f).hom.right = reindex (Comma.snd _ _) Z := (rfl)

/-- The source component of the inverse of `levelArrowIso f` is the inverse of reindexing along
the first projection. -/
@[simp]
theorem levelArrowIso_inv_left :
    (levelArrowIso f).inv.left = inv (reindex (Comma.fst _ _) Y) := (rfl)

/-- The target component of the inverse of `levelArrowIso f` is the inverse of reindexing along
the second projection. -/
@[simp]
theorem levelArrowIso_inv_right :
    (levelArrowIso f).inv.right = inv (reindex (Comma.snd _ _) Z) := (rfl)

end LevelIndex

section Chains

/-- **Level representations of composable chains.** Every chain of `n` composable morphisms of
pro-objects is isomorphic to the image under `lim` of a chain of natural transformations of
diagrams indexed by one small cofiltered category. -/
theorem exists_nonempty_iso_comp_lim {n : ℕ} (X : ComposableArrows (Pro C) n) :
    ∃ (K : Type v) (_ : SmallCategory K) (_ : IsCofiltered K) (F : ComposableArrows (K ⥤ C) n),
      Nonempty (X ≅ F ⋙ lim) := by
  induction n with
  | zero =>
    obtain ⟨I, _, _, P, ⟨e⟩⟩ := exists_nonempty_iso_mk (X.obj' 0)
    exact ⟨I, inferInstance, inferInstance, ComposableArrows.mk₀ P,
      ⟨ComposableArrows.isoMk₀ e⟩⟩
  | succ n ih =>
    -- Represent the tail `X.δ₀` over `K`, present the first object over `I`, and represent the
    -- first morphism, transported to these presentations, over its level index. The tail is
    -- reindexed along the (initial) second projection from that level index.
    obtain ⟨K, _, _, F, ⟨e⟩⟩ := ih X.δ₀
    obtain ⟨I, _, _, P, ⟨e₀⟩⟩ := exists_nonempty_iso_mk (X.obj' 0)
    let g : mk P ⟶ mk (F.obj' 0) := e₀.inv ≫ X.map' 0 1 ≫ e.hom.app 0
    refine ⟨LevelIndex g, inferInstance, inferInstance,
      ComposableArrows.precomp
        (F ⋙ (Functor.whiskeringLeft _ _ C).obj (Comma.snd _ _ : LevelIndex g ⥤ K))
        (levelMap g),
      ⟨ComposableArrows.isoMkSucc (e₀ ≪≫ asIso (reindex (Comma.fst _ _) P))
        (e ≪≫ Functor.isoWhiskerLeft F (asIso (reindexNatTrans (Comma.snd _ _)))) ?_⟩⟩
    have w : X.map' 0 1 ≫ e.hom.app 0 ≫ (reindexNatTrans (Comma.snd _ _)).app (F.obj' 0) =
        (e₀.hom ≫ reindex (Comma.fst _ _) P) ≫ lim.map (levelMap g) := by
      rw [reindexNatTrans_app, Category.assoc, reindex_fst_comp_lim_map_levelMap]
      simp only [g, Category.assoc, Iso.hom_inv_id_assoc]
      -- `X.δ₀.obj 0` is `X.obj 1` only definitionally, so `simp` cannot reassociate here.
      exact (Category.assoc _ _ _).symm
    -- The required square is `w`, read through the definitions of `ComposableArrows.isoMkSucc`,
    -- `ComposableArrows.precomp` and `Iso.trans`.
    exact w

/-- **Level representations of composable chains, cofinite directed form.** Every chain of `n`
composable morphisms of pro-objects is isomorphic to the image under `lim` of a chain of natural
transformations of diagrams indexed by the opposite of a nonempty directed partial order in which
every element has only finitely many elements below it. -/
theorem exists_cofinite_directed_nonempty_iso_comp_lim {n : ℕ} (X : ComposableArrows (Pro C) n) :
    ∃ (α : Type v) (_ : PartialOrder α) (_ : LocallyFiniteOrderBot α)
      (_ : IsDirected α (· ≤ ·)) (_ : Nonempty α) (F : ComposableArrows (αᵒᵖ ⥤ C) n),
      Nonempty (X ≅ F ⋙ lim) := by
  obtain ⟨K, _, _, F, ⟨e⟩⟩ := exists_nonempty_iso_comp_lim X
  obtain ⟨α, _, _, _, _, G, _⟩ := IsCofiltered.exists_cofinite_directed K
  exact ⟨α, inferInstance, inferInstance, inferInstance, inferInstance,
    F ⋙ (Functor.whiskeringLeft _ _ C).obj G,
    ⟨e ≪≫ Functor.isoWhiskerLeft F (asIso (reindexNatTrans G))⟩⟩

/-- **Level representation of a morphism.** Every morphism of pro-objects is isomorphic, as an
arrow, to the pro-morphism induced by a natural transformation of diagrams indexed by one small
cofiltered category. -/
theorem exists_nonempty_arrow_mk_iso_lim_map {X X' : Pro C} (f : X ⟶ X') :
    ∃ (K : Type v) (_ : SmallCategory K) (_ : IsCofiltered K) (F G : K ⥤ C) (φ : F ⟶ G),
      Nonempty (Arrow.mk f ≅ Arrow.mk (lim.map φ)) := by
  obtain ⟨K, _, _, F, ⟨e⟩⟩ := exists_nonempty_iso_comp_lim (ComposableArrows.mk₁ f)
  -- The square is the naturality of `e.hom` at `0 ⟶ 1`, read through the definitions of
  -- `ComposableArrows.mk₁` and `Functor.comp`.
  exact ⟨K, inferInstance, inferInstance, _, _, F.map' 0 1,
    ⟨Arrow.isoMk (e.app 0) (e.app 1) (ComposableArrows.naturality' e.hom 0 1).symm⟩⟩

end Chains

end Pro

end TauCeti
