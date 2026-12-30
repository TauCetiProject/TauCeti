/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit

/-!
# Canonical morphisms of the 2-colimit of a strict filtered diagram

Let `K : J ⥤ Cat` be a strict diagram of categories over a filtered category `J`, viewed as a
pseudofunctor by `CategoryTheory.Functor.toPseudofunctor'`. Its coherence isomorphisms are
identities of objects (`CategoryTheory.Functor.toPseudofunctor'_compIso_hom`), so a morphism of
the 2-colimit `FilteredTwoColimit K.toPseudofunctor'` may be given at a stage by an identity of
objects. Such a morphism is called *canonical*
(`TauCeti.CategoryTheory.FilteredTwoColimit.IsCanonical`).

The main result is that two parallel canonical morphisms are equal
(`TauCeti.CategoryTheory.FilteredTwoColimit.IsCanonical.eq`), because they agree at a common later
stage. Canonical morphisms are closed under identities, composition and inverses, and they include
the comparison isomorphisms `TauCeti.CategoryTheory.FilteredTwoColimit.ιCompIso` of the stage
functors. Hence every diagram of canonical morphisms commutes. The closure lemmas are `simp` and
`grind` lemmas, so a goal `IsCanonical f` for a composite `f` of such morphisms closes by `grind`
(or by `simp`, for shallow composites). This is the coherence statement used to make
constructions with the 2-colimit, such as pullback along morphisms of pro-objects, independent of
the stages chosen in them.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor

variable {J : Type u} [Category.{v} J] [IsFilteredOrEmpty J] {K : J ⥤ Cat.{v', u'}}

/-- A morphism of the 2-colimit of a strict diagram of categories is *canonical* if it is given at
a stage by an identity of objects. -/
def IsCanonical {X Y : FilteredTwoColimit K.toPseudofunctor'} (f : X ⟶ Y) : Prop :=
  ∃ (k : J) (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (h : (K.toPseudofunctor'.map a.toLoc).toFunctor.obj X.obj =
      (K.toPseudofunctor'.map b.toLoc).toFunctor.obj Y.obj),
    homMk a b (eqToHom h) = f

variable {X Y Z : FilteredTwoColimit K.toPseudofunctor'}

/-- A morphism is canonical exactly when it is given at a stage by an identity of objects. -/
theorem isCanonical_iff (f : X ⟶ Y) :
    IsCanonical f ↔ ∃ (k : J) (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
      (h : (K.toPseudofunctor'.map a.toLoc).toFunctor.obj X.obj =
        (K.toPseudofunctor'.map b.toLoc).toFunctor.obj Y.obj),
      homMk a b (eqToHom h) = f :=
  Iff.rfl

/-- A morphism given at a stage by an identity of objects is canonical. -/
@[simp, grind ←]
theorem isCanonical_homMk_eqToHom {k : J} (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (h : (K.toPseudofunctor'.map a.toLoc).toFunctor.obj X.obj =
      (K.toPseudofunctor'.map b.toLoc).toFunctor.obj Y.obj) :
    IsCanonical (homMk a b (eqToHom h)) :=
  ⟨k, a, b, h, rfl⟩

/-- **Coherence.** Two parallel canonical morphisms of the 2-colimit of a strict diagram are
equal. -/
theorem IsCanonical.eq {f g : X ⟶ Y} (hf : IsCanonical f) (hg : IsCanonical g) : f = g := by
  obtain ⟨k, a, b, h, rfl⟩ := hf
  obtain ⟨l, a', b', h', rfl⟩ := hg
  obtain ⟨m, c, d, ha, hb⟩ := IsFiltered.bowtie a a' b b'
  refine homMk_eq_homMk_iff.2 ⟨m, c, d, a ≫ c, b ≫ c, rfl, rfl, ha.symm, hb.symm, ?_⟩
  rw [K.toPseudofunctor'_pushHom_eqToHom, K.toPseudofunctor'_pushHom_eqToHom]

/-- An identity of objects of the 2-colimit is canonical. -/
@[simp, grind ←]
theorem isCanonical_eqToHom (h : X = Y) : IsCanonical (eqToHom h) := by
  subst h
  refine ⟨X.stage, 𝟙 _, 𝟙 _, rfl, ?_⟩
  rw [eqToHom_refl, homMk_id, eqToHom_refl]

/-- An identity morphism of the 2-colimit is canonical. -/
@[simp, grind ←]
theorem isCanonical_id (X : FilteredTwoColimit K.toPseudofunctor') : IsCanonical (𝟙 X) :=
  isCanonical_eqToHom rfl

/-- A composite of canonical morphisms is canonical. -/
@[simp, grind ←]
theorem IsCanonical.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCanonical f) (hg : IsCanonical g) :
    IsCanonical (f ≫ g) := by
  obtain ⟨k, a, b, h, rfl⟩ := hf
  obtain ⟨l, b', c, h', rfl⟩ := hg
  obtain ⟨m, d, e, w⟩ := IsFiltered.span b b'
  rw [← homMk_pushHom (eqToHom h) d (a ≫ d) (b ≫ d) rfl rfl,
    ← homMk_pushHom (eqToHom h') e (b ≫ d) (c ≫ e) w.symm rfl, homMk_comp_homMk,
    K.toPseudofunctor'_pushHom_eqToHom, K.toPseudofunctor'_pushHom_eqToHom, eqToHom_trans]
  exact isCanonical_homMk_eqToHom _ _ _

/-- The inverse of an isomorphism with a canonical forward morphism is canonical. -/
@[simp, grind ←]
theorem IsCanonical.inv {e : X ≅ Y} (he : IsCanonical e.hom) : IsCanonical e.inv := by
  obtain ⟨k, a, b, h, he⟩ := he
  refine ⟨k, b, a, h.symm, ?_⟩
  rw [← cancel_epi e.hom, Iso.hom_inv_id, ← he, homMk_comp_homMk, eqToHom_trans, eqToHom_refl,
    homMk_id]

/-- The image under a stage functor of an identity of objects is canonical. -/
@[simp, grind ←]
theorem isCanonical_ι_map_eqToHom {j : J} {A B : K.toPseudofunctor'.obj (.mk j)} (h : A = B) :
    IsCanonical ((ι K.toPseudofunctor' j).map (eqToHom h)) := by
  rw [eqToHom_map]
  exact isCanonical_eqToHom _

/-- The image under a stage functor of a component of an identity of functors is canonical. -/
@[grind ←]
theorem isCanonical_ι_map_eqToHom_app {j : J} {A : Type*} [Category A]
    {G G' : A ⥤ K.toPseudofunctor'.obj (.mk j)} {h : G = G'} (X : A) :
    IsCanonical ((ι K.toPseudofunctor' j).map ((eqToHom h).app X)) := by
  rw [eqToHom_app]
  exact isCanonical_ι_map_eqToHom _

/-- The comparison isomorphisms of the stage functors of a strict diagram are canonical. -/
@[simp, grind ←]
theorem isCanonical_ιCompIso_hom_app {i j : J} (a : i ⟶ j) (A : K.toPseudofunctor'.obj (.mk i)) :
    IsCanonical ((ιCompIso (F := K.toPseudofunctor') a).hom.app A) := by
  rw [ιCompIso_hom_app, K.toPseudofunctor'_compIso_inv]
  exact isCanonical_homMk_eqToHom _ _ _

/-- The inverse comparison isomorphisms of the stage functors of a strict diagram are canonical. -/
@[simp, grind ←]
theorem isCanonical_ιCompIso_inv_app {i j : J} (a : i ⟶ j) (A : K.toPseudofunctor'.obj (.mk i)) :
    IsCanonical ((ιCompIso (F := K.toPseudofunctor') a).inv.app A) :=
  IsCanonical.inv (e := (ιCompIso (F := K.toPseudofunctor') a).app A)
    (isCanonical_ιCompIso_hom_app a A)

end TauCeti.CategoryTheory.FilteredTwoColimit
