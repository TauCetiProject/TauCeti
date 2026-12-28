/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor
public import TauCeti.CategoryTheory.Retract.Image
public import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.MorphismProperty.Retract
import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Basic

/-!
# Equivariant idempotent splittings of module functors

Let `e : F ⟶ F` be a natural endomorphism of a functor `F : M ⥤ N`. Chosen splittings of its
components `e.app x` on `F.obj x` (`CategoryTheory.NatTrans.PointwiseSplitting`) assemble into a
functor `f ↦ i ≫ F.map f ≫ r` with natural inclusion and projection, that is, a retract of `F` in
the functor category whose idempotent is `e`. Additivity passes to it along the pointwise
monomorphic inclusion (`CategoryTheory.Functor.additive_of_mono`), and so does linearity.

A retract `G` of a lax left-linear functor `F` whose idempotent `r ≫ i` is equivariant inherits
the lax lineators `c ⊴ₗ i ≫ μₗ F ≫ r` (`CategoryTheory.Retract.laxLeftLinear`), for which the
inclusion and projection are equivariant. If the lineators of `F` are invertible, so are those of
`G`, because each lineator of `G` is a retract of the corresponding lineator of `F` in the arrow
category.

Consequently, chosen pointwise splittings of an *equivariant* idempotent of a scalar-linear module
functor lift to a module functor (`CategoryTheory.NatTrans.PointwiseSplitting.moduleFunctor`) with
an equivariant splitting of the idempotent. Its inverse lineators come from
`CategoryTheory.Functor.LeftLinear.ofLaxLeftLinear`, which supplies inverse-lineator naturality and
coherence. Two choices of splittings are compared by the canonical isomorphism of retracts
splitting the same idempotent (`CategoryTheory.Retract.isoOfIdempotent`). When the target `N` is
idempotent complete, every equivariant idempotent has pointwise splittings, so the category of
scalar-linear module functors is idempotent complete
(`TauCeti.ModuleFunctor.isIdempotentComplete`). No preservation of limits by the action is needed.

## References

* Emily Riehl, *Category Theory in Context*, Dover, 2016, p. 97 (retracts and split
  idempotents, following Example 3.2.14) and Exercise 3.4.vi.
* Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, AMS, 2015, Definition 7.2.2
  (module functors and their lineators).
* `CategoryTheory.Functor.LeftLinear.ofLaxLeftLinear` in `Action/LinearFunctor.lean` turns the
  invertible transported lax lineators into a left-linear functor.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex. Claude also assisted.
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

namespace CategoryTheory.NatTrans

variable {M N : Type*} [Category* M] [Category* N] {F : M ⥤ N}

/-- Chosen splittings of the components `e.app x` of a natural endomorphism `e` of `F`: for each
`x`, a retract of `F.obj x` whose projection followed by inclusion is `e.app x`. -/
structure PointwiseSplitting (e : F ⟶ F) where
  /-- The splitting objects. -/
  obj : M → N
  /-- The splitting of the component at `x`. -/
  retract (x : M) : Retract (obj x) (F.obj x)
  /-- The projection followed by the inclusion is the component of `e`. -/
  r_comp_i (x : M) : (retract x).r ≫ (retract x).i = e.app x

namespace PointwiseSplitting

attribute [reassoc (attr := simp)] r_comp_i

variable {e : F ⟶ F} (s : PointwiseSplitting e)

/-- The inclusion is fixed by the idempotent. -/
@[reassoc (attr := simp)]
lemma i_comp_app (x : M) : (s.retract x).i ≫ e.app x = (s.retract x).i := by
  rw [← s.r_comp_i, Retract.retract_assoc]

/-- The projection is fixed by the idempotent. -/
@[reassoc (attr := simp)]
lemma app_comp_r (x : M) : e.app x ≫ (s.retract x).r = (s.retract x).r := by
  rw [← s.r_comp_i, Category.assoc, Retract.retract, Category.comp_id]

/-- The functor through the chosen splittings, `f ↦ i ≫ F.map f ≫ r`. Its body is exposed so that
its objects are the chosen splitting objects in the types of the inclusion and projection. -/
@[expose, implicit_reducible]
def functor : M ⥤ N where
  obj := s.obj
  map {x y} f := (s.retract x).i ≫ F.map f ≫ (s.retract y).r
  map_id x := by simp
  map_comp {x y z} f g := by
    simp only [Functor.map_comp, Category.assoc, r_comp_i_assoc]
    rw [← e.naturality_assoc, app_comp_r]

/-- The objects of the splitting functor are the chosen splitting objects. -/
@[simp]
lemma functor_obj (x : M) : s.functor.obj x = s.obj x :=
  (rfl)

/-- The splitting functor maps `f` to `i ≫ F.map f ≫ r`. -/
@[simp]
lemma functor_map {x y : M} (f : x ⟶ y) :
    s.functor.map f = (s.retract x).i ≫ F.map f ≫ (s.retract y).r :=
  (rfl)

/-- The natural inclusion of the splitting functor into `F`. -/
def inclusion : s.functor ⟶ F where
  app x := (s.retract x).i
  naturality {x y} f := by
    rw [functor_map, Category.assoc, Category.assoc, r_comp_i, e.naturality, i_comp_app_assoc]

/-- The natural projection of `F` onto the splitting functor. -/
def projection : F ⟶ s.functor where
  app x := (s.retract x).r
  naturality {x y} f := by
    rw [functor_map, r_comp_i_assoc, ← e.naturality_assoc, app_comp_r]

/-- The components of the inclusion are the chosen inclusions. -/
@[simp]
lemma inclusion_app (x : M) : s.inclusion.app x = (s.retract x).i :=
  (rfl)

/-- The components of the projection are the chosen projections. -/
@[simp]
lemma projection_app (x : M) : s.projection.app x = (s.retract x).r :=
  (rfl)

/-- The splitting functor is a retract of `F` in the functor category. -/
def functorRetract : Retract s.functor F where
  i := s.inclusion
  r := s.projection
  retract := by ext x; simp

/-- The inclusion of the functor retract is the natural inclusion. -/
@[simp]
lemma functorRetract_i : s.functorRetract.i = s.inclusion :=
  (rfl)

/-- The projection of the functor retract is the natural projection. -/
@[simp]
lemma functorRetract_r : s.functorRetract.r = s.projection :=
  (rfl)

/-- The functor retract splits `e`. -/
@[reassoc (attr := simp)]
lemma projection_comp_inclusion : s.projection ≫ s.inclusion = e := by
  ext x
  simp

instance isSplitMono_inclusion_app (x : M) : IsSplitMono (s.inclusion.app x) :=
  IsSplitMono.mk' (s.retract x).splitMono

instance isSplitEpi_projection_app (x : M) : IsSplitEpi (s.projection.app x) :=
  IsSplitEpi.mk' (s.retract x).splitEpi

/-- The splitting functor of an additive functor is additive. -/
instance [Preadditive M] [Preadditive N] [F.Additive] : s.functor.Additive :=
  Functor.additive_of_mono s.inclusion

/-- The splitting functor of a linear functor is linear. -/
instance {R : Type*} [Semiring R] [Preadditive M] [Preadditive N] [Linear R M] [Linear R N]
    [F.Linear R] : s.functor.Linear R where
  map_smul f r := by simp [Functor.map_smul]

end PointwiseSplitting

/-- In an idempotent-complete target, every idempotent natural endomorphism has chosen splittings
of its components. -/
theorem nonempty_pointwiseSplitting [IsIdempotentComplete N] (e : F ⟶ F) (he : e ≫ e = e) :
    Nonempty (PointwiseSplitting e) := by
  have h (x : M) : ∃ (K : N) (i : K ⟶ F.obj x) (p : F.obj x ⟶ K),
      i ≫ p = 𝟙 K ∧ p ≫ i = e.app x :=
    IsIdempotentComplete.idempotents_split _ _ (by rw [← NatTrans.comp_app, he])
  choose K i p hi hp using h
  exact ⟨⟨K, fun x ↦ ⟨i x, p x, hi x⟩, hp⟩⟩

end CategoryTheory.NatTrans

namespace CategoryTheory.Retract

variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] {F G : M ⥤ N} (r : Retract G F)

instance (x : M) : Mono (r.i.app x) := by
  rw [← Retract.app_i]
  infer_instance

section Lax

variable [F.LaxLeftLinear C]

/-- The lineator of `F` transported to a retract `G`: `c ⊴ₗ i ≫ μₗ F ≫ r`. -/
def transportedLineator (c : C) (x : M) : c ⊙ₗ G.obj x ⟶ G.obj (c ⊙ₗ x) :=
  (c ⊴ₗ r.i.app x) ≫ μₗ F c x ≫ r.r.app (c ⊙ₗ x)

section Equivariant

variable [NatTrans.IsLeftLinear (r.r ≫ r.i) C]

/-- The inclusion intertwines the transported lineator with the lineator of `F`. -/
@[reassoc (attr := simp)]
lemma transportedLineator_comp_i (c : C) (x : M) :
    r.transportedLineator c x ≫ r.i.app (c ⊙ₗ x) = (c ⊴ₗ r.i.app x) ≫ μₗ F c x := by
  have h := NatTrans.IsLeftLinear.μₗ_comp_app (r.r ≫ r.i) c x
  simp only [NatTrans.comp_app] at h
  rw [transportedLineator, Category.assoc, Category.assoc, h, ← actionHomRight_comp_assoc,
    Retract.retract_app_assoc]

/-- The projection intertwines the lineator of `F` with the transported lineator. -/
@[reassoc]
lemma μₗ_comp_r_app (c : C) (x : M) :
    μₗ F c x ≫ r.r.app (c ⊙ₗ x) = (c ⊴ₗ r.r.app x) ≫ r.transportedLineator c x := by
  have h := NatTrans.IsLeftLinear.μₗ_comp_app (r.r ≫ r.i) c x
  simp only [NatTrans.comp_app] at h
  rw [transportedLineator, ← actionHomRight_comp_assoc, ← reassoc_of% h, Retract.retract_app,
    Category.comp_id]

variable (C) in
/-- A retract of a lax left-linear functor whose idempotent is equivariant is lax left-linear,
with the transported lineators. -/
@[instance_reducible]
def laxLeftLinear : G.LaxLeftLinear C where
  μₗ := r.transportedLineator
  μₗ_naturality_left f x := by
    rw [← cancel_mono (r.i.app _)]
    simp only [Category.assoc, transportedLineator_comp_i, NatTrans.naturality,
      transportedLineator_comp_i_assoc, ← μₗ_naturality_left, action_exchange_assoc]
  μₗ_naturality_right c x y f := by
    rw [← cancel_mono (r.i.app _)]
    simp only [Category.assoc, transportedLineator_comp_i, NatTrans.naturality,
      transportedLineator_comp_i_assoc, ← μₗ_naturality_right, ← actionHomRight_comp_assoc]
  μₗ_associativity c d x := by
    rw [← cancel_mono (r.i.app _)]
    simp only [Category.assoc, transportedLineator_comp_i, NatTrans.naturality,
      transportedLineator_comp_i_assoc, μₗ_associativity]
    have hα : (c ⊗ d) ⊴ₗ r.i.app x ≫ (αₗ c d (F.obj x)).hom =
        (αₗ c d (G.obj x)).hom ≫ c ⊴ₗ d ⊴ₗ r.i.app x := by
      simp
    rw [reassoc_of% hα, ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc,
      transportedLineator_comp_i]
  μₗ_unitality x := by
    rw [← cancel_mono (r.i.app _)]
    simp only [Category.assoc, NatTrans.naturality, transportedLineator_comp_i_assoc,
      ← μₗ_unitality, actionUnitIso_hom_naturality]

/-- The lax lineators of `r.laxLeftLinear C` are the transported lineators. -/
lemma laxLeftLinear_μₗ (c : C) (x : M) :
    letI := r.laxLeftLinear C
    μₗ G c x = (c ⊴ₗ r.i.app x) ≫ μₗ F c x ≫ r.r.app (c ⊙ₗ x) := by
  rfl

/-- For the transported lineators, the inclusion is equivariant. -/
lemma isLeftLinear_i :
    letI := r.laxLeftLinear C
    NatTrans.IsLeftLinear r.i C :=
  letI := r.laxLeftLinear C
  ⟨r.transportedLineator_comp_i⟩

/-- For the transported lineators, the projection is equivariant. -/
lemma isLeftLinear_r :
    letI := r.laxLeftLinear C
    NatTrans.IsLeftLinear r.r C :=
  letI := r.laxLeftLinear C
  ⟨r.μₗ_comp_r_app⟩

/-- Each transported lineator is a retract of the corresponding lineator of `F` in the arrow
category. -/
def transportedLineatorRetractArrow (c : C) (x : M) :
    RetractArrow (r.transportedLineator c x) (μₗ F c x) where
  i := Arrow.homMk' (c ⊴ₗ r.i.app x) (r.i.app (c ⊙ₗ x)) (r.transportedLineator_comp_i c x).symm
  r := Arrow.homMk' (c ⊴ₗ r.r.app x) (r.r.app (c ⊙ₗ x)) (r.μₗ_comp_r_app c x).symm
  retract := by
    ext <;> simp [← actionHomRight_comp, ← NatTrans.comp_app]

end Equivariant

end Lax

section Strong

variable [F.LeftLinear C] [NatTrans.IsLeftLinear (r.r ≫ r.i) C]

/-- The transported lineators of a retract of a left-linear functor are invertible. -/
instance isIso_transportedLineator (c : C) (x : M) :
    IsIso (r.transportedLineator c x) :=
  (MorphismProperty.isomorphisms.iff _).mp <|
    (MorphismProperty.isomorphisms N).of_retract (r.transportedLineatorRetractArrow c x)
      ((MorphismProperty.isomorphisms.iff _).mpr inferInstance)

/-- The lax lineators of `r.laxLeftLinear C` are invertible. -/
instance isIso_laxLeftLinear_μₗ (c : C) (x : M) :
    letI := r.laxLeftLinear C
    IsIso (μₗ G c x) :=
  r.isIso_transportedLineator c x

/-- The inverse of a transported lineator is `i ≫ δₗ F ≫ c ⊴ₗ r`. -/
lemma inv_transportedLineator (c : C) (x : M) :
    CategoryTheory.inv (r.transportedLineator c x) =
      r.i.app (c ⊙ₗ x) ≫ δₗ F c x ≫ (c ⊴ₗ r.r.app x) := by
  refine IsIso.inv_eq_of_hom_inv_id ?_
  rw [transportedLineator_comp_i_assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc,
    ← actionHomRight_comp, Retract.retract_app, actionHomRight_id]

end Strong

end CategoryTheory.Retract

namespace CategoryTheory.NatTrans.PointwiseSplitting

open TauCeti

variable {R C M N : Type*} [Semiring R] [Category* C] [MonoidalCategory C]
  [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  {F : ModuleFunctor R C M N} {e : F ⟶ F} (s : PointwiseSplitting e.val)

instance : NatTrans.IsLeftLinear (s.functorRetract.r ≫ s.functorRetract.i) C := by
  rw [functorRetract_r, functorRetract_i, projection_comp_inclusion]
  infer_instance

/-- Chosen pointwise splittings of an equivariant idempotent form a scalar-linear module
functor, with the transported lineators. Its body is exposed so that its underlying functor is
the splitting functor in the types of the equivariant inclusion and projection. -/
@[expose, implicit_reducible]
def moduleFunctor : ModuleFunctor R C M N where
  toFunctor := s.functor
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear :=
    letI := s.functorRetract.laxLeftLinear C
    have := s.functorRetract.isIso_laxLeftLinear_μₗ (C := C)
    Functor.LeftLinear.ofLaxLeftLinear s.functor

/-- The underlying functor of the lifted module functor is the splitting functor. -/
@[simp]
lemma moduleFunctor_toFunctor : s.moduleFunctor.toFunctor = s.functor :=
  (rfl)

/-- The forward module lineator is the transported lineator. -/
@[simp]
lemma moduleFunctor_μₗ (c : C) (x : M) :
    μₗ s.moduleFunctor.toFunctor c x =
      (c ⊴ₗ (s.retract x).i) ≫ μₗ F.toFunctor c x ≫ (s.retract (c ⊙ₗ x)).r :=
  letI := s.functorRetract.laxLeftLinear C
  Functor.LeftLinear.ofLaxLeftLinear_μₗ s.functor c x

/-- The inverse module lineator is the transported inverse lineator. -/
@[simp]
lemma moduleFunctor_δₗ (c : C) (x : M) :
    δₗ s.moduleFunctor.toFunctor c x =
      (s.retract (c ⊙ₗ x)).i ≫ δₗ F.toFunctor c x ≫ (c ⊴ₗ (s.retract x).r) := by
  let := s.functorRetract.laxLeftLinear C
  have := s.functorRetract.isIso_laxLeftLinear_μₗ (C := C)
  dsimp only [moduleFunctor]
  rw [Functor.LeftLinear.ofLaxLeftLinear_δₗ]
  exact s.functorRetract.inv_transportedLineator c x

/-- The equivariant inclusion of the lifted module functor. -/
def inclusionHom : s.moduleFunctor ⟶ F :=
  ⟨s.inclusion, ⟨fun c x ↦ by
    rw [moduleFunctor_μₗ]
    exact s.functorRetract.transportedLineator_comp_i c x⟩⟩

/-- The equivariant projection onto the lifted module functor. -/
def projectionHom : F ⟶ s.moduleFunctor :=
  ⟨s.projection, ⟨fun c x ↦ by
    rw [moduleFunctor_μₗ]
    exact s.functorRetract.μₗ_comp_r_app c x⟩⟩

/-- The underlying transformation of the equivariant inclusion is the natural inclusion. -/
@[simp]
lemma inclusionHom_val : s.inclusionHom.val = s.inclusion :=
  (rfl)

/-- The underlying transformation of the equivariant projection is the natural projection. -/
@[simp]
lemma projectionHom_val : s.projectionHom.val = s.projection :=
  (rfl)

/-- The lifted inclusion followed by the lifted projection is the identity. -/
@[reassoc (attr := simp)]
lemma inclusionHom_comp_projectionHom : s.inclusionHom ≫ s.projectionHom = 𝟙 _ := by
  ext x
  simp

/-- The lifted projection followed by the lifted inclusion is the idempotent. -/
@[reassoc (attr := simp)]
lemma projectionHom_comp_inclusionHom : s.projectionHom ≫ s.inclusionHom = e := by
  ext x
  simp

/-- The lifted module functor is a retract of `F` splitting `e`. -/
def moduleFunctorRetract : Retract s.moduleFunctor F where
  i := s.inclusionHom
  r := s.projectionHom

instance : IsSplitMono s.inclusionHom :=
  inferInstanceAs (IsSplitMono s.moduleFunctorRetract.i)

instance : IsSplitEpi s.projectionHom :=
  inferInstanceAs (IsSplitEpi s.moduleFunctorRetract.r)

variable (t : PointwiseSplitting e.val)

/-- The canonical equivariant comparison between two choices of pointwise splittings. -/
def comparison : s.moduleFunctor ≅ t.moduleFunctor :=
  s.moduleFunctorRetract.isoOfIdempotent t.moduleFunctorRetract
    s.projectionHom_comp_inclusionHom t.projectionHom_comp_inclusionHom

/-- The comparison is the first inclusion followed by the second projection. -/
lemma comparison_hom : (s.comparison t).hom = s.inclusionHom ≫ t.projectionHom :=
  Retract.isoOfIdempotent_hom s.moduleFunctorRetract t.moduleFunctorRetract _ _

/-- The inverse comparison is the comparison with the two choices exchanged. -/
lemma comparison_inv : (s.comparison t).inv = (t.comparison s).hom :=
  Retract.isoOfIdempotent_inv s.moduleFunctorRetract t.moduleFunctorRetract _ _

/-- The components of the comparison. -/
@[simp]
lemma comparison_hom_val_app (x : M) :
    (s.comparison t).hom.val.app x = (s.retract x).i ≫ (t.retract x).r := by
  simp [comparison_hom]

/-- The comparison preserves the inclusions. -/
@[reassoc (attr := simp)]
lemma comparison_hom_comp_inclusionHom : (s.comparison t).hom ≫ t.inclusionHom = s.inclusionHom :=
  Retract.isoOfIdempotent_hom_comp_i s.moduleFunctorRetract t.moduleFunctorRetract _ _

/-- The comparison preserves the projections. -/
@[reassoc (attr := simp)]
lemma projectionHom_comp_comparison_hom :
    s.projectionHom ≫ (s.comparison t).hom = t.projectionHom :=
  Retract.r_comp_isoOfIdempotent_hom s.moduleFunctorRetract t.moduleFunctorRetract _ _

/-- The inverse comparison preserves the inclusions. -/
@[reassoc (attr := simp)]
lemma comparison_inv_comp_inclusionHom : (s.comparison t).inv ≫ s.inclusionHom = t.inclusionHom :=
  Retract.isoOfIdempotent_inv_comp_i s.moduleFunctorRetract t.moduleFunctorRetract _ _

/-- The inverse comparison preserves the projections. -/
@[reassoc (attr := simp)]
lemma projectionHom_comp_comparison_inv :
    t.projectionHom ≫ (s.comparison t).inv = s.projectionHom :=
  Retract.r_comp_isoOfIdempotent_inv s.moduleFunctorRetract t.moduleFunctorRetract _ _

/-- A morphism preserving the inclusions is the comparison. -/
lemma eq_comparison_hom {f : s.moduleFunctor ⟶ t.moduleFunctor}
    (h : f ≫ t.inclusionHom = s.inclusionHom) : f = (s.comparison t).hom :=
  Retract.eq_isoOfIdempotent_hom s.moduleFunctorRetract t.moduleFunctorRetract _ _ h

/-- An isomorphism preserving the inclusions is the comparison. -/
lemma eq_comparison {f : s.moduleFunctor ≅ t.moduleFunctor}
    (h : f.hom ≫ t.inclusionHom = s.inclusionHom) : f = s.comparison t :=
  Retract.eq_isoOfIdempotent s.moduleFunctorRetract t.moduleFunctorRetract _ _ h

end CategoryTheory.NatTrans.PointwiseSplitting

namespace TauCeti.ModuleFunctor

open CategoryTheory.NatTrans

variable {R C M N : Type*} [Semiring R] [Category* C] [MonoidalCategory C]
  [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]

/-- The category of scalar-linear module functors is idempotent complete when its target is. -/
instance isIdempotentComplete [IsIdempotentComplete N] :
    IsIdempotentComplete (ModuleFunctor R C M N) where
  idempotents_split F e he := by
    obtain ⟨s⟩ := nonempty_pointwiseSplitting e.val (congrArg Subtype.val he)
    exact ⟨s.moduleFunctor, s.inclusionHom, s.projectionHom,
      s.inclusionHom_comp_projectionHom, s.projectionHom_comp_inclusionHom⟩

end TauCeti.ModuleFunctor
