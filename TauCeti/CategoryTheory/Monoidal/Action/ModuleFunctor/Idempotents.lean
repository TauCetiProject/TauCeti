/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Retract

/-!
# Equivariant idempotent splittings of module functors

A pointwise retract of a module functor inherits its scalar-linear functor and
invertible module lineators. No preservation of general limits by the action is needed.

## References

* Emily Riehl, *Category Theory in Context*, Example 3.2.14 and Exercise 3.4.vi.
* Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, Definition 7.2.2.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex.
-/

@[expose] public section
noncomputable section

namespace TauCeti.ModuleFunctor

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {R C M N : Type*} [Semiring R] [Category* C] [MonoidalCategory C]
  [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  {F : ModuleFunctor R C M N}

/-- Chosen retracts of the components of an equivariant endomorphism. -/
structure PointwiseSplitting (e : F ⟶ F) where
  /-- The retract objects. -/
  obj : M → N
  /-- The inclusions. -/
  ι : ∀ x, obj x ⟶ F.toFunctor.obj x
  /-- The projections. -/
  π : ∀ x, F.toFunctor.obj x ⟶ obj x
  /-- The retract identity. -/
  ι_π : ∀ x, ι x ≫ π x = 𝟙 _
  /-- The endomorphism is the projection followed by inclusion. -/
  π_ι : ∀ x, π x ≫ ι x = e.val.app x

namespace PointwiseSplitting

variable {e : F ⟶ F} (s : PointwiseSplitting e)

/-- The inclusion is fixed by the equivariant idempotent. -/
@[reassoc (attr := simp)]
lemma inclusion_idempotent (x : M) : s.ι x ≫ e.val.app x = s.ι x := by
  rw [← s.π_ι, ← Category.assoc, s.ι_π, Category.id_comp]

/-- The projection is fixed by the equivariant idempotent. -/
@[reassoc (attr := simp)]
lemma idempotent_projection (x : M) : e.val.app x ≫ s.π x = s.π x := by
  rw [← s.π_ι, Category.assoc, s.ι_π, Category.comp_id]

/-- The ordinary functor defined by the pointwise retract. -/
@[implicit_reducible]
def functor : M ⥤ N where
  obj := s.obj
  map {x y} f := s.ι x ≫ F.toFunctor.map f ≫ s.π y
  map_id x := by rw [F.toFunctor.map_id x, Category.id_comp, s.ι_π]
  map_comp {x y z} f g := by
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc (s.π y), s.π_ι, ← e.val.naturality_assoc g]
    simp only [s.idempotent_projection]

instance : s.functor.Additive where
  map_add := by
    intro x y f g
    change s.ι x ≫ F.toFunctor.map (f + g) ≫ s.π y =
      (s.ι x ≫ F.toFunctor.map f ≫ s.π y) + (s.ι x ≫ F.toFunctor.map g ≫ s.π y)
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

instance : s.functor.Linear R where
  map_smul := by
    intro x y f r
    change s.ι x ≫ F.toFunctor.map (r • f) ≫ s.π y =
      r • (s.ι x ≫ F.toFunctor.map f ≫ s.π y)
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

/-- The natural inclusion into the original functor. -/
def inclusion : s.functor ⟶ F.toFunctor where
  app := s.ι
  naturality {x y} f := by
    change (s.ι x ≫ F.toFunctor.map f ≫ s.π y) ≫ s.ι y = _
    rw [Category.assoc, Category.assoc, s.π_ι, e.val.naturality,
      ← Category.assoc, s.inclusion_idempotent]

/-- The natural projection from the original functor. -/
def projection : F.toFunctor ⟶ s.functor where
  app := s.π
  naturality {x y} f := by
    change _ = s.π x ≫ s.ι x ≫ F.toFunctor.map f ≫ s.π y
    rw [← Category.assoc (s.π x), s.π_ι, ← e.val.naturality_assoc f,
      s.idempotent_projection]

/-- Naturality of the pointwise inclusion in component form. -/
@[reassoc]
lemma map_inclusion {x y : M} (f : x ⟶ y) :
    s.functor.map f ≫ s.ι y = s.ι x ≫ F.toFunctor.map f :=
  s.inclusion.naturality f

instance inclusion_mono (x : M) : Mono (s.ι x) := by
  let r : Retract (s.obj x) (F.toFunctor.obj x) := ⟨s.ι x, s.π x, s.ι_π x⟩
  have : IsSplitMono (s.ι x) := ⟨⟨r.splitMono⟩⟩
  infer_instance

/-- The forward lineator transported through the retract. -/
def lineator (c : C) (x : M) : c ⊙ₗ s.obj x ⟶ s.obj (c ⊙ₗ x) :=
  (c ⊴ₗ s.ι x) ≫ μₗ F.toFunctor c x ≫ s.π (c ⊙ₗ x)

/-- The inverse lineator transported through the retract. -/
def lineatorInv (c : C) (x : M) : s.obj (c ⊙ₗ x) ⟶ c ⊙ₗ s.obj x :=
  s.ι (c ⊙ₗ x) ≫ δₗ F.toFunctor c x ≫ (c ⊴ₗ s.π x)

/-- The inclusion commutes with the transported lineator. -/
@[reassoc (attr := simp)]
lemma lineator_inclusion (c : C) (x : M) :
    s.lineator c x ≫ s.ι (c ⊙ₗ x) = (c ⊴ₗ s.ι x) ≫ μₗ F.toFunctor c x := by
  simp only [lineator, Category.assoc]
  rw [s.π_ι, NatTrans.IsLeftLinear.μₗ_comp_app e.val c x,
    ← Category.assoc, ← actionHomRight_comp, s.inclusion_idempotent]

/-- The projection commutes with the transported lineator. -/
@[reassoc]
lemma projection_lineator (c : C) (x : M) :
    μₗ F.toFunctor c x ≫ s.π (c ⊙ₗ x) = (c ⊴ₗ s.π x) ≫ s.lineator c x := by
  simp only [lineator, ← Category.assoc]
  rw [← actionHomRight_comp, s.π_ι, Category.assoc,
    ← NatTrans.IsLeftLinear.μₗ_comp_app_assoc e.val c x, s.idempotent_projection]

/-- The two transported lineators are inverse in the forward order. -/
@[simp]
lemma lineator_lineatorInv (c : C) (x : M) :
    s.lineator c x ≫ s.lineatorInv c x = 𝟙 _ := by
  change s.lineator c x ≫ (s.ι (c ⊙ₗ x) ≫ δₗ F.toFunctor c x ≫ c ⊴ₗ s.π x) = 𝟙 _
  rw [← Category.assoc, s.lineator_inclusion, Category.assoc,
    Functor.LeftLinear.μₗ_comp_δₗ_assoc, ← actionHomRight_comp, s.ι_π, actionHomRight_id]

/-- The two transported lineators are inverse in the reverse order. -/
@[simp]
lemma lineatorInv_lineator (c : C) (x : M) :
    s.lineatorInv c x ≫ s.lineator c x = 𝟙 _ := by
  simp only [lineator, lineatorInv, Category.assoc]
  rw [← Category.assoc (c ⊴ₗ s.π x), ← actionHomRight_comp, s.π_ι,
    ← NatTrans.IsLeftLinear.app_comp_δₗ_assoc e.val c x]
  simp only [Functor.LeftLinear.δₗ_comp_μₗ_assoc, s.idempotent_projection, s.ι_π]

/-- The pointwise retract inherits coherent lax lineators. -/
instance laxLeftLinear : s.functor.LaxLeftLinear C where
  μₗ := s.lineator
  μₗ_naturality_left {c c'} f x := by
    apply (cancel_mono (s.ι (c' ⊙ₗ x))).mp
    change (f ⊵ₗ s.obj x ≫ s.lineator c' x) ≫ s.ι _ =
      (s.lineator c x ≫ s.functor.map (f ⊵ₗ x)) ≫ s.ι _
    simp only [Category.assoc, s.lineator_inclusion]
    rw [s.map_inclusion, s.lineator_inclusion_assoc, ← μₗ_naturality_left, ← action_exchange_assoc]
  μₗ_naturality_right c {x y} f := by
    apply (cancel_mono (s.ι (c ⊙ₗ y))).mp
    change (c ⊴ₗ s.functor.map f ≫ s.lineator c y) ≫ s.ι _ =
      (s.lineator c x ≫ s.functor.map (c ⊴ₗ f)) ≫ s.ι _
    simp only [Category.assoc, s.lineator_inclusion]
    rw [s.map_inclusion, s.lineator_inclusion_assoc, ← μₗ_naturality_right, ← Category.assoc,
      ← actionHomRight_comp, s.map_inclusion, actionHomRight_comp, Category.assoc]
  μₗ_associativity c d x := by
    apply (cancel_mono (s.ι (c ⊙ₗ (d ⊙ₗ x)))).mp
    change (s.lineator (c ⊗ d) x ≫ s.functor.map (αₗ c d x).hom) ≫ s.ι _ =
      ((αₗ c d (s.obj x)).hom ≫ c ⊴ₗ s.lineator d x ≫
        s.lineator c (d ⊙ₗ x)) ≫ s.ι _
    simp only [Category.assoc, s.lineator_inclusion]
    rw [s.map_inclusion, ← Category.assoc, s.lineator_inclusion,
      Category.assoc, μₗ_associativity, ← Category.assoc (c ⊴ₗ s.lineator d x),
      ← actionHomRight_comp, s.lineator_inclusion, actionHomRight_comp]
    simp
  μₗ_unitality x := by
    apply (cancel_mono (s.ι x)).mp
    change (λₗ (s.obj x)).hom ≫ s.ι x =
      (s.lineator (𝟙_ C) x ≫ s.functor.map (λₗ x).hom) ≫ s.ι x
    rw [Category.assoc, s.map_inclusion, ← Category.assoc,
      s.lineator_inclusion, Category.assoc, ← μₗ_unitality]
    exact actionUnitIso_hom_naturality (s.ι x)

instance lineator_isIso (c : C) (x : M) : IsIso (s.lineator c x) :=
  ⟨⟨s.lineatorInv c x, s.lineator_lineatorInv c x, s.lineatorInv_lineator c x⟩⟩

instance functor_lineator_isIso (c : C) (x : M) : IsIso (μₗ s.functor c x) := by
  change IsIso (s.lineator c x)
  infer_instance

/-- The retract is a scalar-linear module functor. -/
@[implicit_reducible]
def moduleFunctor : ModuleFunctor R C M N where
  toFunctor := s.functor
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := Functor.LeftLinear.ofLaxLeftLinear s.functor

/-- The objects of the lifted module functor are the chosen retract objects. -/
@[simp]
lemma moduleFunctor_obj (x : M) : s.moduleFunctor.toFunctor.obj x = s.obj x := rfl

/-- The underlying arrow map of the lifted module functor. -/
@[simp]
lemma moduleFunctor_map {x y : M} (f : x ⟶ y) :
    s.moduleFunctor.toFunctor.map f = s.ι x ≫ F.toFunctor.map f ≫ s.π y := rfl

/-- The forward module lineator is the transported lineator. -/
@[simp]
lemma moduleFunctor_μₗ (c : C) (x : M) :
    μₗ s.moduleFunctor.toFunctor c x =
      (c ⊴ₗ s.ι x) ≫ μₗ F.toFunctor c x ≫ s.π (c ⊙ₗ x) :=
  Functor.LeftLinear.ofLaxLeftLinear_μₗ s.functor c x

/-- The inverse module lineator is the transported inverse. -/
@[simp]
lemma moduleFunctor_δₗ (c : C) (x : M) :
    δₗ s.moduleFunctor.toFunctor c x =
      s.ι (c ⊙ₗ x) ≫ δₗ F.toFunctor c x ≫ (c ⊴ₗ s.π x) := by
  dsimp only [moduleFunctor]
  rw [Functor.LeftLinear.ofLaxLeftLinear_δₗ s.functor c x]
  change CategoryTheory.inv (s.lineator c x) = s.lineatorInv c x
  exact IsIso.inv_eq_of_hom_inv_id (s.lineator_lineatorInv c x)

/-- The equivariant inclusion of the lifted module functor. -/
def inclusionHom : s.moduleFunctor ⟶ F :=
  ⟨s.inclusion, ⟨by
    intro c x
    change μₗ s.moduleFunctor.toFunctor c x ≫ s.ι _ = (c ⊴ₗ s.ι x) ≫ _
    rw [s.moduleFunctor_μₗ]
    exact s.lineator_inclusion c x⟩⟩

/-- The equivariant projection onto the lifted module functor. -/
def projectionHom : F ⟶ s.moduleFunctor :=
  ⟨s.projection, ⟨by
    intro c x
    change μₗ F.toFunctor c x ≫ s.π _ = (c ⊴ₗ s.π x) ≫ μₗ s.moduleFunctor.toFunctor c x
    rw [s.moduleFunctor_μₗ]
    exact s.projection_lineator c x⟩⟩

/-- The inclusion is the chosen pointwise inclusion. -/
@[simp] lemma inclusionHom_app (x : M) : s.inclusionHom.val.app x = s.ι x := rfl

/-- The projection is the chosen pointwise projection. -/
@[simp] lemma projectionHom_app (x : M) : s.projectionHom.val.app x = s.π x := rfl

/-- The lifted inclusion followed by projection is the identity. -/
@[simp] lemma inclusionHom_projectionHom :
    s.inclusionHom ≫ s.projectionHom = 𝟙 s.moduleFunctor := by
  apply hom_ext
  ext x
  exact s.ι_π x

/-- The lifted projection followed by inclusion is the original endomorphism. -/
@[simp] lemma projectionHom_inclusionHom : s.projectionHom ≫ s.inclusionHom = e := by
  apply hom_ext
  ext x
  exact s.π_ι x

variable (t : PointwiseSplitting e)

/-- The canonical equivariant comparison between two pointwise splittings. -/
def comparison : s.moduleFunctor ≅ t.moduleFunctor where
  hom := s.inclusionHom ≫ t.projectionHom
  inv := t.inclusionHom ≫ s.projectionHom
  hom_inv_id := by
    apply hom_ext
    ext x
    change (s.ι x ≫ t.π x) ≫ (t.ι x ≫ s.π x) = 𝟙 _
    rw [Category.assoc, ← Category.assoc (t.π x), t.π_ι,
      s.idempotent_projection, s.ι_π]
  inv_hom_id := by
    apply hom_ext
    ext x
    change (t.ι x ≫ s.π x) ≫ (s.ι x ≫ t.π x) = 𝟙 _
    rw [Category.assoc, ← Category.assoc (s.π x), s.π_ι,
      t.idempotent_projection, t.ι_π]

/-- The comparison preserves the inclusions. -/
@[reassoc (attr := simp)]
lemma comparison_hom_inclusion :
    (s.comparison t).hom ≫ t.inclusionHom = s.inclusionHom := by
  apply hom_ext
  ext x
  change (s.ι x ≫ t.π x) ≫ t.ι x = s.ι x
  rw [Category.assoc, t.π_ι, s.inclusion_idempotent]

/-- The forward comparison is the inclusion followed by the other projection. -/
@[simp]
lemma comparison_hom_app (x : M) :
    (s.comparison t).hom.val.app x = s.ι x ≫ t.π x := rfl

/-- The inverse comparison reverses the two choices. -/
@[simp]
lemma comparison_inv_app (x : M) :
    (s.comparison t).inv.val.app x = t.ι x ≫ s.π x := rfl

/-- The comparison preserves the projections. -/
@[reassoc (attr := simp)]
lemma projection_comparison_hom :
    s.projectionHom ≫ (s.comparison t).hom = t.projectionHom := by
  apply hom_ext
  ext x
  change s.π x ≫ s.ι x ≫ t.π x = t.π x
  rw [← Category.assoc, s.π_ι, t.idempotent_projection]

/-- The inverse comparison preserves the inclusions. -/
@[reassoc (attr := simp)]
lemma comparison_inv_inclusion :
    (s.comparison t).inv ≫ s.inclusionHom = t.inclusionHom :=
  t.comparison_hom_inclusion s

/-- The inverse comparison preserves the projections. -/
@[reassoc (attr := simp)]
lemma projection_comparison_inv :
    t.projectionHom ≫ (s.comparison t).inv = s.projectionHom :=
  t.projection_comparison_hom s

/-- A map preserving the inclusion is the canonical comparison. -/
lemma comparison_hom_unique (f : s.moduleFunctor ⟶ t.moduleFunctor)
    (h : f ≫ t.inclusionHom = s.inclusionHom) : f = (s.comparison t).hom := by
  calc
    f = f ≫ (t.inclusionHom ≫ t.projectionHom) := by simp
    _ = (f ≫ t.inclusionHom) ≫ t.projectionHom := (Category.assoc _ _ _).symm
    _ = (s.comparison t).hom := by rw [h]; rfl

/-- The equivariant isomorphism preserving inclusions is unique. -/
lemma comparison_unique (f : s.moduleFunctor ≅ t.moduleFunctor)
    (h : f.hom ≫ t.inclusionHom = s.inclusionHom) : f = s.comparison t :=
  Iso.ext (s.comparison_hom_unique t f.hom h)

end PointwiseSplitting

/-- An idempotent-complete target supplies pointwise retracts of every equivariant idempotent. -/
theorem nonempty_pointwiseSplitting [IsIdempotentComplete N] (e : F ⟶ F)
    (he : e ≫ e = e) : Nonempty (PointwiseSplitting e) := by
  have h : ∀ x : M, ∃ (K : N) (i : K ⟶ F.toFunctor.obj x)
      (p : F.toFunctor.obj x ⟶ K), i ≫ p = 𝟙 K ∧ p ≫ i = e.val.app x := by
    intro x
    exact IsIdempotentComplete.idempotents_split _ _ (congr_app (congrArg Subtype.val he) x)
  choose K i p hi hp using h
  exact ⟨⟨K, i, p, hi, hp⟩⟩

/-- The category of scalar-linear module functors is idempotent complete when its target is. -/
instance isIdempotentComplete [IsIdempotentComplete N] :
    IsIdempotentComplete (ModuleFunctor R C M N) where
  idempotents_split F e he := by
    obtain ⟨s⟩ := nonempty_pointwiseSplitting e he
    exact ⟨s.moduleFunctor, s.inclusionHom, s.projectionHom,
      s.inclusionHom_projectionHom, s.projectionHom_inclusionHom⟩

end TauCeti.ModuleFunctor
