/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Subfunctor.Sieves
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.CategoryTheory.Subfunctor.Image

import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Representations of subfunctors

This file records the compatibility of a representing equivalence with the underlying functor
when the represented presheaf is a subfunctor. For subfunctors of a representable presheaf
`yoneda.obj (op A)` on `Dᵒᵖ`, inclusion and equality are tested on the points `A ⟶ B`, and
membership in the range of `yoneda.map q.op` is factorization through `q`.

The points of a corepresentable subfunctor are the points which factor through its universal point
(`CategoryTheory.Functor.CorepresentableBy.exists_map_homEquiv_eq_iff_mem`).
When the classifying maps of a smaller subfunctor are exactly the maps factoring through an
epimorphism, its target corepresents the smaller subfunctor
(`CategoryTheory.Functor.CorepresentableBy.ofEpiOfLE`).

For a full and faithful functor `φ : C' ⥤ C` and a sieve `R : Subfunctor H_A` cut out uniquely
by factoring through `q : φ.obj A ⟶ b`, `CategoryTheory.Subfunctor.quotientSieveIso` identifies
`φ ⋙ H_b ≅ R.toFunctor`.

It also gives a criterion for the inclusion of a subfunctor `U` of a functor `Y : C ⥤ Type` to be
relatively representable with respect to `uliftCoyoneda`, that is, for its pull-back along every
point `Hom(A, -) ⟶ Y` to be corepresentable over `Hom(A, -)`
(`CategoryTheory.Subfunctor.relativelyRepresentable_ι_of_forall_exists_epi`): it suffices that for
every point `y ∈ Y(A)` there is an epimorphism `φ : A ⟶ B` through which exactly the morphisms
along which `y` lands in `U` factor. For functors on commutative rings, such inclusions are the
affine ones; examples are the loci where given elements vanish (with `φ` a quotient map) or become
units (with `φ` a localization).

Dually, for a monomorphism `f : G ⟶ F` of presheaves there is a criterion for `f` to be relatively
representable with respect to `uliftYoneda` by morphisms with a given property
(`CategoryTheory.MorphismProperty.relative_uliftYoneda_of_forall_exists_mono`). Conversely, the
points of `F` which come from `G` are described by the representing objects
(`CategoryTheory.Functor.relativelyRepresentable.map_mem_range_iff`).

## References

* `quotientSieveIso` is adapted from `src/Lib/Cohomology/TorsionTheories.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
  generalized to arbitrary `CorepresentableBy` functors.
-/

public section

open CategoryTheory Opposite

universe u v u' v' w

namespace CategoryTheory.Subfunctor

/-- Mapping in a subfunctor sends an element to the image of its underlying value. -/
@[simp]
theorem toFunctor_map_val {C : Type u} [Category.{v} C] {F : C ⥤ Type w}
    (G : Subfunctor F) {X Y : C} (f : X ⟶ Y) (x : G.toFunctor.obj X) :
    (G.toFunctor.map f x).val = F.map f x.val := rfl

section Yoneda

variable {D : Type u} [Category.{v} D] {A : D}

/-- Subfunctors of `yoneda.obj (op A)` are compared on their points `A ⟶ B`. -/
theorem le_iff_forall_op_mem {G G' : Subfunctor (yoneda.obj (Opposite.op A))} :
    G ≤ G' ↔ ∀ (B : D) (φ : A ⟶ B),
      φ.op ∈ G.obj (Opposite.op (Opposite.op B)) → φ.op ∈ G'.obj (Opposite.op (Opposite.op B)) :=
  ⟨fun h _ _ hφ ↦ h _ hφ, fun h B φ hφ ↦ h B.unop.unop φ.unop hφ⟩

/-- Subfunctors of `yoneda.obj (op A)` are equal when they have the same points `A ⟶ B`. -/
theorem eq_iff_forall_op_mem {G G' : Subfunctor (yoneda.obj (Opposite.op A))} :
    G = G' ↔ ∀ (B : D) (φ : A ⟶ B),
      φ.op ∈ G.obj (Opposite.op (Opposite.op B)) ↔ φ.op ∈ G'.obj (Opposite.op (Opposite.op B)) := by
  simp only [le_antisymm_iff, le_iff_forall_op_mem]
  exact ⟨fun h B φ ↦ ⟨h.1 B φ, h.2 B φ⟩, fun h ↦ ⟨fun B φ ↦ (h B φ).1, fun B φ ↦ (h B φ).2⟩⟩

/-- A point `A ⟶ B` lies in the range of `yoneda.map q.op` exactly when it factors through
`q`. -/
theorem mem_range_yoneda_map_op_iff {A' : D} (q : A ⟶ A') {B : D} (φ : A ⟶ B) :
    φ.op ∈ (range (yoneda.map q.op)).obj (Opposite.op (Opposite.op B)) ↔
      ∃ ψ : A' ⟶ B, q ≫ ψ = φ := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ.unop, Quiver.Hom.op_inj hψ⟩, fun ⟨ψ, hψ⟩ ↦ ⟨ψ.op, ?_⟩⟩
  simp [← hψ]

/-- The action of `yoneda.obj (op A)` on a morphism, read on underlying arrows `A ⟶ B`. -/
theorem unop_yoneda_obj_op_map {B C : Dᵒᵖᵒᵖ} (i : B ⟶ C)
    (φ : (yoneda.obj (Opposite.op A)).obj B) :
    ((yoneda.obj (Opposite.op A)).map i φ).unop = φ.unop ≫ i.unop.unop := by
  simp only [yoneda_obj_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, unop_comp]

/-- Restricting the point `φ.op` of `yoneda.obj (op A)` along `v.op.op` gives `(φ ≫ v).op`. -/
theorem yoneda_obj_map_op_op {B C : D} (φ : A ⟶ B) (v : B ⟶ C) :
    (yoneda.obj (Opposite.op A)).map v.op.op φ.op = (φ ≫ v).op :=
  Quiver.Hom.unop_inj (unop_yoneda_obj_op_map _ _)

/-- An arrow `v.op` lies in the sieve of the point `φ.op` of `yoneda.obj (op A)` with respect to a
subfunctor `G` exactly when `φ ≫ v` lies in `G`. -/
theorem mem_sieveOfSection_op_iff (G : Subfunctor (yoneda.obj (Opposite.op A))) {B C : D}
    (φ : A ⟶ B) (v : B ⟶ C) :
    G.sieveOfSection (U := Opposite.op (Opposite.op B)) φ.op v.op ↔
      (φ ≫ v).op ∈ G.obj (Opposite.op (Opposite.op C)) := by
  rw [← yoneda_obj_map_op_op]
  exact Iff.rfl

/-- A point `φ : A' ⟶ B` lies in the preimage of `G` along `yoneda.map ψ.op` exactly when
`ψ ≫ φ` lies in `G`. -/
theorem op_mem_preimage_yoneda_map_op_iff {A' : D} (ψ : A ⟶ A')
    (G : Subfunctor (yoneda.obj (Opposite.op A))) {B : D} (φ : A' ⟶ B) :
    φ.op ∈ (G.preimage (yoneda.map ψ.op)).obj (Opposite.op (Opposite.op B)) ↔
      (ψ ≫ φ).op ∈ G.obj (Opposite.op (Opposite.op B)) := by
  simp only [preimage_obj, Set.mem_preimage, yoneda_map_app, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk, op_comp]

end Yoneda

section QuotientSieve

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
  {H_A : C' ⥤ Type w} {A : C'} (e_A : H_A.CorepresentableBy A)
  {H_b : C ⥤ Type w} {b : C} (e_b : H_b.CorepresentableBy b)
  (q : φ.obj A ⟶ b)

/-- Given a full and faithful functor `φ : C' ⥤ C` and a morphism `q : φ.obj A ⟶ b`,
precomposition with `q` followed by lifting along `φ` defines a natural transformation
`φ ⋙ H_b ⟶ H_A`. -/
noncomputable def quotientSieveHom [φ.Full] [φ.Faithful] : (φ ⋙ H_b) ⟶ H_A where
  app d := TypeCat.ofHom fun x ↦ e_A.homEquiv (φ.preimage (q ≫ e_b.homEquiv.symm x))
  naturality {d d'} f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    simp only [Functor.comp_map, ConcreteCategory.comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk]
    rw [← e_A.homEquiv_comp, ← e_b.homEquiv_symm_comp, ← Category.assoc, φ.preimage_comp,
      φ.preimage_map]

/-- Evaluating `quotientSieveHom` on `x : H_b.obj (φ.obj d)` lifts `q ≫ e_b.homEquiv.symm x`
along `φ` and applies `e_A.homEquiv`. -/
@[simp]
theorem quotientSieveHom_app_apply [φ.Full] [φ.Faithful] (d : C') (x : H_b.obj (φ.obj d)) :
    ConcreteCategory.hom (X := H_b.obj (φ.obj d)) (Y := H_A.obj d)
      ((quotientSieveHom φ e_A e_b q).app d) x =
      e_A.homEquiv (φ.preimage (q ≫ e_b.homEquiv.symm x)) :=
  (rfl)

variable (R : Subfunctor H_A)

/-- When `R` consists of morphisms whose images under `φ` factor uniquely through `q`,
`quotientSieveHom` is a monomorphism. -/
theorem mono_quotientSieveHom [φ.Full] [φ.Faithful]
    (h_factor : ∀ {d : C'} (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d →
      ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d) :
    Mono (quotientSieveHom φ e_A e_b q) := by
  have : ∀ d, Mono ((quotientSieveHom φ e_A e_b q).app d) := fun d ↦
    (mono_iff_injective _).mpr fun x₁ x₂ hx ↦ by
      simp only [Functor.comp_obj, quotientSieveHom_app_apply] at hx
      have hpre : φ.preimage (q ≫ e_b.homEquiv.symm x₁) =
          φ.preimage (q ≫ e_b.homEquiv.symm x₂) := e_A.homEquiv.injective hx
      have hmem : e_A.homEquiv (φ.preimage (q ≫ e_b.homEquiv.symm x₂)) ∈ R.obj d :=
        h_mem _ _ (φ.map_preimage _).symm
      obtain ⟨g, _, huniq⟩ := h_factor _ hmem
      have h1 : e_b.homEquiv.symm x₁ = g := huniq _ (by rw [← hpre, φ.map_preimage])
      have h2 : e_b.homEquiv.symm x₂ = g := huniq _ (φ.map_preimage _).symm
      exact e_b.homEquiv.symm.injective (h1.trans h2.symm)
  exact NatTrans.mono_of_mono_app _

/-- When `R` consists of morphisms whose images under `φ` factor through `q`, the range
of `quotientSieveHom` is `R`. -/
theorem range_quotientSieveHom [φ.Full] [φ.Faithful]
    (h_factor : ∀ {d : C'} (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d →
      ∃ g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d) :
    range (quotientSieveHom φ e_A e_b q) = R :=
  Subfunctor.ext (funext fun d ↦ Set.ext fun y ↦ by
    constructor
    · rintro ⟨x, rfl⟩
      simp only [Functor.comp_obj, quotientSieveHom_app_apply]
      exact h_mem _ _ (φ.map_preimage _).symm
    · intro hy
      obtain ⟨g, hg⟩ := h_factor (e_A.homEquiv.symm y) (by simpa using hy)
      refine ⟨e_b.homEquiv g, ?_⟩
      simp only [Functor.comp_obj, quotientSieveHom_app_apply, Equiv.symm_apply_apply, hg,
        φ.preimage_map, Equiv.apply_symm_apply])

/-- When `φ : C' ⥤ C` is full and faithful and a sieve `R : Subfunctor H_A` consists of those
morphisms `f : A ⟶ d` for which `φ.map f` factors uniquely through `q : φ.obj A ⟶ b`, composition
with `q` identifies `φ ⋙ H_b` with `R.toFunctor`. -/
noncomputable def quotientSieveIso [φ.Full] [φ.Faithful]
    (h_factor : ∀ {d : C'} (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d →
      ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d) :
    (φ ⋙ H_b) ≅ R.toFunctor :=
  have := R.mono_quotientSieveHom φ e_A e_b q h_factor h_mem
  isoOfRangeEq (quotientSieveHom φ e_A e_b q)
    (R.range_quotientSieveHom φ e_A e_b q (fun f hf ↦ (h_factor f hf).exists) h_mem)

/-- Composing the forward map of `quotientSieveIso` with `R.ι` recovers `quotientSieveHom`. -/
@[reassoc (attr := simp)]
theorem quotientSieveIso_hom_ι [φ.Full] [φ.Faithful]
    (h_factor : ∀ {d : C'} (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d →
      ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d) :
    (R.quotientSieveIso φ e_A e_b q h_factor h_mem).hom ≫ R.ι =
      quotientSieveHom φ e_A e_b q :=
  have := R.mono_quotientSieveHom φ e_A e_b q h_factor h_mem
  isoOfRangeEq_hom_ι _
    (R.range_quotientSieveHom φ e_A e_b q (fun f hf ↦ (h_factor f hf).exists) h_mem)

/-- Evaluating the forward map of `quotientSieveIso` on `x : H_b.obj (φ.obj d)` lifts
`q ≫ e_b.homEquiv.symm x` along `φ` and applies `e_A.homEquiv`. -/
@[simp]
theorem quotientSieveIso_hom_app_apply [φ.Full] [φ.Faithful]
    (h_factor : ∀ {d : C'} (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d →
      ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d)
    (d : C') (x : H_b.obj (φ.obj d)) :
    (ConcreteCategory.hom (X := H_b.obj (φ.obj d)) (Y := ↥(R.obj d))
      ((R.quotientSieveIso φ e_A e_b q h_factor h_mem).hom.app d) x).val =
      e_A.homEquiv (φ.preimage (q ≫ e_b.homEquiv.symm x)) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (R.quotientSieveIso_hom_ι φ e_A e_b q h_factor h_mem) d) x
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, ι_app, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk, Functor.comp_obj, quotientSieveHom_app_apply] using h

/-- The inverse of `quotientSieveIso` at `y : R.toFunctor.obj d` sends `y` to the unique
morphism `g : b ⟶ φ.obj d` factoring `φ.map (e_A.homEquiv.symm y.val)` through `q`. -/
theorem quotientSieveIso_inv_app_spec [φ.Full] [φ.Faithful]
    (h_factor : ∀ {d : C'} (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d →
      ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d)
    (d : C') (y : R.toFunctor.obj d) :
    q ≫ e_b.homEquiv.symm ((R.quotientSieveIso φ e_A e_b q h_factor h_mem).inv.app d y) =
      φ.map (e_A.homEquiv.symm y.val) := by
  have h := ConcreteCategory.congr_hom
    ((R.quotientSieveIso φ e_A e_b q h_factor h_mem).inv_hom_id_app d) y
  have hval : e_A.homEquiv (φ.preimage (q ≫ e_b.homEquiv.symm
      ((R.quotientSieveIso φ e_A e_b q h_factor h_mem).inv.app d y))) = y.val := by
    simpa only [ConcreteCategory.comp_apply, NatTrans.id_app, ConcreteCategory.id_apply,
      Functor.comp_obj, toFunctor_obj, quotientSieveIso_hom_app_apply] using congrArg Subtype.val h
  have hpre : φ.preimage (q ≫ e_b.homEquiv.symm
      ((R.quotientSieveIso φ e_A e_b q h_factor h_mem).inv.app d y)) =
      e_A.homEquiv.symm y.val := by
    rw [← hval, Equiv.symm_apply_apply]
  rw [← hpre, φ.map_preimage]

end QuotientSieve

/-- The inclusion of a subfunctor `U` of `Y : C ⥤ Type` is relatively representable with respect to
`uliftCoyoneda` as soon as, for every point `y ∈ Y(A)`, there is an epimorphism `φ : A ⟶ B` such
that `y` lands in `U` along a morphism `g : A ⟶ D` exactly when `g` factors through `φ`: the
pull-back of `U` along the point `Hom(A, -) ⟶ Y` given by `y` is then `Hom(B, -)`. -/
theorem relativelyRepresentable_ι_of_forall_exists_epi {C : Type u} [Category.{v} C]
    {Y : C ⥤ Type (max w v)} (U : Subfunctor Y)
    (h : ∀ (A : C) (y : Y.obj A), ∃ (B : C) (φ : A ⟶ B), Epi φ ∧
      ∀ ⦃D : C⦄ (g : A ⟶ D), Y.map g y ∈ U.obj D ↔ ∃ g' : B ⟶ D, φ ≫ g' = g) :
    (uliftCoyoneda.{w} : Cᵒᵖ ⥤ C ⥤ Type (max w v)).relativelyRepresentable U.ι := by
  intro a p
  obtain ⟨y, rfl⟩ := uliftCoyonedaEquiv.{w}.symm.surjective p
  obtain ⟨B, φ, hφ, hU⟩ := h a.unop y
  -- The point `Hom(B, -) ⟶ Y` given by the image of `y` in `Y(B)` lands in `U`.
  have hrange : Subfunctor.range (uliftCoyoneda.{w}.map φ.op ≫ uliftCoyonedaEquiv.symm y) ≤ U := by
    rintro D _ ⟨⟨k⟩, rfl⟩
    simpa using (hU (φ ≫ k)).2 ⟨k, rfl⟩
  refine ⟨op B, φ.op, Subfunctor.lift _ hrange, NatTrans.isPullback_of_preimage_range _ _ _ _
    (Subfunctor.lift_ι _ hrange) ?_⟩
  -- The pull-back of `U` along the point `y` consists of the morphisms that factor through `φ`.
  ext D ⟨k⟩
  simpa [Subfunctor.range_ι, ULift.ext_iff] using hU k

end CategoryTheory.Subfunctor

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {F G : Cᵒᵖ ⥤ Type (max w v)} {f : G ⟶ F}

/-- Let `f : G ⟶ F` be a relatively representable morphism of presheaves and `x : h_X ⟶ F` a point.
The image of `x` along `φ : Y ⟶ X` comes from `G` exactly when `φ` factors through the projection
from the object representing `G ×_F h_X`. -/
theorem Functor.relativelyRepresentable.map_mem_range_iff
    (hf : uliftYoneda.{w}.relativelyRepresentable f) {X Y : C} (x : uliftYoneda.{w}.obj X ⟶ F)
    (φ : Y ⟶ X) : F.map φ.op (uliftYonedaEquiv x) ∈ (Subfunctor.range f).obj (.op Y) ↔
      ∃ ψ : Y ⟶ hf.pullback x, ψ ≫ hf.snd x = φ := by
  have hφ : F.map φ.op (uliftYonedaEquiv x) = uliftYonedaEquiv (uliftYoneda.map φ ≫ x) :=
    uliftYonedaEquiv_naturality x φ.op
  rw [hφ]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨hf.lift (uliftYonedaEquiv.symm y) φ (uliftYonedaEquiv.injective ?_), hf.lift_snd ..⟩
    rw [uliftYonedaEquiv_comp, Equiv.apply_symm_apply, hy]
  · rintro ⟨ψ, rfl⟩
    refine ⟨uliftYonedaEquiv (uliftYoneda.map ψ ≫ hf.fst x), ?_⟩
    rw [← uliftYonedaEquiv_comp, Category.assoc, hf.w x, Functor.map_comp, Category.assoc]

/-- A monomorphism `f : G ⟶ F` of presheaves is relatively representable by morphisms with the
property `P` as soon as, for every point `x ∈ F(X)`, there is a monomorphism `q : Z ⟶ X` with the
property `P` such that the image of `x` along `φ : Y ⟶ X` comes from `G` exactly when `φ` factors
through `q`: the pullback of `G` along the point `Hom(-, X) ⟶ F` given by `x` is then
`Hom(-, Z)`. -/
theorem MorphismProperty.relative_uliftYoneda_of_forall_exists_mono {P : MorphismProperty C}
    [P.RespectsIso] [Mono f]
    (h : ∀ (X : C) (x : F.obj (.op X)), ∃ (Z : C) (q : Z ⟶ X), Mono q ∧ P q ∧
      ∀ ⦃Y : C⦄ (φ : Y ⟶ X), F.map φ.op x ∈ (Subfunctor.range f).obj (.op Y) ↔
        ∃ ψ : Y ⟶ Z, ψ ≫ q = φ) :
    P.relative uliftYoneda.{w} f := by
  refine .of_exists fun X g ↦ ?_
  obtain ⟨x, rfl⟩ := uliftYonedaEquiv.symm.surjective g
  obtain ⟨Z, q, _, hq, hZ⟩ := h X x
  obtain ⟨z, hz⟩ := (hZ q).mpr ⟨𝟙 Z, Category.id_comp q⟩
  refine ⟨Z, uliftYonedaEquiv.symm z, q, NatTrans.isPullback_of_preimage_range _ _ _ _ ?_ ?_, hq⟩
  · rw [uliftYonedaEquiv_symm_comp, uliftYonedaEquiv_symm_naturality_left, hz]
  · ext Y ⟨φ⟩
    simpa [ULift.ext_iff] using hZ φ

end CategoryTheory

namespace CategoryTheory.Functor.RepresentableBy

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} {G : Subfunctor F} {Y : C}

/-- The element classified by a composite in a represented subfunctor is the corresponding
restriction of the underlying element. -/
theorem homEquiv_comp_val (e : G.toFunctor.RepresentableBy Y) {X X' : C}
    (f : X ⟶ X') (g : X' ⟶ Y) :
    (e.homEquiv (f ≫ g)).val = F.map f.op (e.homEquiv g).val := by
  simpa only [Subfunctor.toFunctor_map_val] using congrArg Subtype.val (e.homEquiv_comp f g)

section Yoneda

variable {D : Type u} [Category.{v} D] {A : D} {G : Subfunctor (yoneda.obj (Opposite.op A))}
  {Y : Dᵒᵖ} (e : G.toFunctor.RepresentableBy Y)

/-- The universal point `A ⟶ Y.unop` of a representation of a subfunctor of `yoneda.obj (op A)`.
-/
def universalPoint : A ⟶ Y.unop := (e.homEquiv (𝟙 Y)).val.unop

/-- The universal point is the element of the subfunctor classified by `𝟙 Y`. -/
theorem op_universalPoint : e.universalPoint.op = (e.homEquiv (𝟙 Y)).val := (rfl)

/-- A representation of a subfunctor of `yoneda.obj (op A)` sends `v.op` to the point
`universalPoint e ≫ v`. -/
theorem homEquiv_op_val {B : D} (v : Y.unop ⟶ B) :
    (e.homEquiv v.op).val = (e.universalPoint ≫ v).op := by
  rw [← Category.comp_id v.op, homEquiv_comp_val, ← op_universalPoint]
  exact Subfunctor.yoneda_obj_map_op_op e.universalPoint v

/-- Morphisms out of the representing object are determined by their composite with the universal
point. -/
theorem ext_of_universalPoint_comp {B : D} {v w : Y.unop ⟶ B}
    (h : e.universalPoint ≫ v = e.universalPoint ≫ w) : v = w :=
  Quiver.Hom.op_inj <| e.homEquiv.injective <| Subtype.ext <| by
    rw [homEquiv_op_val, homEquiv_op_val, h]

/-- Every point of the subfunctor factors through the universal point. -/
theorem exists_universalPoint_comp_eq {B : D} (φ : A ⟶ B)
    (hφ : φ.op ∈ G.obj (Opposite.op (Opposite.op B))) :
    ∃ v : Y.unop ⟶ B, e.universalPoint ≫ v = φ :=
  ⟨(e.homEquiv.symm ⟨φ.op, hφ⟩).unop, Quiver.Hom.op_inj (by
    rw [← homEquiv_op_val]
    exact congrArg Subtype.val (e.homEquiv.apply_symm_apply _))⟩

/-- Every composite with the universal point is a point of the subfunctor. -/
theorem universalPoint_comp_mem {B : D} (v : Y.unop ⟶ B) :
    (e.universalPoint ≫ v).op ∈ G.obj (Opposite.op (Opposite.op B)) := by
  rw [← homEquiv_op_val]
  exact (e.homEquiv v.op).property

/-- The points of the subfunctor are exactly the composites with the universal point. -/
theorem op_mem_iff_exists_universalPoint_comp_eq {B : D} (φ : A ⟶ B) :
    φ.op ∈ G.obj (Opposite.op (Opposite.op B)) ↔ ∃ v : Y.unop ⟶ B, e.universalPoint ≫ v = φ :=
  ⟨e.exists_universalPoint_comp_eq φ, fun ⟨v, hv⟩ ↦ hv ▸ e.universalPoint_comp_mem v⟩

end Yoneda

end CategoryTheory.Functor.RepresentableBy

namespace CategoryTheory.Functor.CorepresentableBy

variable {C : Type u} [Category.{v} C] {F : C ⥤ Type w} {V : Subfunctor F} {E A : C}

/-- The points of a corepresentable subfunctor `V` of `F` are the points of `F` which factor through
the universal point of `V`. -/
theorem exists_map_homEquiv_eq_iff_mem (h : V.toFunctor.CorepresentableBy E) {y : F.obj A} :
    (∃ φ : E ⟶ A, F.map φ (h.homEquiv (𝟙 E)).val = y) ↔ y ∈ V.obj A := by
  have key (φ : E ⟶ A) : F.map φ (h.homEquiv (𝟙 E)).val = (h.homEquiv φ).val :=
    congrArg Subtype.val (h.homEquiv_eq φ).symm
  simp only [key]
  exact ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ (h.homEquiv φ).property,
    fun hy ↦ ⟨h.homEquiv.symm ⟨y, hy⟩, congrArg Subtype.val (h.homEquiv.apply_symm_apply _)⟩⟩

section Epi

variable {S T : Subfunctor F} {X Y : C} (e : T.toFunctor.CorepresentableBy X)
  (hST : S ≤ T) (q : X ⟶ Y) [Epi q]
  (hS : ∀ ⦃B : C⦄ (f : X ⟶ B), (e.homEquiv f).val ∈ S.obj B ↔ ∃ g, q ≫ g = f)

/-- A subfunctor of a corepresented functor is corepresented by the target of an epimorphism
if its points are classified by exactly the maps that factor through that epimorphism. -/
noncomputable def ofEpiOfLE : S.toFunctor.CorepresentableBy Y where
  homEquiv {B} := Equiv.ofBijective
    (fun g ↦ ⟨(e.homEquiv (q ≫ g)).val, (hS _).mpr ⟨g, rfl⟩⟩) <| by
    refine ⟨fun g g' h ↦ ?_, fun x ↦ ?_⟩
    · exact (cancel_epi q).mp (e.homEquiv.injective (Subtype.ext (Subtype.mk.inj h)))
    · let f := e.homEquiv.symm ⟨x.val, hST B x.property⟩
      have hx : e.homEquiv f = ⟨x.val, hST B x.property⟩ := e.homEquiv.apply_symm_apply _
      obtain ⟨g, hg⟩ := (hS f).mp (by rw [hx]; exact x.property)
      refine ⟨g, Subtype.ext ?_⟩
      dsimp only
      rw [hg, hx]
  homEquiv_comp f g := by
    apply Subtype.ext
    -- Both subfunctor maps act by the ambient functor map on underlying values.
    rw [Subfunctor.toFunctor_map_val]
    -- The forward map of the equivalence classifies the composite with q.
    change (e.homEquiv (q ≫ (g ≫ f))).val = F.map f (e.homEquiv (q ≫ g)).val
    rw [← Category.assoc, e.homEquiv_comp, Subfunctor.toFunctor_map_val]

/-- The point classified in the subfunctor is the ambient point classified by the composite. -/
@[simp↓]
theorem ofEpiOfLE_homEquiv_val {B : C} (g : Y ⟶ B) :
    ((e.ofEpiOfLE hST q hS).homEquiv g).val = (e.homEquiv (q ≫ g)).val := (rfl)

/-- The classifying map of a subfunctor point restricts along the epimorphism to its ambient
classifying map. -/
@[reassoc]
theorem comp_ofEpiOfLE_homEquiv_symm {B : C} (x : S.toFunctor.obj B) :
    q ≫ (e.ofEpiOfLE hST q hS).homEquiv.symm x = e.homEquiv.symm ⟨x.val, hST B x.property⟩ := by
  rw [Equiv.eq_symm_apply]
  exact Subtype.ext (by rw [← ofEpiOfLE_homEquiv_val e hST q hS, Equiv.apply_symm_apply])

end Epi

end CategoryTheory.Functor.CorepresentableBy
