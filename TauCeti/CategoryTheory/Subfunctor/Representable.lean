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

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Representations of subfunctors

This file records the compatibility of a representing equivalence with the underlying functor
when the represented presheaf is a subfunctor. A subfunctor equal to the range of a monomorphism
is isomorphic to its source (`CategoryTheory.Subfunctor.isoOfRangeEq`); in particular pulling a
subfunctor `U` back to a subfunctor `G` gives `G ⊓ U` (`CategoryTheory.Subfunctor.preimageιIso`),
and the preimage of a subfunctor along an isomorphism is isomorphic to it. For subfunctors of a
representable presheaf `yoneda.obj (op A)` on `Dᵒᵖ`, inclusion and equality are tested on the
points `A ⟶ B`, and membership in the range of `yoneda.map q.op` is factorization through `q`.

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

## References

* `quotientSieveIso` is adapted from `src/Lib/Cohomology/TorsionTheories.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
  generalized to arbitrary `CorepresentableBy` functors.
-/

public section

open CategoryTheory Limits Opposite

universe u v u' v' w

namespace CategoryTheory.Subfunctor

/-- Mapping in a subfunctor sends an element to the image of its underlying value. -/
@[simp]
theorem toFunctor_map_val {C : Type u} [Category.{v} C] {F : C ⥤ Type w}
    (G : Subfunctor F) {X Y : C} (f : X ⟶ Y) (x : G.toFunctor.obj X) :
    (G.toFunctor.map f x).val = F.map f x.val := rfl

section Range

variable {C : Type u} [Category.{v} C] {F F' : C ⥤ Type w}

/-- A subfunctor which is the range of a monomorphism is isomorphic to its source. -/
noncomputable def isoOfRangeEq (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    F' ≅ G.toFunctor :=
  asIso (toRange p) ≪≫
    { hom := homOfLe h.le
      inv := homOfLe h.ge
      hom_inv_id := by rw [← cancel_mono (range p).ι]; simp [homOfLe_ι]
      inv_hom_id := by rw [← cancel_mono G.ι]; simp [homOfLe_ι] }

/-- The isomorphism `isoOfRangeEq` is compatible with the inclusion of the subfunctor. -/
@[reassoc (attr := simp)]
theorem isoOfRangeEq_hom_ι (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    (isoOfRangeEq p h).hom ≫ G.ι = p := by
  simp [isoOfRangeEq, homOfLe_ι, toRange_ι]

/-- The image of the preimage of `G` along `p` is the part of `G` inside the range of `p`. -/
theorem image_preimage_eq_range_inf (G : Subfunctor F) (p : F' ⟶ F) :
    (G.preimage p).image p = range p ⊓ G := by
  ext X x
  simp only [image_obj, preimage_obj, min_obj, range_obj, Set.mem_image, Set.mem_preimage,
    Set.mem_inter_iff, Set.mem_range]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨⟨y, hyx⟩, hyx ▸ hy⟩, fun ⟨⟨y, hyx⟩, hx⟩ ↦ ⟨y, hyx ▸ hx, hyx⟩⟩

/-- Pulling a subfunctor `U` back to a subfunctor `G` gives the subfunctor `G ⊓ U`, up to
isomorphism. -/
noncomputable def preimageιIso {G U V : Subfunctor F} (h : G ⊓ U = V) :
    (U.preimage G.ι).toFunctor ≅ V.toFunctor :=
  isoOfRangeEq ((U.preimage G.ι).ι ≫ G.ι) (by
    rw [range_comp, range_ι, image_preimage_eq_range_inf, range_ι, h])

/-- The isomorphism `preimageιIso` is compatible with the inclusions into `F`. -/
@[reassoc (attr := simp)]
theorem preimageιIso_hom_ι {G U V : Subfunctor F} (h : G ⊓ U = V) :
    (preimageιIso h).hom ≫ V.ι = (U.preimage G.ι).ι ≫ G.ι :=
  isoOfRangeEq_hom_ι _ _

/-- Along an isomorphism `p`, the canonical map from the preimage of `G` to `G` is an
isomorphism. -/
instance isIso_fromPreimage (G : Subfunctor F) (p : F' ⟶ F) [IsIso p] :
    IsIso (G.fromPreimage p) := by
  have (X : C) : IsIso ((G.fromPreimage p).app X) := by
    rw [isIso_iff_bijective]
    exact Set.restrictPreimage_bijective (G.obj X) (asIso (p.app X)).toEquiv.bijective
  exact NatIso.isIso_of_isIso_app _

end Range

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

/-- On `yoneda.obj (op A)` over `Dᵒᵖ`, restricting the point `φ.op` along `ψ.op.op` gives
`(φ ≫ ψ).op`. -/
theorem yoneda_obj_op_map_op_op {B C : D} (φ : A ⟶ B) (ψ : B ⟶ C) :
    (yoneda.obj (Opposite.op A)).map ψ.op.op φ.op = (φ ≫ ψ).op := by
  simp [yoneda_obj_map]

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
  refine ⟨op B, φ.op, Subfunctor.lift _ hrange,
    IsPullback.of_forall_isPullback_app fun D ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩⟩
  · exact congrArg (fun f ↦ f.app D) (Subfunctor.lift_ι _ hrange)
  · rintro ⟨k₁⟩ ⟨k₂⟩ ⟨-, hk⟩
    exact ULift.ext ((cancel_epi φ).1 (congrArg ULift.down hk))
  · rintro ⟨x, hx⟩ ⟨k⟩ hxk
    have hxk : Y.map k y = x := by simpa using hxk.symm
    obtain ⟨k', rfl⟩ := (hU k).1 (hxk ▸ hx)
    exact ⟨⟨k'⟩, Subtype.ext (by simpa using hxk), rfl⟩

end CategoryTheory.Subfunctor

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
