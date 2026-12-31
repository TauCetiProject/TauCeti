/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.CosetPresheaf
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Sites.LocallyBijective
import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# The quotient sheaf of a group presheaf by a subgroup presheaf

Let `J` be a Grothendieck topology on `C` and let `i : N ⟶ G` be a morphism of presheaves of
groups on `C`. The *coset sheaf* `G/N` is the `J`-sheafification of the presheaf of left cosets
`X ↦ G(X)/i(N(X))`, with its projection `π : G ⟶ G/N`. Neither normality of the image nor
injectivity of `i` is needed. Maps from `G/N` to a sheaf are the natural maps from `G` that are
invariant under right multiplication by `N`, and every section of `G/N` lifts to `G` locally.

Two sections of `G` have the same image in `G/N` exactly when they differ, locally, by a section
of `N`. If membership in the image of `N` is a local property, then the coset presheaf is
separated and the word "locally" can be dropped. An invariant map from `G` to a sheaf `F` that is
locally surjective, and whose fibres are the left cosets, identifies `G/N` with `F`.

The construction applies to the homogeneous quotient of an affine group by a closed subgroup for
the fppf topology (`CommHopfAlgCat.fppfHomogeneousQuotient`). It differs from
`TauCeti.CategoryTheory.quotientSheaf` in that `G` and `N` need not be representable.

## Main declarations

* `TauCeti.CategoryTheory.cosetSheaf J i`: the sheaf `G/N`, with the projection `cosetSheaf.π`.
* `TauCeti.CategoryTheory.cosetSheaf.homEquiv`: the universal property.
* `TauCeti.CategoryTheory.cosetSheaf.map`: the map induced by a morphism `G ⟶ G'` that carries
  the image of `N` into the image of `N'`, an isomorphism when `G ⟶ G'` is one that identifies
  the two images (`cosetSheaf.mapIso`).

## Main results

* `TauCeti.CategoryTheory.cosetSheaf.isLocallySurjective_π`: `π` is locally surjective.
* `TauCeti.CategoryTheory.cosetSheaf.eq_of_forall_map_eq_π`: identities between sections of a
  sheaf can be checked where a given section of `G/N` is a coset.
* `TauCeti.CategoryTheory.cosetSheaf.π_app_eq_iff_equalizerSieve_mem` and
  `TauCeti.CategoryTheory.cosetSheaf.π_app_eq_iff`: the fibres of `π`.
* `TauCeti.CategoryTheory.cosetPresheaf.isSeparated_iff`: the coset presheaf is separated exactly
  when membership in the image of `N` is local.
* `TauCeti.CategoryTheory.cosetSheaf.mono_map` and `TauCeti.CategoryTheory.cosetSheaf.mono_map_iff`:
  when the map induced by a morphism `G ⟶ G'` is a monomorphism.
* `TauCeti.CategoryTheory.cosetSheaf.isIso_homEquiv_symm`: recognition of the quotient.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c, homogeneous spaces and quotient sheaves.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.CategoryTheory

universe w' w v u

noncomputable section

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {N G : Cᵒᵖ ⥤ GrpCat.{w}} (i : N ⟶ G)

/-- **Separatedness of the coset presheaf.** The presheaf of left cosets is separated exactly when
membership in the image of `N` is a local property. -/
theorem cosetPresheaf.isSeparated_iff :
    Presieve.IsSeparated J (cosetPresheaf.{w'} i) ↔
      ∀ ⦃X : C⦄ (S : Sieve X), S ∈ J X → ∀ g : G.obj (op X),
        (∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → G.map f.op g ∈ (i.app (op Y)).hom.range) →
          g ∈ (i.app (op X)).hom.range := by
  constructor
  · intro h X S hS g hg
    -- Compare the coset of `g` with the coset of `1`.
    have heq : cosetPresheaf.mk.{w'} i (op X) 1 = cosetPresheaf.mk i (op X) g := by
      refine (h S hS).ext fun Y f hf ↦ ?_
      rw [cosetPresheaf.map_mk, cosetPresheaf.map_mk, cosetPresheaf.mk_eq_mk_iff]
      simpa using hg f hf
    simpa using (cosetPresheaf.mk_eq_mk_iff i _ _ _).mp heq
  · intro h X S hS x q q' hq hq'
    induction q using cosetPresheaf.induction_on i with | h g =>
    induction q' using cosetPresheaf.induction_on i with | h g' =>
    refine (cosetPresheaf.mk_eq_mk_iff i _ _ _).mpr (h S hS _ fun Y f hf ↦ ?_)
    have hfg := (hq f hf).trans (hq' f hf).symm
    rw [cosetPresheaf.map_mk, cosetPresheaf.map_mk, cosetPresheaf.mk_eq_mk_iff] at hfg
    simpa using hfg

variable [HasWeakSheafify J (Type (max w w'))]

/-- The coset sheaf `G/N`: the `J`-sheafification of the presheaf of left cosets of the image of
`i : N ⟶ G`. -/
abbrev cosetSheaf : Sheaf J (Type (max w w')) :=
  (presheafToSheaf J (Type (max w w'))).obj (cosetPresheaf.{w'} i)

namespace cosetSheaf

/-- The projection `G ⟶ G/N`, sending a section to its class. -/
def π : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ (cosetSheaf.{w'} J i).obj :=
  cosetPresheaf.π i ≫ toSheafify J (cosetPresheaf i)

/-- The projection is the projection to cosets followed by the unit of sheafification. -/
theorem π_def : π.{w'} J i = cosetPresheaf.π i ≫ toSheafify J (cosetPresheaf i) :=
  (rfl)

/-- The projection sends a section to the image of its coset in the sheafification. -/
theorem π_app_up (X : Cᵒᵖ) (g : G.obj X) :
    (π.{w'} J i).app X (ULift.up g) =
      (toSheafify J (cosetPresheaf i)).app X (cosetPresheaf.mk i X g) :=
  congrArg ((toSheafify J (cosetPresheaf i)).app X) (cosetPresheaf.π_app_up i X g)

/-- Restricting the class of a section restricts the section. -/
@[simp]
theorem map_π_app {X Y : Cᵒᵖ} (f : X ⟶ Y) (g : G.obj X) :
    dsimp% (cosetSheaf.{w'} J i).obj.map f ((π J i).app X (ULift.up g)) =
      (π J i).app Y (ULift.up (G.map f g)) :=
  (congrArg (fun t ↦ t (ULift.up g)) ((π J i).naturality f)).symm

/-- Multiplying a section on the right by the image of `N` does not change its class. -/
theorem π_app_mul_of_mem {X : Cᵒᵖ} (g : G.obj X) {n : G.obj X} (hn : n ∈ (i.app X).hom.range) :
    (π.{w'} J i).app X (ULift.up (g * n)) = (π J i).app X (ULift.up g) := by
  rw [π_app_up, π_app_up, cosetPresheaf.mk_mul_of_mem i g hn]

/-- **The universal property of the coset sheaf.** Maps from `G/N` to a sheaf are the natural maps
from `G` that are invariant under right multiplication by the image of `N`. -/
def homEquiv (F : Sheaf J (Type (max w w'))) :
    (cosetSheaf.{w'} J i ⟶ F) ≃
      {f : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ F.obj //
        ∀ (X : Cᵒᵖ) (g : G.obj X) (n : (i.app X).hom.range),
          f.app X (ULift.up (g * n.val)) = f.app X (ULift.up g)} :=
  ((sheafificationAdjunction J (Type (max w w'))).homEquiv _ F).trans
    (cosetPresheaf.homEquiv i F.obj)

/-- The universal property restricts a map along the projection. -/
@[simp]
theorem homEquiv_apply (F : Sheaf J (Type (max w w'))) (f : cosetSheaf.{w'} J i ⟶ F) :
    (homEquiv J i F f).val = π J i ≫ f.hom := by
  rw [homEquiv, Equiv.trans_apply, cosetPresheaf.homEquiv_apply, Adjunction.homEquiv_unit,
    sheafificationAdjunction_unit_app, π_def, Category.assoc, ObjectProperty.ι_map]

/-- A map out of the coset sheaf is determined by its restriction to `G`. -/
theorem hom_ext {F : Sheaf J (Type (max w w'))} {f f' : cosetSheaf.{w'} J i ⟶ F}
    (h : π J i ≫ f.hom = π J i ≫ f'.hom) : f = f' :=
  (homEquiv J i F).injective (Subtype.ext (by simpa only [homEquiv_apply] using h))

/-- Descending an invariant map to the coset sheaf and restricting it along the projection
recovers the map. -/
@[reassoc (attr := simp)]
theorem π_homEquiv_symm (F : Sheaf J (Type (max w w')))
    (f : {f : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ F.obj //
      ∀ (X : Cᵒᵖ) (g : G.obj X) (n : (i.app X).hom.range),
        f.app X (ULift.up (g * n.val)) = f.app X (ULift.up g)}) :
    π J i ≫ ((homEquiv J i F).symm f).hom = f.val := by
  rw [← homEquiv_apply, Equiv.apply_symm_apply]

/-- Restricted to the coset presheaf, the descended map is the descended map of presheaves. -/
@[reassoc]
theorem toSheafify_homEquiv_symm (F : Sheaf J (Type (max w w')))
    (f : {f : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ F.obj //
      ∀ (X : Cᵒᵖ) (g : G.obj X) (n : (i.app X).hom.range),
        f.app X (ULift.up (g * n.val)) = f.app X (ULift.up g)}) :
    toSheafify J (cosetPresheaf i) ≫ ((homEquiv J i F).symm f).hom =
      cosetPresheaf.desc i f.val f.property := by
  apply cosetPresheaf.hom_ext
  rw [← Category.assoc, ← π_def, π_homEquiv_symm, cosetPresheaf.π_desc]

section map

variable {N' G' N'' G'' : Cᵒᵖ ⥤ GrpCat.{w}} {i} {i' : N' ⟶ G'} {i'' : N'' ⟶ G''}

/-- The map of coset sheaves induced by a morphism `β : G ⟶ G'` that carries the image of `N`
into the image of `N'`. -/
def map (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range) :
    cosetSheaf.{w'} J i ⟶ cosetSheaf.{w'} J i' :=
  (presheafToSheaf J (Type (max w w'))).map (cosetPresheaf.map β h)

/-- The induced map of coset sheaves is the sheafification of the induced map of coset
presheaves. -/
theorem map_def (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range) :
    map.{w'} J β h = (presheafToSheaf J (Type (max w w'))).map (cosetPresheaf.map β h) :=
  (rfl)

/-- The unit of sheafification intertwines the induced maps of coset presheaves and sheaves. -/
@[reassoc]
theorem toSheafify_map (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range) :
    toSheafify J (cosetPresheaf.{w'} i) ≫ (map J β h).hom =
      cosetPresheaf.map β h ≫ toSheafify J (cosetPresheaf i') :=
  (toSheafify_naturality J (cosetPresheaf.map β h)).symm

/-- The induced map of coset sheaves commutes with the projections. -/
@[reassoc (attr := simp)]
theorem π_map (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range) :
    π.{w'} J i ≫ (map J β h).hom =
      Functor.whiskerRight (Functor.whiskerRight β (forget GrpCat)) uliftFunctor ≫ π J i' := by
  rw [π_def, Category.assoc, toSheafify_map, cosetPresheaf.π_map_assoc, π_def]

/-- The induced map of coset sheaves applies `β` to a section representing a class. -/
@[simp]
theorem map_app_π_app (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range)
    (X : Cᵒᵖ) (g : G.obj X) :
    dsimp% (map.{w'} J β h).hom.app X ((π J i).app X (ULift.up g)) =
      (π J i').app X (ULift.up (β.app X g)) :=
  congrArg (fun t ↦ t.app X (ULift.up g)) (π_map J β h)

/-- The identity of `G` induces the identity of the coset sheaf. -/
@[simp]
theorem map_id
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, NatTrans.app (𝟙 G) X n ∈ (i.app X).hom.range) :
    map.{w'} J (𝟙 G) h = 𝟙 (cosetSheaf J i) := by
  rw [map, cosetPresheaf.map_id, CategoryTheory.Functor.map_id]

/-- Induced maps of coset sheaves compose. -/
@[reassoc (attr := simp)]
theorem map_comp_map (β : G ⟶ G') (β' : G' ⟶ G'')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range)
    (h' : ∀ X, ∀ n ∈ (i'.app X).hom.range, β'.app X n ∈ (i''.app X).hom.range) :
    map.{w'} J β h ≫ map J β' h' =
      map J (β ≫ β') fun X n hn ↦ by simpa using h' X _ (h X n hn) := by
  rw [map, map, map, ← Functor.map_comp, cosetPresheaf.map_comp_map]

/-- An isomorphism `e : G ≅ G'` under which the image of `N` corresponds to the image of `N'`
induces an isomorphism of coset sheaves `G/N ≅ G'/N'`. -/
def mapIso (e : G ≅ G')
    (h : ∀ X, ∀ g, e.hom.app X g ∈ (i'.app X).hom.range ↔ g ∈ (i.app X).hom.range) :
    cosetSheaf.{w'} J i ≅ cosetSheaf.{w'} J i' where
  hom := map J e.hom fun X n hn ↦ (h X n).mpr hn
  inv := map J e.inv fun X n hn ↦ (h X _).mp (by simpa using hn)
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The isomorphism of coset sheaves induced by `e` is the map induced by `e.hom`. -/
@[simp]
theorem mapIso_hom (e : G ≅ G')
    (h : ∀ X, ∀ g, e.hom.app X g ∈ (i'.app X).hom.range ↔ g ∈ (i.app X).hom.range) :
    (mapIso.{w'} J e h).hom = map J e.hom fun X n hn ↦ (h X n).mpr hn :=
  (rfl)

/-- The inverse of the isomorphism of coset sheaves induced by `e` is the map induced by
`e.inv`. -/
@[simp]
theorem mapIso_inv (e : G ≅ G')
    (h : ∀ X, ∀ g, e.hom.app X g ∈ (i'.app X).hom.range ↔ g ∈ (i.app X).hom.range) :
    (mapIso.{w'} J e h).inv = map J e.inv fun X n hn ↦ (h X _).mp (by simpa using hn) :=
  (rfl)

end map

variable [J.WEqualsLocallyBijective (Type (max w w'))]

/-- Every section of the coset sheaf lifts to `G` locally. -/
instance isLocallySurjective_π : Presheaf.IsLocallySurjective J (π.{w'} J i) := by
  have := Presheaf.isLocallySurjective_of_surjective J _ (cosetPresheaf.π_app_surjective.{w'} i)
  rw [π_def]
  infer_instance

/-- **Sections are determined on cosets.** Let `z` be a section of `G/N` over `X`. Two sections
over `X` of a sheaf `F` are equal as soon as they agree after every restriction along which `z`
becomes the class of a section of `G`. -/
theorem eq_of_forall_map_eq_π (F : Sheaf J (Type (max w w'))) {X : Cᵒᵖ}
    (z : (cosetSheaf.{w'} J i).obj.obj X) {t t' : F.obj.obj X}
    (h : ∀ (Y : Cᵒᵖ) (f : X ⟶ Y) (g : G.obj Y),
      (cosetSheaf J i).obj.map f z = (π J i).app Y (ULift.up g) →
        F.obj.map f t = F.obj.map f t') :
    t = t' := by
  refine (((isSheaf_iff_isSheaf_of_type _ _).mp F.property).isSeparated _
    (Presheaf.imageSieve_mem J (π J i) z)).ext ?_
  rintro Y f ⟨⟨g⟩, hg⟩
  exact h _ f.op g hg.symm

/-- **Fibres of the projection.** Two sections of `G` have the same class in `G/N` exactly when
they have the same coset locally; by `cosetPresheaf.map_mk` and `cosetPresheaf.mk_eq_mk_iff` this
means that they differ on the right by local sections of the image of `N`. -/
theorem π_app_eq_iff_equalizerSieve_mem (X : Cᵒᵖ) (g g' : G.obj X) :
    (π.{w'} J i).app X (ULift.up g) = (π J i).app X (ULift.up g') ↔
      Presheaf.equalizerSieve (F := cosetPresheaf.{w'} i)
        (cosetPresheaf.mk i X g) (cosetPresheaf.mk i X g') ∈ J X.unop := by
  rw [π_app_up, π_app_up]
  exact Presheaf.app_eq_iff_equalizerSieve_mem J (toSheafify J (cosetPresheaf i))
    ((cosetSheaf.{w'} J i).isSheaf_obj_comp (forget (Type (max w w')))).isSeparated _ _

private lemma exists_ulift_map_eq_iff {A B : GrpCat.{w}} (φ : A ⟶ B) (b : B) :
    (∃ a : ULift.{w'} A, GrpCat.uliftFunctor.map φ a = ULift.up.{w'} b) ↔
      b ∈ φ.hom.range :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨a.down, congrArg ULift.down ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨⟨a⟩, congrArg ULift.up ha⟩⟩

/-- Two classes coincide exactly when their difference locally lifts along the
universe-lifted group morphism. -/
theorem π_app_eq_iff_imageSieve_mem (X : Cᵒᵖ) (g g' : G.obj X) :
    (π.{w'} J i).app X (ULift.up g) = (π J i).app X (ULift.up g') ↔
      Presheaf.imageSieve (Functor.whiskerRight i GrpCat.uliftFunctor.{w'})
        (U := X.unop) (ULift.up (g⁻¹ * g')) ∈ J X.unop := by
  rw [π_app_eq_iff_equalizerSieve_mem]
  apply iff_of_eq
  congr 1
  ext Y f
  rw [Presheaf.equalizerSieve_apply, cosetPresheaf.map_mk, cosetPresheaf.map_mk,
    cosetPresheaf.mk_eq_mk_iff]
  -- Rewriting must see through the underlying type of the lifted group to ULift.
  erw [Presheaf.imageSieve_apply, Functor.whiskerRight_app, Functor.comp_map]
  -- The lifted restriction map sends an up to the up of the restricted section.
  refine Iff.trans ?_ (exists_ulift_map_eq_iff.{w', w} (i.app (op Y)) (G.map f.op (g⁻¹ * g'))).symm
  rw [map_mul, map_inv]

/-- **Fibres of the projection, when the cosets are separated.** If the coset presheaf is
separated, which by `cosetPresheaf.isSeparated_iff` means that membership in the image of `N` is
local, then two sections of `G` have the same class in `G/N` exactly when they differ on the right
by a section of the image of `N`. -/
theorem π_app_eq_iff (hi : Presieve.IsSeparated J (cosetPresheaf.{w'} i)) (X : Cᵒᵖ)
    (g g' : G.obj X) :
    (π.{w'} J i).app X (ULift.up g) = (π J i).app X (ULift.up g') ↔
      g⁻¹ * g' ∈ (i.app X).hom.range := by
  rw [π_app_eq_iff_equalizerSieve_mem, ← cosetPresheaf.mk_eq_mk_iff.{w'}]
  refine ⟨fun hS ↦ (hi _ hS).ext fun Y f hf ↦ hf, fun h ↦ ?_⟩
  rw [h, Presheaf.equalizerSieve_self_eq_top]
  exact J.top_mem _

section map

variable {N' G' : Cᵒᵖ ⥤ GrpCat.{w}} {i} {i' : N' ⟶ G'}

/-- **Injectivity of induced maps.** If `β : G ⟶ G'` pulls the image of `N'` back into the image of
`N`, then the induced map of coset sheaves is a monomorphism. -/
theorem mono_map (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range)
    (h' : ∀ X, ∀ g : G.obj X, β.app X g ∈ (i'.app X).hom.range → g ∈ (i.app X).hom.range) :
    Mono (map.{w'} J β h) := by
  have := Presheaf.isLocallyInjective_of_injective J (cosetPresheaf.map.{w'} β h) fun X ↦
    (cosetPresheaf.map_app_injective_iff β h X).2 (h' X)
  have : Sheaf.IsLocallyInjective (map.{w'} J β h) :=
    (Presheaf.isLocallyInjective_presheafToSheaf_map_iff J _).2 this
  exact Sheaf.mono_of_isLocallyInjective _

/-- If the presheaf of cosets of `N` is separated, then the induced map of coset sheaves is a
monomorphism exactly when `β` pulls the image of `N'` back into the image of `N`. -/
theorem mono_map_iff (hi : Presieve.IsSeparated J (cosetPresheaf.{w'} i)) (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range) :
    Mono (map.{w'} J β h) ↔
      ∀ X, ∀ g : G.obj X, β.app X g ∈ (i'.app X).hom.range → g ∈ (i.app X).hom.range := by
  refine ⟨fun _ X g hg ↦ ?_, mono_map J β h⟩
  -- The class of `g` and the class of `1` have the same image.
  have key : (π.{w'} J i).app X (ULift.up 1) = (π J i).app X (ULift.up g) := by
    apply Sheaf.injective_app_of_mono (map.{w'} J β h) X
    rw [map_app_π_app, map_app_π_app, map_one, ← one_mul (β.app X g), π_app_mul_of_mem J i' 1 hg]
  simpa using (π_app_eq_iff J i hi X 1 g).1 key

end map

/-- **Recognising the coset sheaf.** A natural map from `G` to a sheaf `F` which is invariant
under right multiplication by the image of `N`, locally surjective, and whose fibres are the left
cosets, descends to an isomorphism `G/N ≅ F`. -/
theorem isIso_homEquiv_symm (F : Sheaf J (Type (max w w')))
    (f : {f : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ F.obj //
      ∀ (X : Cᵒᵖ) (g : G.obj X) (n : (i.app X).hom.range),
        f.app X (ULift.up (g * n.val)) = f.app X (ULift.up g)})
    [Presheaf.IsLocallySurjective J f.val]
    (hcoset : ∀ (X : Cᵒᵖ) (g g' : G.obj X),
      f.val.app X (ULift.up g) = f.val.app X (ULift.up g') → g⁻¹ * g' ∈ (i.app X).hom.range) :
    IsIso ((homEquiv J i F).symm f) := by
  -- On the coset presheaf the descended map is injective: its fibres are exactly the cosets.
  have : Presheaf.IsLocallyInjective J (cosetPresheaf.desc i f.val f.property) := by
    refine Presheaf.isLocallyInjective_of_injective J _ fun X q q' hq ↦ ?_
    induction q using cosetPresheaf.induction_on i with | h g =>
    induction q' using cosetPresheaf.induction_on i with | h g' =>
    rw [cosetPresheaf.desc_app_mk, cosetPresheaf.desc_app_mk] at hq
    exact (cosetPresheaf.mk_eq_mk_iff i X g g').mpr (hcoset X g g' hq)
  exact Sheaf.isLocallyBijective_iff_isIso _ |>.mp
    ⟨Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac J _
      (toSheafify_homEquiv_symm J i F f),
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J (π_homEquiv_symm J i F f)⟩

end cosetSheaf

end

end TauCeti.CategoryTheory
