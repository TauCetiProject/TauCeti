/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Comod.FilteredColimit
public import TauCeti.CategoryTheory.Monoidal.Comod.Map

/-!
# Gluing comodule structures along an exhaustion

Let a monoidal category `C` act on `D`, let `K` be a diagram of comonoid objects of `C` indexed by a
preorder `J`, and let `G : M ⥤ D` be a functor. Suppose that `M` is the union of an increasing
family of full subcategories `P j`, and that the objects `G.obj X`, for `X` in `P j`, are comodules
over `K j`, functorially in `X` and compatibly with the transition morphisms. These data form a
`TauCeti.Comod.Exhaustion G K`. From now on, let `J` be directed. Then, for every cocone on `K` with
point `H`, the functor `G` factors through a functor from `M` to comodules over `H`, the glued
functor. It is faithful if the functors on the pieces are.

Suppose now that `H` is the colimit of `K`, that the functors on the pieces are full, that the
objects `G.obj X` are finitely presentable, and that `- ⊙ₗ G.obj X` preserves colimits of shape `J`.
Then the glued functor is full: a morphism of comodules over `H` is already a morphism over some
`K j`. Suppose moreover that `J` is nonempty and that the action preserves colimits of shape `J` in
each variable. Let `Q` be a property of objects of `D`, closed under isomorphisms, which holds for
the objects `G.obj X` and implies finite presentability, and suppose that every comodule over `K j`
whose underlying object satisfies `Q` comes from the `j`-th piece. If the functors on the pieces are
also faithful, then `M` is equivalent to the category of comodules over `H` whose underlying object
satisfies `Q`. This is the way in which a category with a fibre functor is reconstructed from its
finite pieces in the relative reconstruction theorem of Fargues and Scholze.

## Main definitions and results

* `TauCeti.Comod.Exhaustion`: compatible comodule structures on the pieces of an exhaustion.
* `TauCeti.Comod.Exhaustion.glue`: the functor to comodules over the point of a cocone, with
  `TauCeti.Comod.Exhaustion.glue_comp_forget` for its underlying functor and
  `TauCeti.Comod.Exhaustion.ιGlueIso` for its restrictions to the pieces.
* `TauCeti.Comod.Exhaustion.faithful_glue`, `TauCeti.Comod.Exhaustion.full_glue`,
  `TauCeti.Comod.Exhaustion.essImage_glue_iff`: when it is fully faithful, and its essential image.
* `TauCeti.Comod.Exhaustion.isEquivalence_lift_glue`: the resulting equivalence.
* `TauCeti.Comod.Exhaustion.map`: the image of an exhaustion under an oplax monoidal functor.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VI.10.2 and its proof.
-/

public section

universe w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits MonoidalCategory ComonObj
open scoped MonoidalLeftAction

namespace TauCeti.Comod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
  {M : Type u₃} [Category.{v₃} M] {J : Type w} [Preorder J]

/-- Let `G : M ⥤ D` be a functor and `K` a diagram of comonoid objects indexed by a preorder. An
exhaustion of `M` by `K`-comodules consists of an increasing family of full subcategories `P j` with
union `M` and functors from `P j` to comodules over `K j`, which have underlying functor `G` and are
compatible with corestriction along the transition morphisms of `K`. -/
structure Exhaustion (G : M ⥤ D) (K : J ⥤ Comon C) where
  /-- The full subcategories exhausting `M`. -/
  P : J → ObjectProperty M
  /-- The subcategories increase with `j`. -/
  monotone : Monotone P
  /-- Every object of `M` lies in one of the subcategories. -/
  exists_mem (X : M) : ∃ j, P j X
  /-- The functor from the `j`-th subcategory to comodules over `K j`. -/
  piece (j : J) : (P j).FullSubcategory ⥤ Comod D (K.obj j).X
  /-- The underlying functor of `piece j` is `G`. -/
  pieceForgetIso (j : J) : piece j ⋙ forget D (K.obj j).X ≅ (P j).ι ⋙ G
  /-- The coactions of `K i` and `K j` on `G.obj X` are compatible. -/
  coact_comp {i j : J} (h : i ≤ j) {X : M} (hX : P i X) :
    (pieceForgetIso i).inv.app ⟨X, hX⟩ ≫
        (((piece i).obj ⟨X, hX⟩).coact ≫ (K.map (homOfLE h)).hom ⊵ₗ _) ≫
          (K.obj j).X ⊴ₗ (pieceForgetIso i).hom.app ⟨X, hX⟩ =
      (pieceForgetIso j).inv.app ⟨X, monotone h X hX⟩ ≫
        ((piece j).obj ⟨X, monotone h X hX⟩).coact ≫
          (K.obj j).X ⊴ₗ (pieceForgetIso j).hom.app ⟨X, monotone h X hX⟩

namespace Exhaustion

variable {G : M ⥤ D} {K : J ⥤ Comon C} (E : Exhaustion G K)

/-- The coaction of `K j` on `G.obj X`, for `X` in the `j`-th subcategory. -/
def coact {j : J} {X : M} (hX : E.P j X) : G.obj X ⟶ (K.obj j).X ⊙ₗ G.obj X :=
  (E.pieceForgetIso j).inv.app ⟨X, hX⟩ ≫ ((E.piece j).obj ⟨X, hX⟩).coact ≫
    (K.obj j).X ⊴ₗ (E.pieceForgetIso j).hom.app ⟨X, hX⟩

/-- The coaction of `K j` on `G.obj X` is that of the value of the `j`-th functor at `X`, conjugated
by the identification of underlying objects. -/
theorem coact_def {j : J} {X : M} (hX : E.P j X) :
    E.coact hX = (E.pieceForgetIso j).inv.app ⟨X, hX⟩ ≫ ((E.piece j).obj ⟨X, hX⟩).coact ≫
      (K.obj j).X ⊴ₗ (E.pieceForgetIso j).hom.app ⟨X, hX⟩ :=
  (rfl)

/-- The comodule structure over `K j` on `G.obj X`, for `X` in the `j`-th subcategory. -/
@[expose, simps! X]
def comod {j : J} {X : M} (hX : E.P j X) : Comod D (K.obj j).X :=
  ((E.piece j).obj ⟨X, hX⟩).transport ((E.pieceForgetIso j).app ⟨X, hX⟩).symm

/-- The coaction on `E.comod hX` is `E.coact hX`. -/
@[simp]
theorem comod_coact {j : J} {X : M} (hX : E.P j X) : (E.comod hX).coact = E.coact hX :=
  (rfl)

/-- The comodule `E.comod hX` is isomorphic to the value of the `j`-th functor at `X`. -/
def comodIso {j : J} {X : M} (hX : E.P j X) : E.comod hX ≅ (E.piece j).obj ⟨X, hX⟩ :=
  transportIso _ _

/-- The comparison with the `j`-th functor is the identification of underlying objects. -/
@[simp]
theorem comodIso_hom_hom {j : J} {X : M} (hX : E.P j X) :
    (E.comodIso hX).hom.hom = (E.pieceForgetIso j).inv.app ⟨X, hX⟩ :=
  transportIso_hom_hom _ _

/-- The inverse of the comparison with the `j`-th functor is the identification of underlying
objects. -/
@[simp]
theorem comodIso_inv_hom {j : J} {X : M} (hX : E.P j X) :
    (E.comodIso hX).inv.hom = (E.pieceForgetIso j).hom.app ⟨X, hX⟩ :=
  transportIso_inv_hom _ _

/-- The coactions of `K i` and `K j` on `G.obj X` are compatible. -/
theorem coact_comp_map {i j : J} (h : i ≤ j) {X : M} (hX : E.P i X) :
    E.coact hX ≫ (K.map (homOfLE h)).hom ⊵ₗ G.obj X = E.coact (E.monotone h X hX) := by
  have key {A B : C} {Y Z : D} (a : Z ⟶ Y) (b : Y ⟶ A ⊙ₗ Y) (e : Y ⟶ Z) (f : A ⟶ B) :
      (a ≫ b ≫ A ⊴ₗ e) ≫ f ⊵ₗ Z = a ≫ (b ≫ f ⊵ₗ Y) ≫ B ⊴ₗ e := by
    simp only [Category.assoc, MonoidalLeftAction.action_exchange]
  rw [coact_def, coact_def]
  -- The sources and targets of the components of `pieceForgetIso` are values of composite functors.
  -- They are `G.obj X` and underlying objects by definition, so `key` is stated for all objects.
  exact (key _ _ _ _).trans (E.coact_comp h hX)

/-- Conjugating the image of `f` under the `j`-th functor by the identifications gives `G.map f`. -/
private theorem comodIso_conj_hom {j : J} {X Y : M} (hX : E.P j X) (hY : E.P j Y)
    (f : (⟨X, hX⟩ : (E.P j).FullSubcategory) ⟶ ⟨Y, hY⟩) :
    ((E.comodIso hX).hom ≫ (E.piece j).map f ≫ (E.comodIso hY).inv).hom = G.map f.hom := by
  rw [comp_hom, comp_hom, comodIso_hom_hom, comodIso_inv_hom]
  -- The underlying object of `E.comod hX` is `G.obj X`, by `comod_X`.
  exact NatIso.naturality_1 (E.pieceForgetIso j) f

/-- For `f : X ⟶ Y` in the `j`-th subcategory, `G.map f` is a morphism of comodules over `K j`. -/
@[reassoc]
theorem map_comp_coact {j : J} {X Y : M} (hX : E.P j X) (hY : E.P j Y) (f : X ⟶ Y) :
    G.map f ≫ E.coact hY = E.coact hX ≫ (K.obj j).X ⊴ₗ G.map f := by
  have h := ((E.comodIso hX).hom ≫ (E.piece j).map (ObjectProperty.homMk f) ≫
    (E.comodIso hY).inv).hom_coact
  rw [comodIso_conj_hom, comod_coact, comod_coact] at h
  -- The underlying object of `E.comod hX` is `G.obj X`, by `comod_X`.
  exact h

variable [IsDirectedOrder J] (c : Cocone K)

/-- The coaction on `G.obj X` of the point of a cocone `c` on `K`, for instance of the colimit: an
object `X` lies in some `E.P j`, so that `K j` coacts on `G.obj X`. -/
noncomputable def glueCoact (X : M) : G.obj X ⟶ c.pt.X ⊙ₗ G.obj X :=
  E.coact (E.exists_mem X).choose_spec ≫ (c.ι.app (E.exists_mem X).choose).hom ⊵ₗ G.obj X

/-- The coaction of the point of a cocone can be computed at any stage. -/
theorem glueCoact_eq {j : J} {X : M} (hX : E.P j X) :
    E.glueCoact c X = E.coact hX ≫ (c.ι.app j).hom ⊵ₗ G.obj X := by
  have key {i k : J} (h : i ≤ k) (hi : E.P i X) :
      E.coact hi ≫ (c.ι.app i).hom ⊵ₗ G.obj X =
        E.coact (E.monotone h X hi) ≫ (c.ι.app k).hom ⊵ₗ G.obj X := by
    have hc : (K.map (homOfLE h)).hom ≫ (c.ι.app k).hom = (c.ι.app i).hom :=
      -- Composition in `Comon C` is that of the underlying morphisms.
      congrArg Comon.Hom.hom (c.w (homOfLE h))
    rw [← E.coact_comp_map h hi, Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft, hc]
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge (E.exists_mem X).choose j
  exact (key hik _).trans (key hjk hX).symm

/-- The functor `G` is compatible with the coactions of the point of a cocone. -/
theorem map_comp_glueCoact {X Y : M} (f : X ⟶ Y) :
    G.map f ≫ E.glueCoact c Y = E.glueCoact c X ≫ c.pt.X ⊴ₗ G.map f := by
  obtain ⟨i, hX⟩ := E.exists_mem X
  obtain ⟨j, hY⟩ := E.exists_mem Y
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  rw [E.glueCoact_eq c (E.monotone hik X hX), E.glueCoact_eq c (E.monotone hjk Y hY),
    E.map_comp_coact_assoc (E.monotone hik X hX), Category.assoc,
    MonoidalLeftAction.action_exchange]
  -- The two sides now differ by the constant functor in the target of `c.ι`.
  rfl

-- The body is exposed because `glue_map_hom`, `glue_obj_coact` and `glueObjIso_hom_hom` can only be
-- stated when the underlying object of `(E.glue c).obj X` unfolds to `G.obj X`.
/-- The functor from `M` to comodules over the point of a cocone `c` on `K`, for instance over the
colimit, with underlying functor `G`: an object `X` lies in some `E.P j`, hence `G.obj X` is a
comodule over `K j`, and by corestriction over `c.pt`. -/
@[expose, simps! obj_X map_hom]
noncomputable def glue : M ⥤ Comod D c.pt.X where
  obj X :=
    { X := G.obj X
      coact := E.glueCoact c X
      -- By definition, `glueCoact` is the coaction of a corestriction of a comodule `E.comod _`.
      coact_counit := by exact ((corestrict (c.ι.app _).hom).obj
        (E.comod (E.exists_mem X).choose_spec)).coact_counit
      coact_comul := by exact ((corestrict (c.ι.app _).hom).obj
        (E.comod (E.exists_mem X).choose_spec)).coact_comul }
  map f := { hom := G.map f, hom_coact := by exact E.map_comp_glueCoact c f }
  map_id X := hom_ext (G.map_id X)
  map_comp f g := hom_ext (G.map_comp f g)

/-- The coaction on the glued comodule can be computed at any stage. -/
theorem glue_obj_coact {j : J} {X : M} (hX : E.P j X) :
    ((E.glue c).obj X).coact = E.coact hX ≫ (c.ι.app j).hom ⊵ₗ G.obj X :=
  E.glueCoact_eq c hX

/-- The underlying functor of `E.glue c` is `G`. -/
theorem glue_comp_forget : E.glue c ⋙ forget D c.pt.X = G :=
  (rfl)

/-- For `X` in the `j`-th subcategory, the glued comodule is the corestriction of the value of the
`j`-th functor at `X`. -/
noncomputable def glueObjIso {j : J} {X : M} (hX : E.P j X) :
    (E.glue c).obj X ≅ (corestrict (c.ι.app j).hom).obj ((E.piece j).obj ⟨X, hX⟩) :=
  isoMk (M := (E.glue c).obj X) (N := (corestrict (c.ι.app j).hom).obj (E.comod hX))
      (Iso.refl (G.obj X)) (by
        have h : 𝟙 (G.obj X) ≫ E.coact hX ≫ (c.ι.app j).hom ⊵ₗ G.obj X =
            (E.coact hX ≫ (c.ι.app j).hom ⊵ₗ G.obj X) ≫ c.pt.X ⊴ₗ 𝟙 (G.obj X) := by simp
        rw [corestrict_obj_coact, comod_coact, E.glue_obj_coact c hX, Iso.refl_hom]
        -- The underlying object of `E.comod hX` is `G.obj X`, by `comod_X`.
        exact h) ≪≫
    (corestrict (c.ι.app j).hom).mapIso (E.comodIso hX)

/-- The comparison with the `j`-th functor has the identification of underlying objects as its
underlying morphism. -/
@[simp]
theorem glueObjIso_hom_hom {j : J} {X : M} (hX : E.P j X) :
    (E.glueObjIso c hX).hom.hom = (E.pieceForgetIso j).inv.app ⟨X, hX⟩ := by
  rw [glueObjIso, Iso.trans_hom, comp_hom, Functor.mapIso_hom, corestrict_map_hom, comodIso_hom_hom]
  -- The first isomorphism in `glueObjIso` is the identity of `G.obj X`.
  exact Category.id_comp ((E.pieceForgetIso j).inv.app ⟨X, hX⟩)

/-- The inverse of the comparison with the `j`-th functor has the identification of underlying
objects as its underlying morphism. -/
@[simp]
theorem glueObjIso_inv_hom {j : J} {X : M} (hX : E.P j X) :
    (E.glueObjIso c hX).inv.hom = (E.pieceForgetIso j).hom.app ⟨X, hX⟩ := by
  rw [glueObjIso, Iso.trans_inv, comp_hom, Functor.mapIso_inv, corestrict_map_hom, comodIso_inv_hom]
  -- The first isomorphism in `glueObjIso` is the identity of `G.obj X`.
  exact Category.comp_id ((E.pieceForgetIso j).hom.app ⟨X, hX⟩)

/-- On the `j`-th subcategory, `E.glue c` is `E.piece j` followed by corestriction. -/
noncomputable def ιGlueIso (j : J) :
    (E.P j).ι ⋙ E.glue c ≅ E.piece j ⋙ corestrict (c.ι.app j).hom :=
  NatIso.ofComponents (fun X => E.glueObjIso c X.property) fun {X Y} f => hom_ext <| by
    rw [comp_hom, comp_hom, glueObjIso_hom_hom, glueObjIso_hom_hom]
    -- By `glue_map_hom` and `corestrict_map_hom`, the functors act by `G.map f.hom` and
    -- `((E.piece j).map f).hom` on underlying objects.
    exact (E.pieceForgetIso j).inv.naturality f

/-- The restriction of the glued functor is compared with the `j`-th functor by the identification
of underlying functors. -/
@[simp]
theorem ιGlueIso_hom_app_hom (j : J) (X : (E.P j).FullSubcategory) :
    ((E.ιGlueIso c j).hom.app X).hom = (E.pieceForgetIso j).inv.app X :=
  E.glueObjIso_hom_hom c X.property

/-- The inverse of the comparison of the glued functor with the `j`-th functor is the identification
of underlying functors. -/
@[simp]
theorem ιGlueIso_inv_app_hom (j : J) (X : (E.P j).FullSubcategory) :
    ((E.ιGlueIso c j).inv.app X).hom = (E.pieceForgetIso j).hom.app X :=
  E.glueObjIso_inv_hom c X.property

/-- The glued functor is faithful if the functors on the pieces are. -/
instance faithful_glue [∀ j, (E.piece j).Faithful] : (E.glue c).Faithful where
  map_injective {X Y f g} h := by
    obtain ⟨i, hX⟩ := E.exists_mem X
    obtain ⟨j, hY⟩ := E.exists_mem Y
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have : ((E.P k).ι ⋙ E.glue c).Faithful := Functor.Faithful.of_iso (E.ιGlueIso c k).symm
    let f' : (⟨X, E.monotone hik X hX⟩ : (E.P k).FullSubcategory) ⟶ ⟨Y, E.monotone hjk Y hY⟩ :=
      ObjectProperty.homMk f
    let g' : (⟨X, E.monotone hik X hX⟩ : (E.P k).FullSubcategory) ⟶ ⟨Y, E.monotone hjk Y hY⟩ :=
      ObjectProperty.homMk g
    -- The functor `(E.P k).ι ⋙ E.glue c` sends `f'` to `(E.glue c).map f`, and `g'` likewise.
    have h' : f' = g' := ((E.P k).ι ⋙ E.glue c).map_injective h
    exact congrArg (E.P k).ι.map h'

variable {c} (hc : IsColimit ((Comon.forget C).mapCocone c))

include hc

/-- Let `c` be a colimit cocone. The glued functor is full if the functors on the pieces are, the
objects `G.obj X` are finitely presentable, and the functors `- ⊙ₗ G.obj X` preserve colimits of
shape `J`. -/
theorem full_glue [∀ X : M, PreservesColimitsOfShape J
      (MonoidalLeftAction.actionRight C (G.obj X))]
    [∀ X : M, IsFinitelyPresentable.{w} (G.obj X)] [∀ j, (E.piece j).Full] :
    (E.glue c).Full where
  map_surjective {X Y} f := by
    obtain ⟨i, hX⟩ := E.exists_mem X
    obtain ⟨j, hY⟩ := E.exists_mem Y
    have : Nonempty J := ⟨i⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    replace hX := E.monotone hik X hX
    replace hY := E.monotone hjk Y hY
    have : IsFinitelyPresentable.{w} (E.comod hX).X :=
      inferInstanceAs (IsFinitelyPresentable.{w} (G.obj X))
    have : PreservesColimitsOfShape J (MonoidalLeftAction.actionRight C (E.comod hY).X) :=
      inferInstanceAs (PreservesColimitsOfShape J (MonoidalLeftAction.actionRight C (G.obj Y)))
    -- View `f` as a morphism between the corestrictions to the colimit of the comodules `E.comod _`
    -- over `K k`. Their coactions are given by `corestrict_obj_coact` and `comod_coact`.
    let φ : G.obj X ⟶ G.obj Y := f.hom
    have hφ := f.hom_coact
    rw [E.glue_obj_coact c hX, E.glue_obj_coact c hY] at hφ
    -- It is a morphism over some later `K l`, so it comes from the `l`-th subcategory.
    obtain ⟨l, u, g, hg⟩ := hc.exists_hom_corestrict
      (M := E.comod hX) (N := E.comod hY) { hom := φ, hom_coact := hφ }
    replace hg : g.hom = φ := hg
    have hl : φ ≫ E.coact (E.monotone u.le Y hY) =
        E.coact (E.monotone u.le X hX) ≫ (K.obj l).X ⊴ₗ φ := by
      rw [← E.coact_comp_map u.le hX, ← E.coact_comp_map u.le hY, ← hg]
      -- The coactions in `g.hom_coact` are given by `corestrict_obj_coact` and `comod_coact`, and
      -- the morphism `u` of the preorder `J` is `homOfLE u.le`.
      exact g.hom_coact
    let ψ : E.comod (E.monotone u.le X hX) ⟶ E.comod (E.monotone u.le Y hY) :=
      { hom := φ, hom_coact := hl }
    obtain ⟨χ, hχ⟩ := (E.piece l).map_surjective ((E.comodIso _).inv ≫ ψ ≫ (E.comodIso _).hom)
    have hψ : (E.comodIso _).hom ≫ (E.piece l).map χ ≫ (E.comodIso _).inv = ψ := by simp [hχ]
    exact ⟨χ.hom, hom_ext ((E.comodIso_conj_hom _ _ χ).symm.trans (congrArg Hom.hom hψ))⟩

variable [∀ X : D, PreservesColimitsOfShape J (MonoidalLeftAction.actionRight C X)]
  [∀ X : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft D X)] [Nonempty J]
  {Q : ObjectProperty D} [Q.IsClosedUnderIsomorphisms] (hQ : Q ≤ .isFinitelyPresentable.{w} D)
  (hG : ∀ X : M, Q (G.obj X))
  (hE : ∀ (j : J) (N : Comod D (K.obj j).X), Q N.X → (E.piece j).essImage N)

include hQ hG hE

/-- Let `c` be a colimit cocone, where `J` is nonempty, and suppose that the action preserves
colimits of shape `J` in each variable. Let `Q` be a property of objects of `D`, closed under
isomorphisms, which implies finite presentability and holds for all `G.obj X`. If every comodule
over `K j` whose underlying object satisfies `Q` comes from the `j`-th subcategory, for all `j`,
then a comodule over the colimit comes from `M` if and only if its underlying object satisfies
`Q`. -/
theorem essImage_glue_iff (N : Comod D c.pt.X) : (E.glue c).essImage N ↔ Q N.X := by
  refine ⟨fun ⟨X, ⟨e⟩⟩ => Q.prop_of_iso ((forget D c.pt.X).mapIso e) (hG X), fun hN => ?_⟩
  have : IsFinitelyPresentable.{w} N.X := hQ _ hN
  obtain ⟨j, N', ⟨e⟩⟩ := hc.exists_essImage_corestrict N
  obtain ⟨X, ⟨e'⟩⟩ := hE j N' (Q.prop_of_iso ((forget D c.pt.X).mapIso e).symm hN)
  exact ⟨X.obj, ⟨E.glueObjIso c X.property ≪≫ (corestrict (c.ι.app j).hom).mapIso e' ≪≫ e⟩⟩

/-- Under the assumptions of `TauCeti.Comod.Exhaustion.essImage_glue_iff`, if the functors on the
pieces are moreover fully faithful, then `M` is equivalent to the category of comodules over the
colimit whose underlying object satisfies `Q`. -/
theorem isEquivalence_lift_glue [∀ j, (E.piece j).Full] [∀ j, (E.piece j).Faithful] :
    ((Q.inverseImage (forget D c.pt.X)).lift (E.glue c) hG).IsEquivalence := by
  have (X : M) : IsFinitelyPresentable.{w} (G.obj X) := hQ _ (hG X)
  have := E.full_glue hc
  refine (ObjectProperty.isEquivalence_lift_iff _ _ _).2 ?_
  rw [ObjectProperty.isoClosure_eq_self]
  ext N
  exact E.essImage_glue_iff hc hQ hG hE N

end Exhaustion

section Map

open Functor.OplaxMonoidal

variable {C' : Type u₂} [Category.{v₂} C'] [MonoidalCategory C'] {G : M ⥤ C} {K : J ⥤ Comon C}

/-- Conjugating the image under `F` of a coaction `b`, or taking the image of its conjugate. -/
private theorem map_comp_map_comp_δ_comp_actionHomRight (F : C ⥤ C') [F.OplaxMonoidal] {A Y Z : C}
    (a : Z ⟶ Y) (b : Y ⟶ A ⊗ Y) (e : Y ⟶ Z) :
    F.map a ≫ (F.map b ≫ δ F A Y) ≫ F.obj A ⊴ₗ F.map e = F.map (a ≫ b ≫ A ⊴ₗ e) ≫ δ F A Z := by
  simp

/-- The image of an exhaustion under an oplax monoidal functor `F`: the `j`-th subcategory maps to
comodules over `F.obj (K j)`. -/
@[expose, simps P piece]
def Exhaustion.map (E : Exhaustion G K) (F : C ⥤ C') [F.OplaxMonoidal] :
    Exhaustion (G ⋙ F) (K ⋙ F.mapComon) where
  P := E.P
  monotone := E.monotone
  exists_mem := E.exists_mem
  piece j := E.piece j ⋙ F.mapComod (K.obj j).X
  pieceForgetIso j := Functor.isoWhiskerRight (E.pieceForgetIso j) F
  coact_comp {i j} h {X} hX := by
    have key {A B Y Z : C} (a : Z ⟶ Y) (b : Y ⟶ A ⊗ Y) (f : A ⟶ B) (e : Y ⟶ Z) :
        F.map a ≫ ((F.map b ≫ δ F A Y) ≫ F.map f ⊵ₗ F.obj Y) ≫ F.obj B ⊴ₗ F.map e =
          F.map (a ≫ (b ≫ f ⊵ₗ Y) ≫ B ⊴ₗ e) ≫ δ F B Z := by
      simp
    -- The coactions are those of `Functor.mapComod`, by `Functor.mapComod_obj_coact`.
    exact (key _ _ _ _).trans ((congrArg (F.map · ≫ δ F (K.obj j).X (G.obj X))
      (E.coact_comp h hX)).trans (map_comp_map_comp_δ_comp_actionHomRight F _ _ _).symm)

variable (E : Exhaustion G K) (F : C ⥤ C')

/-- The identification of underlying objects for the image of an exhaustion under `F` is the image
of the identification. -/
@[simp]
theorem Exhaustion.map_pieceForgetIso_hom_app [F.OplaxMonoidal] (j : J)
    (X : (E.P j).FullSubcategory) :
    ((E.map F).pieceForgetIso j).hom.app X = F.map ((E.pieceForgetIso j).hom.app X) :=
  (rfl)

/-- The inverse of the identification of underlying objects for the image of an exhaustion under `F`
is the image of the inverse. -/
@[simp]
theorem Exhaustion.map_pieceForgetIso_inv_app [F.OplaxMonoidal] (j : J)
    (X : (E.P j).FullSubcategory) :
    ((E.map F).pieceForgetIso j).inv.app X = F.map ((E.pieceForgetIso j).inv.app X) :=
  (rfl)

/-- The coaction for the image of an exhaustion under `F` is the image of the coaction, followed by
the cotensorator of `F`. -/
@[simp]
theorem Exhaustion.map_coact [F.OplaxMonoidal] {j : J} {X : M} (hX : (E.map F).P j X) :
    (E.map F).coact hX = F.map (E.coact ((E.map_P F j X).mp hX)) ≫ δ F (K.obj j).X (G.obj X) := by
  rw [coact_def]
  -- The coaction is that of `Functor.mapComod`, by `Functor.mapComod_obj_coact`.
  exact (map_comp_map_comp_δ_comp_actionHomRight F _ _ _).trans
    (congrArg (F.map · ≫ δ F (K.obj j).X (G.obj X)) (E.coact_def hX).symm)

/-- A fully faithful strong monoidal functor preserves fullness of the functors on the pieces. -/
instance Exhaustion.full_map_piece [F.Monoidal] [F.Full] [F.Faithful] (j : J)
    [(E.piece j).Full] : ((E.map F).piece j).Full :=
  -- This is the formula `Exhaustion.map_piece`.
  inferInstanceAs (E.piece j ⋙ F.mapComod (K.obj j).X).Full

/-- A faithful oplax monoidal functor preserves faithfulness of the functors on the pieces. -/
instance Exhaustion.faithful_map_piece [F.OplaxMonoidal] [F.Faithful] (j : J)
    [(E.piece j).Faithful] : ((E.map F).piece j).Faithful :=
  -- This is the formula `Exhaustion.map_piece`.
  inferInstanceAs (E.piece j ⋙ F.mapComod (K.obj j).X).Faithful

end Map

end TauCeti.Comod
