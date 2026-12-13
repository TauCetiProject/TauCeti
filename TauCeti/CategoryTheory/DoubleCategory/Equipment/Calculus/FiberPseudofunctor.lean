/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.ULift
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fiber
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Pseudofunctor
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor
import TauCeti.CategoryTheory.Category.Cat

/-!
# Comparison with fiber pseudofunctors of `srcTgt`

Lifting target universes via `Cat.uliftPseudofunctor` identifies the restriction and extension
pseudofunctors `IsEquipment.restrictPseudofunctor` and `IsEquipment.extendPseudofunctor` up to
equivalence in `LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat` and `LocallyDiscrete (D × D) ⥤ᵖ Cat` with the
pullback and pushforward pseudofunctors of any cleavage or cocleavage of
`PseudoDoubleCategory.srcTgt D`:
- `IsEquipment.restrictPseudofunctorLift` and `IsEquipment.extendPseudofunctorLift` lift the target
  universes of `restrictPseudofunctor` and `extendPseudofunctor`.
- `IsEquipment.restrictPseudofunctorToSrcTgtCleavage` and
  `IsEquipment.extendPseudofunctorToSrcTgtCocleavage` compare them to `srcTgtCleavage` and
  `srcTgtCocleavage`, inducing `IsEquipment.restrictPseudofunctorEquivSrcTgtCleavage`,
  `IsEquipment.restrictPseudofunctorEquivCleavage`,
  `IsEquipment.extendPseudofunctorEquivSrcTgtCocleavage`, and
  `IsEquipment.extendPseudofunctorEquivCocleavage`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

open CategoryTheory CategoryTheory.Bicategory

namespace TauCeti

open PseudoDoubleCategory PseudoDoubleCategoryStruct

namespace IsEquipment

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

section FiberPseudofunctor

open LooseArrow Functor
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

private theorem srcTgtCleavage_pullback_map' {a b c d : D} (f : (a, b) ⟶ (c, d))
    {n n' : LooseHom c d} (α : n ⟶ n') :
    (srcTgtCleavage.pullback f).map ((looseHomToFiber c d).map α) =
      (looseHomToFiber a b).map (restrictMap f.1 f.2 α) := by
  rcases f with ⟨f₁, f₂⟩
  exact srcTgtCleavage_pullback_map f₁ f₂ α

private theorem srcTgtCocleavage_pushforward_map' {a b c d : D} (f : (a, b) ⟶ (c, d))
    {m m' : LooseHom a b} (α : m ⟶ m') :
    (srcTgtCocleavage.pushforward f).map ((looseHomToFiber a b).map α) =
      (looseHomToFiber c d).map (extendMap f.1 f.2 α) := by
  rcases f with ⟨f₁, f₂⟩
  exact srcTgtCocleavage_pushforward_map f₁ f₂ α

private theorem srcTgtCleavage_pullbackId_app (a b : D) (n : LooseHom a b) :
    (srcTgtCleavage.pullbackId (a, b)).app ((looseHomToFiber a b).obj n) =
      (looseHomToFiber a b).mapIso ((restrictFunctorIdIso a b).app n) := by
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  rw [Iso.app_hom, Functor.Cleavage.fiberInclusion_map_pullbackId_hom_app]
  -- `(restrictFunctorIdIso a b).app n` is definitionally `toGlobularIso.toIso`, and
  -- `looseHomToFiber` sends `hom` to the same underlying `Globular` cell.
  erw [Functor.mapIso_hom, Iso.app_hom, looseHomToFiber_map, restrictFunctorIdIso_hom_app]
  rfl

private theorem srcTgtCocleavage_pushforwardId_app (a b : D) (m : LooseHom a b) :
    (srcTgtCocleavage.pushforwardId (a, b)).app ((looseHomToFiber a b).obj m) =
      (looseHomToFiber a b).mapIso ((extendFunctorIdIso a b).app m).symm := by
  have hinv :
      ((srcTgtCocleavage.pushforwardId (a, b)).app ((looseHomToFiber a b).obj m)).symm =
        ((looseHomToFiber a b).mapIso ((extendFunctorIdIso a b).app m).symm).symm := by
    apply Iso.ext
    apply Functor.Fiber.hom_ext
    rw [Iso.symm_hom, Iso.app_inv, Functor.Cocleavage.fiberInclusion_map_pushforwardId_inv_app]
    -- `(extendFunctorIdIso a b).app m` is definitionally `toGlobularIso.toIso`, matching
    -- `looseHomToFiber_map` on the inverse cell.
    erw [Iso.symm_hom, Functor.mapIso_inv, Iso.symm_inv, Iso.app_hom, looseHomToFiber_map,
      extendFunctorIdIso_hom_app]
    rfl
  exact congrArg Iso.symm hinv

omit [IsEquipment D] in
private theorem isEquivalence_uliftDown_looseHomToFiber (a b : D) :
    (ULiftHom.down.{x, max w u, v} ⋙ ULift.downFunctor.{x, w, u} ⋙
      looseHomToFiber a b).IsEquivalence := by
  rw [← fiberEquivLooseHom_inverse]
  exact (ULiftHom.equiv.symm.trans
    (ULift.equivalence.symm.trans (fiberEquivLooseHom a b).symm)).isEquivalence_functor

variable (D) in
/-- Universe-lifted restriction pseudofunctor landing in the same `Cat` universe as the fiber
pseudofunctors of `PseudoDoubleCategory.srcTgt D`. -/
-- Exposed so `(restrictPseudofunctorLift D).obj R` and `.map f` reduce definitionally to
-- `ULiftHom (ULift (LooseHom ...))`, as needed to state the comparison functor components below.
@[expose]
noncomputable def restrictPseudofunctorLift :
    LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{max v x, max u w} :=
  (restrictPseudofunctor D).comp Cat.uliftPseudofunctor.{v, u, x, w}.toPseudofunctor

@[simp]
theorem restrictPseudofunctorLift_obj (R : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctorLift D).obj R =
      Cat.of (ULiftHom.{v} (ULift.{u} (LooseHom R.as.unop.1 R.as.unop.2))) := (rfl)

@[simp]
theorem restrictPseudofunctorLift_map_toFunctor {R S : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S) :
    ((restrictPseudofunctorLift D).map f).toFunctor =
      ULiftHom.down ⋙ ULift.downFunctor ⋙
        restrictFunctor f.as.unop.1 f.as.unop.2 ⋙ ULift.upFunctor ⋙ ULiftHom.up := (rfl)

private noncomputable def restrictLiftApp (R : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctorLift D).obj R ⟶ (srcTgtCleavage (D := D)).pseudofunctor.obj R :=
  (ULiftHom.down.{x, max w u, v} ⋙ ULift.downFunctor.{x, w, u} ⋙
    looseHomToFiber R.as.unop.1 R.as.unop.2).toCatHom

private theorem restrictLiftApp_obj_map {R S : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S)
    (X : (restrictPseudofunctorLift D).obj R) :
    (restrictLiftApp (D := D) S).toFunctor.obj
        (((restrictPseudofunctorLift D).map f).toFunctor.obj X) =
      ((srcTgtCleavage (D := D)).pseudofunctor.map f).toFunctor.obj
        ((restrictLiftApp (D := D) R).toFunctor.obj X) := by
  rcases R with ⟨⟨⟨c, d⟩⟩⟩; rcases S with ⟨⟨⟨a, b⟩⟩⟩
  rw [Functor.Cleavage.pseudofunctor_map, restrictPseudofunctorLift_map_toFunctor]
  -- `ULiftHom`/`ULift` round-trip and `pullback.obj` reduce definitionally to `srcTgtCleavage.obj`.
  exact (srcTgtCleavage_obj f.as.unop.1 f.as.unop.2 _).symm

private theorem restrictLiftApp_map_up (R : LocallyDiscrete (D × D)ᵒᵖ)
    {m n : LooseHom R.as.unop.1 R.as.unop.2} (α : m ⟶ n) :
    (restrictLiftApp (D := D) R).toFunctor.map
        ((ULiftHom.up (C := ULift.{u} (LooseHom R.as.unop.1 R.as.unop.2))).map
          (ULift.upFunctor.{x, w, u}.map α)) =
      (looseHomToFiber R.as.unop.1 R.as.unop.2).map α :=
  -- `ULiftHom.down ∘ ULiftHom.up` and `ULift.downFunctor ∘ ULift.upFunctor` cancel definitionally.
  rfl

private theorem restrictPseudofunctorLift_map_toFiber {R S : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) {X Y : (restrictPseudofunctorLift D).obj R} (α : X ⟶ Y) :
    (restrictLiftApp (D := D) S).toFunctor.map
        (((restrictPseudofunctorLift D).map f).toFunctor.map α) =
      ((srcTgtCleavage (D := D)).pseudofunctor.map f).toFunctor.map
        ((restrictLiftApp (D := D) R).toFunctor.map α) := by
  apply Functor.Fiber.hom_ext
  exact congrArg Fiber.fiberInclusion.map (srcTgtCleavage_pullback_map' f.as.unop _).symm

private theorem restrictPseudofunctorLift_mapId_toFiber
    (R : LocallyDiscrete (D × D)ᵒᵖ) (X : (restrictPseudofunctorLift D).obj R) :
    ((srcTgtCleavage (D := D)).pseudofunctor.mapId R).hom.toNatTrans.app
        ((restrictLiftApp (D := D) R).toFunctor.obj X) =
      (restrictLiftApp (D := D) R).toFunctor.map
        (((restrictPseudofunctorLift D).mapId R).hom.toNatTrans.app X) := by
  rcases R with ⟨⟨⟨a, b⟩⟩⟩
  let n : LooseHom a b := ULift.downFunctor.{x, w, u}.obj (ULiftHom.down.{x, max w u, v}.obj X)
  have hlhs :
      ((srcTgtCleavage (D := D)).pseudofunctor.mapId ⟨Opposite.op (a, b)⟩).hom.toNatTrans.app
          ((restrictLiftApp (D := D) ⟨Opposite.op (a, b)⟩).toFunctor.obj X) =
        (looseHomToFiber a b).map ((restrictFunctorIdIso a b).hom.app n) := by
    rw [Functor.Cleavage.pseudofunctor_mapId, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    exact congrArg Iso.hom (srcTgtCleavage_pullbackId_app a b n)
  have hrhs :
      (restrictLiftApp (D := D) ⟨Opposite.op (a, b)⟩).toFunctor.map
          (((restrictPseudofunctorLift D).mapId ⟨Opposite.op (a, b)⟩).hom.toNatTrans.app X) =
        (looseHomToFiber a b).map ((restrictFunctorIdIso a b).hom.app n) :=
    (congrArg (restrictLiftApp (D := D) ⟨Opposite.op (a, b)⟩).toFunctor.map
      ((Cat.comp_uliftPseudofunctor_mapId_hom_toNatTrans_app
          (restrictPseudofunctor D) ⟨Opposite.op (a, b)⟩ X).trans
        (congrArg (fun α => ULiftHom.up.map (ULift.upFunctor.map α))
          (restrictPseudofunctor_mapId_hom_toNatTrans_app ⟨Opposite.op (a, b)⟩ n)))).trans
      (restrictLiftApp_map_up ⟨Opposite.op (a, b)⟩ _)
  exact hlhs.trans hrhs.symm

private theorem restrictPseudofunctorLift_mapComp_toFiber
    {R S T : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S) (g : S ⟶ T)
    (X : (restrictPseudofunctorLift D).obj R) :
    ((srcTgtCleavage (D := D)).pseudofunctor.mapComp f g).hom.toNatTrans.app
        ((restrictLiftApp (D := D) R).toFunctor.obj X) =
      (restrictLiftApp (D := D) T).toFunctor.map
        (((restrictPseudofunctorLift D).mapComp f g).hom.toNatTrans.app X) := by
  rcases R with ⟨⟨⟨e, f₀⟩⟩⟩; rcases S with ⟨⟨⟨c, d⟩⟩⟩; rcases T with ⟨⟨⟨a, b⟩⟩⟩
  let n : LooseHom e f₀ := ULift.downFunctor.{x, w, u}.obj (ULiftHom.down.{x, max w u, v}.obj X)
  have hlhs :
      ((srcTgtCleavage (D := D)).pseudofunctor.mapComp f g).hom.toNatTrans.app
          ((restrictLiftApp (D := D) ⟨Opposite.op (e, f₀)⟩).toFunctor.obj X) =
        (looseHomToFiber a b).map
          ((restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2).hom.app n) := by
    rw [Functor.Cleavage.pseudofunctor_mapComp, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      restrictFunctorCompIso_hom_app]
    exact (congrArg Iso.hom
      (srcTgtCleavage_pullbackComp_app g.as.unop.1 f.as.unop.1 n g.as.unop.2 f.as.unop.2)).trans
      ((looseHomToFiber a b).mapIso_hom _)
  have hrhs :
      (restrictLiftApp (D := D) ⟨Opposite.op (a, b)⟩).toFunctor.map
          (((restrictPseudofunctorLift D).mapComp f g).hom.toNatTrans.app X) =
        (looseHomToFiber a b).map
          ((restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2).hom.app n) :=
    (congrArg (restrictLiftApp (D := D) ⟨Opposite.op (a, b)⟩).toFunctor.map
      ((Cat.comp_uliftPseudofunctor_mapComp_hom_toNatTrans_app
          (restrictPseudofunctor D) f g X).trans
        (congrArg (fun α => ULiftHom.up.map (ULift.upFunctor.map α))
          (restrictPseudofunctor_mapComp_hom_toNatTrans_app f g n)))).trans
      (restrictLiftApp_map_up ⟨Opposite.op (a, b)⟩ _)
  exact hlhs.trans hrhs.symm

variable (D) in
/-- Strong transformation identifying `restrictPseudofunctorLift D` with the pullback
pseudofunctor of the canonical restriction cleavage `srcTgtCleavage`. -/
noncomputable def restrictPseudofunctorToSrcTgtCleavage :
    restrictPseudofunctorLift D ⟶ (srcTgtCleavage (D := D)).pseudofunctor :=
  Pseudofunctor.StrongTrans.mkOfEq
    restrictLiftApp
    (fun {_ _} f X => restrictLiftApp_obj_map f X)
    (fun {_ _} f {_ _} α =>
      -- Endpoints of `restrictLiftApp_obj_map` agree definitionally, so each `eqToHom` is `𝟙 _`.
      (congrArg (_ ≫ ·) (eqToHom_refl _ rfl)).trans <| (Category.comp_id _).trans <|
        (restrictPseudofunctorLift_map_toFiber f α).trans <|
          (Category.id_comp _).symm.trans (congrArg (· ≫ _) (eqToHom_refl _ rfl).symm))
    (fun R X =>
      -- Endpoints of `restrictLiftApp_obj_map` at `𝟙 R` agree definitionally.
      (congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans <|
        (Category.id_comp _).trans (restrictPseudofunctorLift_mapId_toFiber R X))
    (fun {_ _ _} f g X =>
      -- Endpoints of `restrictLiftApp_obj_map` agree definitionally, so each `eqToHom` is `𝟙 _`.
      have hright :
          eqToHom (restrictLiftApp_obj_map g _) ≫
            ((srcTgtCleavage (D := D)).pseudofunctor.map g).toFunctor.map
              (eqToHom (restrictLiftApp_obj_map f X)) = 𝟙 _ :=
        (congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans <|
          (Category.id_comp _).trans <|
            (congrArg ((srcTgtCleavage (D := D)).pseudofunctor.map g).toFunctor.map
              (eqToHom_refl _ rfl)).trans
              (CategoryTheory.Functor.map_id _ _)
      (congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans <| (Category.id_comp _).trans <|
        (restrictPseudofunctorLift_mapComp_toFiber f g X).trans <|
          ((congrArg
              ((restrictLiftApp _).toFunctor.map
                (((restrictPseudofunctorLift D).mapComp f g).hom.toNatTrans.app X) ≫ ·)
              hright).trans (Category.comp_id _)).symm)

/-- On components, `restrictPseudofunctorToSrcTgtCleavage` forgets the universe lifts and embeds
`LooseHom` into the fiber of `srcTgt D`. -/
@[simp]
theorem restrictPseudofunctorToSrcTgtCleavage_app_toFunctor (R : LocallyDiscrete (D × D)ᵒᵖ) :
    ((restrictPseudofunctorToSrcTgtCleavage D).app R).toFunctor =
      ULiftHom.down.{x, max w u, v} ⋙ ULift.downFunctor.{x, w, u} ⋙
        looseHomToFiber R.as.unop.1 R.as.unop.2 := (rfl)

/-- On objects, the forward naturality component of `restrictPseudofunctorToSrcTgtCleavage` is an
`eqToHom`. -/
@[simp]
theorem restrictPseudofunctorToSrcTgtCleavage_naturality_hom_toNatTrans_app
    {R S : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S)
    (X : (restrictPseudofunctorLift D).obj R) :
    ((restrictPseudofunctorToSrcTgtCleavage D).naturality f).hom.toNatTrans.app X =
      eqToHom (by
        simp only [Cat.Hom.comp_toFunctor, restrictPseudofunctorToSrcTgtCleavage_app_toFunctor]
        exact restrictLiftApp_obj_map f X) := (rfl)

/-- On objects, the inverse naturality component of `restrictPseudofunctorToSrcTgtCleavage` is an
`eqToHom`. -/
@[simp]
theorem restrictPseudofunctorToSrcTgtCleavage_naturality_inv_toNatTrans_app
    {R S : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S)
    (X : (restrictPseudofunctorLift D).obj R) :
    ((restrictPseudofunctorToSrcTgtCleavage D).naturality f).inv.toNatTrans.app X =
      eqToHom (by
        simp only [Cat.Hom.comp_toFunctor, restrictPseudofunctorToSrcTgtCleavage_app_toFunctor]
        exact (restrictLiftApp_obj_map f X).symm) := (rfl)

instance isEquivalence_restrictPseudofunctorToSrcTgtCleavage_app
    (R : LocallyDiscrete (D × D)ᵒᵖ) :
    ((restrictPseudofunctorToSrcTgtCleavage D).app R).toFunctor.IsEquivalence := by
  rw [restrictPseudofunctorToSrcTgtCleavage_app_toFunctor]
  exact isEquivalence_uliftDown_looseHomToFiber R.as.unop.1 R.as.unop.2

variable (D) in
/-- Equivalence between the universe-lifted restriction pseudofunctor and the pullback
pseudofunctor of `srcTgtCleavage`. -/
noncomputable def restrictPseudofunctorEquivSrcTgtCleavage :
    Bicategory.Equivalence (restrictPseudofunctorLift D)
      (srcTgtCleavage (D := D)).pseudofunctor :=
  (restrictPseudofunctorToSrcTgtCleavage D).equivalenceOfIsEquivalence

variable (D) in
/-- The forward strong transformation of `restrictPseudofunctorEquivSrcTgtCleavage` is
`restrictPseudofunctorToSrcTgtCleavage`. -/
@[simp]
theorem restrictPseudofunctorEquivSrcTgtCleavage_hom :
    (restrictPseudofunctorEquivSrcTgtCleavage D).hom =
      restrictPseudofunctorToSrcTgtCleavage D := (rfl)

variable (D) in
/-- The inverse strong transformation of `restrictPseudofunctorEquivSrcTgtCleavage` is the
pointwise quasi-inverse of `restrictPseudofunctorToSrcTgtCleavage`. -/
@[simp]
theorem restrictPseudofunctorEquivSrcTgtCleavage_inv :
    (restrictPseudofunctorEquivSrcTgtCleavage D).inv =
      (restrictPseudofunctorToSrcTgtCleavage D).equivalenceOfIsEquivalence.inv := (rfl)

variable (D) in
/-- Equivalence between the universe-lifted restriction pseudofunctor and the pullback
pseudofunctor of any cleavage `L` of `PseudoDoubleCategory.srcTgt D`. -/
noncomputable def restrictPseudofunctorEquivCleavage
    (L : (PseudoDoubleCategory.srcTgt D).Cleavage) :
    Bicategory.Equivalence (restrictPseudofunctorLift D) L.pseudofunctor :=
  (restrictPseudofunctorEquivSrcTgtCleavage D).trans (srcTgtCleavage.pseudofunctorEquivalence L)

variable (D) in
/-- The forward strong transformation of `restrictPseudofunctorEquivCleavage` factors through
`restrictPseudofunctorToSrcTgtCleavage` and `srcTgtCleavage.pseudofunctorStrongTrans`. -/
@[simp]
theorem restrictPseudofunctorEquivCleavage_hom
    (L : (PseudoDoubleCategory.srcTgt D).Cleavage) :
    (restrictPseudofunctorEquivCleavage D L).hom =
      restrictPseudofunctorToSrcTgtCleavage D ≫ srcTgtCleavage.pseudofunctorStrongTrans L :=
  (rfl)

variable (D) in
/-- The inverse strong transformation of `restrictPseudofunctorEquivCleavage` factors through
`L.pseudofunctorStrongTrans` and the inverse of `restrictPseudofunctorToSrcTgtCleavage`. -/
@[simp]
theorem restrictPseudofunctorEquivCleavage_inv
    (L : (PseudoDoubleCategory.srcTgt D).Cleavage) :
    (restrictPseudofunctorEquivCleavage D L).inv =
      L.pseudofunctorStrongTrans srcTgtCleavage ≫
        (restrictPseudofunctorToSrcTgtCleavage D).equivalenceOfIsEquivalence.inv :=
  (rfl)

variable (D) in
/-- Universe-lifted extension pseudofunctor landing in the same `Cat` universe as the fiber
pseudofunctors of `PseudoDoubleCategory.srcTgt D`. -/
-- Exposed so `(extendPseudofunctorLift D).obj R` and `.map f` reduce definitionally to
-- `ULiftHom (ULift (LooseHom ...))`, as needed to state the comparison functor components below.
@[expose]
noncomputable def extendPseudofunctorLift :
    LocallyDiscrete (D × D) ⥤ᵖ Cat.{max v x, max u w} :=
  (extendPseudofunctor D).comp Cat.uliftPseudofunctor.{v, u, x, w}.toPseudofunctor

@[simp]
theorem extendPseudofunctorLift_obj (R : LocallyDiscrete (D × D)) :
    (extendPseudofunctorLift D).obj R =
      Cat.of (ULiftHom.{v} (ULift.{u} (LooseHom R.as.1 R.as.2))) := (rfl)

@[simp]
theorem extendPseudofunctorLift_map_toFunctor {R S : LocallyDiscrete (D × D)} (f : R ⟶ S) :
    ((extendPseudofunctorLift D).map f).toFunctor =
      ULiftHom.down ⋙ ULift.downFunctor ⋙
        extendFunctor f.as.1 f.as.2 ⋙ ULift.upFunctor ⋙ ULiftHom.up := (rfl)

private noncomputable def extendLiftApp (R : LocallyDiscrete (D × D)) :
    (extendPseudofunctorLift D).obj R ⟶ (srcTgtCocleavage (D := D)).pseudofunctor.obj R :=
  (ULiftHom.down.{x, max w u, v} ⋙ ULift.downFunctor.{x, w, u} ⋙
    looseHomToFiber R.as.1 R.as.2).toCatHom

private theorem extendLiftApp_obj_map {R S : LocallyDiscrete (D × D)} (f : R ⟶ S)
    (X : (extendPseudofunctorLift D).obj R) :
    (extendLiftApp (D := D) S).toFunctor.obj
        (((extendPseudofunctorLift D).map f).toFunctor.obj X) =
      ((srcTgtCocleavage (D := D)).pseudofunctor.map f).toFunctor.obj
        ((extendLiftApp (D := D) R).toFunctor.obj X) := by
  rcases R with ⟨⟨a, b⟩⟩; rcases S with ⟨⟨c, d⟩⟩
  rw [Functor.Cocleavage.pseudofunctor_map, extendPseudofunctorLift_map_toFunctor]
  -- `ULiftHom`/`ULift` round-trip and `pushforward.obj` reduce definitionally.
  exact (srcTgtCocleavage_obj f.as.1 f.as.2 _).symm

private theorem extendLiftApp_map_up (R : LocallyDiscrete (D × D))
    {m n : LooseHom R.as.1 R.as.2} (α : m ⟶ n) :
    (extendLiftApp (D := D) R).toFunctor.map
        ((ULiftHom.up (C := ULift.{u} (LooseHom R.as.1 R.as.2))).map
          (ULift.upFunctor.{x, w, u}.map α)) =
      (looseHomToFiber R.as.1 R.as.2).map α :=
  -- `ULiftHom.down ∘ ULiftHom.up` and `ULift.downFunctor ∘ ULift.upFunctor` cancel definitionally.
  rfl

private theorem extendPseudofunctorLift_map_toFiber {R S : LocallyDiscrete (D × D)}
    (f : R ⟶ S) {X Y : (extendPseudofunctorLift D).obj R} (α : X ⟶ Y) :
    (extendLiftApp (D := D) S).toFunctor.map
        (((extendPseudofunctorLift D).map f).toFunctor.map α) =
      ((srcTgtCocleavage (D := D)).pseudofunctor.map f).toFunctor.map
        ((extendLiftApp (D := D) R).toFunctor.map α) := by
  apply Functor.Fiber.hom_ext
  exact congrArg Fiber.fiberInclusion.map (srcTgtCocleavage_pushforward_map' f.as _).symm

private theorem extendPseudofunctorLift_mapId_toFiber
    (R : LocallyDiscrete (D × D)) (X : (extendPseudofunctorLift D).obj R) :
    ((srcTgtCocleavage (D := D)).pseudofunctor.mapId R).hom.toNatTrans.app
        ((extendLiftApp (D := D) R).toFunctor.obj X) =
      (extendLiftApp (D := D) R).toFunctor.map
        (((extendPseudofunctorLift D).mapId R).hom.toNatTrans.app X) := by
  rcases R with ⟨⟨a, b⟩⟩
  let m : LooseHom a b := ULift.downFunctor.{x, w, u}.obj (ULiftHom.down.{x, max w u, v}.obj X)
  have hlhs :
      ((srcTgtCocleavage (D := D)).pseudofunctor.mapId ⟨(a, b)⟩).hom.toNatTrans.app
          ((extendLiftApp (D := D) ⟨(a, b)⟩).toFunctor.obj X) =
        (looseHomToFiber a b).map ((extendFunctorIdIso a b).inv.app m) := by
    rw [Functor.Cocleavage.pseudofunctor_mapId, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    exact congrArg Iso.hom (srcTgtCocleavage_pushforwardId_app a b m)
  have hrhs :
      (extendLiftApp (D := D) ⟨(a, b)⟩).toFunctor.map
          (((extendPseudofunctorLift D).mapId ⟨(a, b)⟩).hom.toNatTrans.app X) =
        (looseHomToFiber a b).map ((extendFunctorIdIso a b).inv.app m) :=
    (congrArg (extendLiftApp (D := D) ⟨(a, b)⟩).toFunctor.map
      ((Cat.comp_uliftPseudofunctor_mapId_hom_toNatTrans_app
          (extendPseudofunctor D) ⟨(a, b)⟩ X).trans
        (congrArg (fun α => ULiftHom.up.map (ULift.upFunctor.map α))
          (extendPseudofunctor_mapId_hom_toNatTrans_app ⟨(a, b)⟩ m)))).trans
      (extendLiftApp_map_up ⟨(a, b)⟩ _)
  exact hlhs.trans hrhs.symm

private theorem extendPseudofunctorLift_mapComp_toFiber
    {R S T : LocallyDiscrete (D × D)} (f : R ⟶ S) (g : S ⟶ T)
    (X : (extendPseudofunctorLift D).obj R) :
    ((srcTgtCocleavage (D := D)).pseudofunctor.mapComp f g).hom.toNatTrans.app
        ((extendLiftApp (D := D) R).toFunctor.obj X) =
      (extendLiftApp (D := D) T).toFunctor.map
        (((extendPseudofunctorLift D).mapComp f g).hom.toNatTrans.app X) := by
  rcases R with ⟨⟨a, b⟩⟩; rcases S with ⟨⟨c, d⟩⟩; rcases T with ⟨⟨e, f₀⟩⟩
  let m : LooseHom a b := ULift.downFunctor.{x, w, u}.obj (ULiftHom.down.{x, max w u, v}.obj X)
  have hlhs :
      ((srcTgtCocleavage (D := D)).pseudofunctor.mapComp f g).hom.toNatTrans.app
          ((extendLiftApp (D := D) ⟨(a, b)⟩).toFunctor.obj X) =
        (looseHomToFiber e f₀).map
          ((extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2).hom.app m) := by
    rw [Functor.Cocleavage.pseudofunctor_mapComp, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      extendFunctorCompIso_hom_app]
    exact (congrArg Iso.hom
      (srcTgtCocleavage_pushforwardComp_app f.as.1 g.as.1 m f.as.2 g.as.2)).trans
      ((looseHomToFiber e f₀).mapIso_hom _)
  have hrhs :
      (extendLiftApp (D := D) ⟨(e, f₀)⟩).toFunctor.map
          (((extendPseudofunctorLift D).mapComp f g).hom.toNatTrans.app X) =
        (looseHomToFiber e f₀).map
          ((extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2).hom.app m) :=
    (congrArg (extendLiftApp (D := D) ⟨(e, f₀)⟩).toFunctor.map
      ((Cat.comp_uliftPseudofunctor_mapComp_hom_toNatTrans_app
          (extendPseudofunctor D) f g X).trans
        (congrArg (fun α => ULiftHom.up.map (ULift.upFunctor.map α))
          (extendPseudofunctor_mapComp_hom_toNatTrans_app f g m)))).trans
      (extendLiftApp_map_up ⟨(e, f₀)⟩ _)
  exact hlhs.trans hrhs.symm

variable (D) in
/-- Strong transformation identifying `extendPseudofunctorLift D` with the pushforward
pseudofunctor of the canonical extension cocleavage `srcTgtCocleavage`. -/
noncomputable def extendPseudofunctorToSrcTgtCocleavage :
    extendPseudofunctorLift D ⟶ (srcTgtCocleavage (D := D)).pseudofunctor :=
  Pseudofunctor.StrongTrans.mkOfEq
    extendLiftApp
    (fun {_ _} f X => extendLiftApp_obj_map f X)
    (fun {_ _} f {_ _} α =>
      -- Endpoints of `extendLiftApp_obj_map` agree definitionally, so each `eqToHom` is `𝟙 _`.
      (congrArg (_ ≫ ·) (eqToHom_refl _ rfl)).trans <| (Category.comp_id _).trans <|
        (extendPseudofunctorLift_map_toFiber f α).trans <|
          (Category.id_comp _).symm.trans (congrArg (· ≫ _) (eqToHom_refl _ rfl).symm))
    (fun R X =>
      -- Endpoints of `extendLiftApp_obj_map` at `𝟙 R` agree definitionally.
      (congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans <|
        (Category.id_comp _).trans (extendPseudofunctorLift_mapId_toFiber R X))
    (fun {_ _ _} f g X =>
      -- Endpoints of `extendLiftApp_obj_map` agree definitionally, so each `eqToHom` is `𝟙 _`.
      have hright :
          eqToHom (extendLiftApp_obj_map g _) ≫
            ((srcTgtCocleavage (D := D)).pseudofunctor.map g).toFunctor.map
              (eqToHom (extendLiftApp_obj_map f X)) = 𝟙 _ :=
        (congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans <|
          (Category.id_comp _).trans <|
            (congrArg ((srcTgtCocleavage (D := D)).pseudofunctor.map g).toFunctor.map
              (eqToHom_refl _ rfl)).trans
              (CategoryTheory.Functor.map_id _ _)
      (congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans <| (Category.id_comp _).trans <|
        (extendPseudofunctorLift_mapComp_toFiber f g X).trans <|
          ((congrArg
              ((extendLiftApp _).toFunctor.map
                (((extendPseudofunctorLift D).mapComp f g).hom.toNatTrans.app X) ≫ ·)
              hright).trans (Category.comp_id _)).symm)

/-- On components, `extendPseudofunctorToSrcTgtCocleavage` forgets the universe lifts and embeds
`LooseHom` into the fiber of `srcTgt D`. -/
@[simp]
theorem extendPseudofunctorToSrcTgtCocleavage_app_toFunctor (R : LocallyDiscrete (D × D)) :
    ((extendPseudofunctorToSrcTgtCocleavage D).app R).toFunctor =
      ULiftHom.down.{x, max w u, v} ⋙ ULift.downFunctor.{x, w, u} ⋙
        looseHomToFiber R.as.1 R.as.2 := (rfl)

/-- On objects, the forward naturality component of `extendPseudofunctorToSrcTgtCocleavage` is an
`eqToHom`. -/
@[simp]
theorem extendPseudofunctorToSrcTgtCocleavage_naturality_hom_toNatTrans_app
    {R S : LocallyDiscrete (D × D)} (f : R ⟶ S)
    (X : (extendPseudofunctorLift D).obj R) :
    ((extendPseudofunctorToSrcTgtCocleavage D).naturality f).hom.toNatTrans.app X =
      eqToHom (by
        simp only [Cat.Hom.comp_toFunctor, extendPseudofunctorToSrcTgtCocleavage_app_toFunctor]
        exact extendLiftApp_obj_map f X) := (rfl)

/-- On objects, the inverse naturality component of `extendPseudofunctorToSrcTgtCocleavage` is an
`eqToHom`. -/
@[simp]
theorem extendPseudofunctorToSrcTgtCocleavage_naturality_inv_toNatTrans_app
    {R S : LocallyDiscrete (D × D)} (f : R ⟶ S)
    (X : (extendPseudofunctorLift D).obj R) :
    ((extendPseudofunctorToSrcTgtCocleavage D).naturality f).inv.toNatTrans.app X =
      eqToHom (by
        simp only [Cat.Hom.comp_toFunctor, extendPseudofunctorToSrcTgtCocleavage_app_toFunctor]
        exact (extendLiftApp_obj_map f X).symm) := (rfl)

instance isEquivalence_extendPseudofunctorToSrcTgtCocleavage_app
    (R : LocallyDiscrete (D × D)) :
    ((extendPseudofunctorToSrcTgtCocleavage D).app R).toFunctor.IsEquivalence := by
  rw [extendPseudofunctorToSrcTgtCocleavage_app_toFunctor]
  exact isEquivalence_uliftDown_looseHomToFiber R.as.1 R.as.2

variable (D) in
/-- Equivalence between the universe-lifted extension pseudofunctor and the pushforward
pseudofunctor of `srcTgtCocleavage`. -/
noncomputable def extendPseudofunctorEquivSrcTgtCocleavage :
    Bicategory.Equivalence (extendPseudofunctorLift D)
      (srcTgtCocleavage (D := D)).pseudofunctor :=
  (extendPseudofunctorToSrcTgtCocleavage D).equivalenceOfIsEquivalence

variable (D) in
/-- The forward strong transformation of `extendPseudofunctorEquivSrcTgtCocleavage` is
`extendPseudofunctorToSrcTgtCocleavage`. -/
@[simp]
theorem extendPseudofunctorEquivSrcTgtCocleavage_hom :
    (extendPseudofunctorEquivSrcTgtCocleavage D).hom =
      extendPseudofunctorToSrcTgtCocleavage D := (rfl)

variable (D) in
/-- The inverse strong transformation of `extendPseudofunctorEquivSrcTgtCocleavage` is the
pointwise quasi-inverse of `extendPseudofunctorToSrcTgtCocleavage`. -/
@[simp]
theorem extendPseudofunctorEquivSrcTgtCocleavage_inv :
    (extendPseudofunctorEquivSrcTgtCocleavage D).inv =
      (extendPseudofunctorToSrcTgtCocleavage D).equivalenceOfIsEquivalence.inv := (rfl)

variable (D) in
/-- Equivalence between the universe-lifted extension pseudofunctor and the pushforward
pseudofunctor of any cocleavage `K` of `PseudoDoubleCategory.srcTgt D`. -/
noncomputable def extendPseudofunctorEquivCocleavage
    (K : (PseudoDoubleCategory.srcTgt D).Cocleavage) :
    Bicategory.Equivalence (extendPseudofunctorLift D) K.pseudofunctor :=
  (extendPseudofunctorEquivSrcTgtCocleavage D).trans
    (srcTgtCocleavage.pseudofunctorEquivalence K)

variable (D) in
/-- The forward strong transformation of `extendPseudofunctorEquivCocleavage` factors through
`extendPseudofunctorToSrcTgtCocleavage` and `srcTgtCocleavage.pseudofunctorStrongTrans`. -/
@[simp]
theorem extendPseudofunctorEquivCocleavage_hom
    (K : (PseudoDoubleCategory.srcTgt D).Cocleavage) :
    (extendPseudofunctorEquivCocleavage D K).hom =
      extendPseudofunctorToSrcTgtCocleavage D ≫ srcTgtCocleavage.pseudofunctorStrongTrans K :=
  (rfl)

variable (D) in
/-- The inverse strong transformation of `extendPseudofunctorEquivCocleavage` factors through
`K.pseudofunctorStrongTrans` and the inverse of `extendPseudofunctorToSrcTgtCocleavage`. -/
@[simp]
theorem extendPseudofunctorEquivCocleavage_inv
    (K : (PseudoDoubleCategory.srcTgt D).Cocleavage) :
    (extendPseudofunctorEquivCocleavage D K).inv =
      K.pseudofunctorStrongTrans srcTgtCocleavage ≫
        (extendPseudofunctorToSrcTgtCocleavage D).equivalenceOfIsEquivalence.inv :=
  (rfl)

end FiberPseudofunctor

end IsEquipment

end TauCeti
