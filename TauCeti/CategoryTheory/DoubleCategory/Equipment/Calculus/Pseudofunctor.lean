/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fiber
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor

/-!
# Restriction and extension as pseudofunctors

In an equipment `D`, restriction and extension along pairs of tight arrows assemble into a
contravariant pseudofunctor `restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat` and a
covariant pseudofunctor `extendPseudofunctor : LocallyDiscrete (D × D) ⥤ᵖ Cat` valued in the
globular hom-categories `LooseHom a b`. Their comparison isomorphisms are the canonical
comparisons between composite and iterated restrictions or extensions, and their coherence laws
follow from the cleavage and cocleavage of the source–target functor `srcTgt` through the
faithful embedding `looseHomToFiber`.

When the universes of loose arrows and cells absorb those of objects and tight arrows,
`looseHomToFiber` assembles into pointwise-equivalence strong transformations identifying
`restrictPseudofunctor` with `srcTgtCleavage.pseudofunctor` and `extendPseudofunctor` with
`srcTgtCocleavage.pseudofunctor`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti.IsEquipment

open CategoryTheory PseudoDoubleCategoryStruct Opposite LooseArrow
open scoped CategoryTheory.Bicategory

section Pseudofunctors

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

/-- Associativity of the restriction composition comparisons at arbitrary supplied composites. -/
theorem restrictFunctorCompIso_assoc {A B C E : D × D}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (fg : A ⟶ C) (gh : B ⟶ E) (fgh : A ⟶ E)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : f ≫ gh = fgh)
    (n : LooseHom E.1 E.2) :
    (restrictFunctorCompIso f gh fgh hfgh).hom.app n ≫
        (restrictFunctor f.1 f.2).map ((restrictFunctorCompIso g h gh hgh).hom.app n) =
      (restrictFunctorCompIso fg h fgh
          (by rw [← hfgh, ← hgh, ← hfg, Category.assoc])).hom.app n ≫
        (restrictFunctorCompIso f g fg hfg).hom.app ((restrictFunctor h.1 h.2).obj n) := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases C with ⟨e, z⟩
  rcases E with ⟨i, j⟩
  apply (fiberEquivLooseHom a b).inverse.map_injective
  have hc := srcTgtCleavage.pullbackComp'_hom_app_map_pullbackComp'_hom_app
    f g h fg gh fgh hfg hgh hfgh ((looseHomToFiber i j).obj n)
  simp only [← Iso.app_hom] at hc
  -- Split endpoints let the cleavage objects reduce to the canonical fiber images.
  erw [srcTgtCleavage_pullbackComp'_app, srcTgtCleavage_pullbackComp'_app,
    srcTgtCleavage_pullbackComp'_app, srcTgtCleavage_pullbackComp'_app] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom] at hc
  erw [srcTgtCleavage_pullback_restrictFunctor_map] at hc
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_comp]
  exact hc

/-- Right unit cancellation for the restriction composition comparison. -/
@[simp]
theorem restrictFunctorCompIso_comp_id {A B : D × D} (f : A ⟶ B) (hf : f ≫ 𝟙 B = f)
    (n : LooseHom B.1 B.2) :
    vcomp ((restrictFunctorCompIso f (𝟙 B) f hf).hom.app n)
        ((restrictFunctor f.1 f.2).map (restrictCell (𝟙 B.1) n (𝟙 B.2)))
        (Category.id_comp (𝟙 A.1)) (Category.id_comp (𝟙 A.2)) =
      cellId ((restrictFunctor f.1 f.2).obj n) := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases f with ⟨f, g⟩
  dsimp only
  apply (fiberEquivLooseHom a b).inverse.map_injective
  have hc := srcTgtCleavage.pullbackComp'_hom_app_map_pullbackId_hom_app
    (f, g) hf ((looseHomToFiber c d).obj n)
  simp only [← Iso.app_hom] at hc
  -- Split endpoints let the cleavage objects reduce to the canonical fiber images.
  erw [srcTgtCleavage_pullbackComp'_app, srcTgtCleavage_pullbackId_app] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom] at hc
  erw [srcTgtCleavage_pullback_restrictFunctor_map] at hc
  rw [fiberEquivLooseHom_inverse]
  have h1 : (looseHomToFiber a b).map
      ((restrictFunctorCompIso (f, g) (𝟙 (c, d)) (f, g) hf).hom.app n ≫
        (restrictFunctor f g).map ((restrictFunctorIdIso c d).hom.app n)) =
      (looseHomToFiber a b).map (𝟙 ((restrictFunctor f g).obj n)) := by
    rw [Functor.map_comp, Functor.map_id]
    exact hc
  simpa only [LooseHom.comp_def, LooseHom.id_def, restrictFunctorIdIso_hom_app] using h1

/-- Left unit cancellation for the restriction composition comparison. -/
@[simp]
theorem restrictFunctorCompIso_id_comp {A B : D × D} (f : A ⟶ B) (hf : 𝟙 A ≫ f = f)
    (n : LooseHom B.1 B.2) :
    (restrictFunctorCompIso (𝟙 A) f f hf).hom.app n ≫
        restrictCell (𝟙 A.1) ((restrictFunctor f.1 f.2).obj n) (𝟙 A.2) =
      cellId ((restrictFunctor f.1 f.2).obj n) := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases f with ⟨f, g⟩
  dsimp only
  apply (fiberEquivLooseHom a b).inverse.map_injective
  have hc := srcTgtCleavage.pullbackComp'_hom_app_pullbackId_hom_app
    (f, g) hf ((looseHomToFiber c d).obj n)
  simp only [← Iso.app_hom] at hc
  -- Split endpoints let the cleavage objects reduce to the canonical fiber images.
  erw [srcTgtCleavage_pullbackComp'_app, srcTgtCleavage_pullbackId_app] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom] at hc
  rw [fiberEquivLooseHom_inverse]
  have h1 : (looseHomToFiber a b).map
      ((restrictFunctorCompIso (𝟙 (a, b)) (f, g) (f, g) hf).hom.app n ≫
        (restrictFunctorIdIso a b).hom.app ((restrictFunctor f g).obj n)) =
      (looseHomToFiber a b).map (𝟙 ((restrictFunctor f g).obj n)) := by
    rw [Functor.map_comp, Functor.map_id]
    exact hc
  simpa only [LooseHom.id_def, restrictFunctorIdIso_hom_app] using h1

/-- The contravariant pseudofunctor of restriction on globular hom-categories. It sends
`(a, b)` to `LooseHom a b` and a reversed pair of tight arrows to restriction. -/
-- Exposed so the object, functor, and comparison lemmas elaborate with concrete globular
-- hom-categories as endpoints.
@[expose]
noncomputable def restrictPseudofunctor :
    LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun A ↦ Cat.of (LooseHom A.unop.1 A.unop.2))
    (fun f ↦ restrictFunctor f.unop.1 f.unop.2)
    (fun A ↦ restrictFunctorIdIso A.unop.1 A.unop.2)
    (fun f g fg h ↦ restrictFunctorCompIso g.unop f.unop fg.unop (by rw [← h]; rfl))
    (fun f g h fg gh fgh hfg hgh hfgh hfgh' n ↦ by
      obtain rfl : fgh = fg ≫ h := hfgh.symm
      exact restrictFunctorCompIso_assoc h.unop g.unop f.unop gh.unop fg.unop (fg ≫ h).unop
        (by rw [← hgh]; rfl) (by rw [← hfg]; rfl) rfl n)
    (fun _ _ _ ↦ by simp; rfl)
    (fun _ _ _ ↦ by simp; rfl)

@[simp]
theorem restrictPseudofunctor_obj (A : LocallyDiscrete (D × D)ᵒᵖ) :
    restrictPseudofunctor.obj A = Cat.of (LooseHom A.as.unop.1 A.as.unop.2) := (rfl)

@[simp]
theorem restrictPseudofunctor_map_toFunctor {A B : LocallyDiscrete (D × D)ᵒᵖ} (f : A ⟶ B) :
    (restrictPseudofunctor.map f).toFunctor = restrictFunctor f.as.unop.1 f.as.unop.2 := (rfl)

/-- The unit comparison of `restrictPseudofunctor` is `restrictFunctorIdIso`. -/
@[simp]
theorem restrictPseudofunctor_mapId (A : LocallyDiscrete (D × D)ᵒᵖ) :
    restrictPseudofunctor.mapId A =
      Cat.Hom.isoMk (restrictFunctorIdIso A.as.unop.1 A.as.unop.2) := (rfl)

/-- The composition comparison of `restrictPseudofunctor` is `restrictFunctorCompIso`. -/
@[simp]
theorem restrictPseudofunctor_mapComp {A B C : LocallyDiscrete (D × D)ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C) :
    restrictPseudofunctor.mapComp f g =
      Cat.Hom.isoMk (restrictFunctorCompIso g.as.unop f.as.unop (f.as ≫ g.as).unop rfl) := (rfl)

/-- Component of the flexible composition comparison of `restrictPseudofunctor`. -/
@[simp]
theorem restrictPseudofunctor_mapComp'_hom_toNatTrans_app {A B C : LocallyDiscrete (D × D)ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C) (fg : A ⟶ C) (h : f ≫ g = fg)
    (n : LooseHom A.as.unop.1 A.as.unop.2) :
    (restrictPseudofunctor.mapComp' f g fg h).hom.toNatTrans.app n =
      (restrictFunctorCompIso g.as.unop f.as.unop fg.as.unop
        (by cases h; rfl)).hom.app n := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `mkCatPseudofunctor` stores this component; `Cat` wrappers and `LocallyDiscrete.as` reduce.
  rfl

/-- Component of the inverse flexible composition comparison of `restrictPseudofunctor`. -/
@[simp]
theorem restrictPseudofunctor_mapComp'_inv_toNatTrans_app {A B C : LocallyDiscrete (D × D)ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C) (fg : A ⟶ C) (h : f ≫ g = fg)
    (n : LooseHom A.as.unop.1 A.as.unop.2) :
    (restrictPseudofunctor.mapComp' f g fg h).inv.toNatTrans.app n =
      (restrictFunctorCompIso g.as.unop f.as.unop fg.as.unop
        (by cases h; rfl)).inv.app n := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `mkCatPseudofunctor` stores this component; `Cat` wrappers and `LocallyDiscrete.as` reduce.
  rfl

/-- Associativity of the extension composition comparisons at arbitrary supplied composites. -/
theorem extendFunctorCompIso_assoc {A B C E : D × D}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (fg : A ⟶ C) (gh : B ⟶ E) (fgh : A ⟶ E)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh)
    (m : LooseHom A.1 A.2) :
    (extendFunctorCompIso fg h fgh hfgh).hom.app m ≫
        (extendFunctor h.1 h.2).map ((extendFunctorCompIso f g fg hfg).hom.app m) =
      (extendFunctorCompIso f gh fgh hfgh').hom.app m ≫
        (extendFunctorCompIso g h gh hgh).hom.app ((extendFunctor f.1 f.2).obj m) := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases C with ⟨e, z⟩
  rcases E with ⟨i, j⟩
  apply (fiberEquivLooseHom i j).inverse.map_injective
  have hc := srcTgtCocleavage.pushforwardComp'_hom_app_map_pushforwardComp'_hom_app
    f g h fg gh fgh hfg hgh hfgh hfgh' ((looseHomToFiber a b).obj m)
  simp only [← Iso.app_hom] at hc
  -- Split endpoints let the cocleavage objects reduce to the canonical fiber images.
  erw [srcTgtCocleavage_pushforwardComp'_app, srcTgtCocleavage_pushforwardComp'_app,
    srcTgtCocleavage_pushforwardComp'_app, srcTgtCocleavage_pushforwardComp'_app] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom] at hc
  erw [srcTgtCocleavage_pushforward_extendFunctor_map] at hc
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_comp]
  exact hc

/-- Left unit cancellation for the extension composition comparison. -/
@[simp]
theorem extendFunctorCompIso_id_comp {A B : D × D} (f : A ⟶ B) (hf : 𝟙 A ≫ f = f)
    (m : LooseHom A.1 A.2) :
    vcomp ((extendFunctorCompIso (𝟙 A) f f hf).hom.app m)
        ((extendFunctor f.1 f.2).map
          (IsOpcartesianCell.desc (extendCell (𝟙 A.1) m (𝟙 A.2)) (cellId m)
            (Category.id_comp (𝟙 A.1)) (Category.id_comp (𝟙 A.2))))
        (Category.id_comp (𝟙 B.1)) (Category.id_comp (𝟙 B.2)) =
      cellId ((extendFunctor f.1 f.2).obj m) := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases f with ⟨f, g⟩
  dsimp only
  apply (fiberEquivLooseHom c d).inverse.map_injective
  have hc := srcTgtCocleavage.pushforwardComp'_hom_app_map_pushforwardId_hom_app
    (f, g) hf ((looseHomToFiber a b).obj m)
  simp only [← Iso.app_hom] at hc
  -- Split endpoints let the cocleavage objects reduce to the canonical fiber images.
  erw [srcTgtCocleavage_pushforwardComp'_app, srcTgtCocleavage_pushforwardId_app] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom] at hc
  erw [srcTgtCocleavage_pushforward_extendFunctor_map] at hc
  rw [fiberEquivLooseHom_inverse]
  have h1 : (looseHomToFiber c d).map
      ((extendFunctorCompIso (𝟙 (a, b)) (f, g) (f, g) hf).hom.app m ≫
        (extendFunctor f g).map ((extendFunctorIdIso a b).inv.app m)) =
      (looseHomToFiber c d).map (𝟙 ((extendFunctor f g).obj m)) := by
    rw [Functor.map_comp, Functor.map_id]
    exact hc
  simpa only [LooseHom.comp_def, LooseHom.id_def, extendFunctorIdIso_inv_app] using h1

/-- Right unit cancellation for the extension composition comparison. -/
@[simp]
theorem extendFunctorCompIso_comp_id {A B : D × D} (f : A ⟶ B) (hf : f ≫ 𝟙 B = f)
    (m : LooseHom A.1 A.2) :
    (extendFunctorCompIso f (𝟙 B) f hf).hom.app m ≫
        IsOpcartesianCell.desc (extendCell (𝟙 B.1) ((extendFunctor f.1 f.2).obj m) (𝟙 B.2))
          (cellId ((extendFunctor f.1 f.2).obj m))
          (Category.id_comp (𝟙 B.1)) (Category.id_comp (𝟙 B.2)) =
      cellId ((extendFunctor f.1 f.2).obj m) := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases f with ⟨f, g⟩
  dsimp only
  apply (fiberEquivLooseHom c d).inverse.map_injective
  have hc := srcTgtCocleavage.pushforwardComp'_hom_app_pushforwardId_hom_app
    (f, g) hf ((looseHomToFiber a b).obj m)
  simp only [← Iso.app_hom] at hc
  -- Split endpoints let the cocleavage objects reduce to the canonical fiber images.
  erw [srcTgtCocleavage_pushforwardComp'_app, srcTgtCocleavage_pushforwardId_app] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom] at hc
  rw [fiberEquivLooseHom_inverse]
  have h1 : (looseHomToFiber c d).map
      ((extendFunctorCompIso (f, g) (𝟙 (c, d)) (f, g) hf).hom.app m ≫
        (extendFunctorIdIso c d).inv.app ((extendFunctor f g).obj m)) =
      (looseHomToFiber c d).map (𝟙 ((extendFunctor f g).obj m)) := by
    rw [Functor.map_comp, Functor.map_id]
    exact hc
  simpa only [LooseHom.id_def, extendFunctorIdIso_inv_app] using h1

/-- The covariant pseudofunctor of extension on globular hom-categories. It sends
`(a, b)` to `LooseHom a b` and a pair of tight arrows to extension. -/
-- Exposed so the object, functor, and comparison lemmas elaborate with concrete globular
-- hom-categories as endpoints.
@[expose]
noncomputable def extendPseudofunctor :
    LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun A ↦ Cat.of (LooseHom A.1 A.2))
    (fun f ↦ extendFunctor f.1 f.2)
    (fun A ↦ (extendFunctorIdIso A.1 A.2).symm)
    (fun f g fg h ↦ extendFunctorCompIso f g fg h)
    (fun _ _ _ _ _ _ _ _ _ _ m ↦ extendFunctorCompIso_assoc _ _ _ _ _ _ _ _ _ _ m)
    (fun _ _ _ ↦ by simp; rfl)
    (fun _ _ _ ↦ by simp; rfl)

@[simp]
theorem extendPseudofunctor_obj (A : LocallyDiscrete (D × D)) :
    extendPseudofunctor.obj A = Cat.of (LooseHom A.as.1 A.as.2) := (rfl)

@[simp]
theorem extendPseudofunctor_map_toFunctor {A B : LocallyDiscrete (D × D)} (f : A ⟶ B) :
    (extendPseudofunctor.map f).toFunctor = extendFunctor f.as.1 f.as.2 := (rfl)

/-- The unit comparison of `extendPseudofunctor` is `(extendFunctorIdIso _ _).symm`. -/
@[simp]
theorem extendPseudofunctor_mapId (A : LocallyDiscrete (D × D)) :
    extendPseudofunctor.mapId A =
      Cat.Hom.isoMk (extendFunctorIdIso A.as.1 A.as.2).symm := (rfl)

/-- The composition comparison of `extendPseudofunctor` is `extendFunctorCompIso`. -/
@[simp]
theorem extendPseudofunctor_mapComp {A B C : LocallyDiscrete (D × D)}
    (f : A ⟶ B) (g : B ⟶ C) :
    extendPseudofunctor.mapComp f g =
      Cat.Hom.isoMk (extendFunctorCompIso f.as g.as (f.as ≫ g.as) rfl) := (rfl)

/-- Component of the flexible composition comparison of `extendPseudofunctor`. -/
@[simp]
theorem extendPseudofunctor_mapComp'_hom_toNatTrans_app {A B C : LocallyDiscrete (D × D)}
    (f : A ⟶ B) (g : B ⟶ C) (fg : A ⟶ C) (h : f ≫ g = fg)
    (m : LooseHom A.as.1 A.as.2) :
    (extendPseudofunctor.mapComp' f g fg h).hom.toNatTrans.app m =
      (extendFunctorCompIso f.as g.as fg.as (by cases h; rfl)).hom.app m := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `mkCatPseudofunctor` stores this component; `Cat` wrappers and `LocallyDiscrete.as` reduce.
  rfl

/-- Component of the inverse flexible composition comparison of `extendPseudofunctor`. -/
@[simp]
theorem extendPseudofunctor_mapComp'_inv_toNatTrans_app {A B C : LocallyDiscrete (D × D)}
    (f : A ⟶ B) (g : B ⟶ C) (fg : A ⟶ C) (h : f ≫ g = fg)
    (m : LooseHom A.as.1 A.as.2) :
    (extendPseudofunctor.mapComp' f g fg h).inv.toNatTrans.app m =
      (extendFunctorCompIso f.as g.as fg.as (by cases h; rfl)).inv.app m := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `mkCatPseudofunctor` stores this component; `Cat` wrappers and `LocallyDiscrete.as` reduce.
  rfl

end Pseudofunctors

section FiberEquivalence

open CategoryTheory.Pseudofunctor.StrongTrans

variable {D : Type u} [Category.{v} D]
  [PseudoDoubleCategory.{u, v, max u w, max v x} D] [IsEquipment D]

/-- The strong transformation identifying `restrictPseudofunctor` with the pseudofunctor of
the restriction cleavage `srcTgtCleavage`. Its component at `(a, b)` is `looseHomToFiber a b`. -/
-- Exposed so its component and naturality lemmas elaborate with concrete endpoint types.
@[expose]
noncomputable def restrictPseudofunctorToCleavage :
    restrictPseudofunctor (D := D) ⟶ srcTgtCleavage.pseudofunctor where
  app A := (looseHomToFiber A.as.unop.1 A.as.unop.2).toCatHom
  naturality f := Cat.Hom.isoMk (restrictFunctorCompLooseHomToFiberIso f.as.unop)
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete
      (restrictPseudofunctor (D := D)) srcTgtCleavage.pseudofunctor
      (fun A ↦ (looseHomToFiber A.as.unop.1 A.as.unop.2).toCatHom)
      (fun f ↦ Cat.Hom.isoMk (restrictFunctorCompLooseHomToFiberIso f.as.unop)) η
  naturality_id A := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (n : LooseHom A.as.unop.1 A.as.unop.2) ↦ ?_))
    rcases A with ⟨⟨⟨a, b⟩⟩⟩
    -- Componentwise, `Cat` whiskerings and unitors reduce to images, components, and identities.
    change (restrictFunctorCompLooseHomToFiberIso (𝟙 (a, b))).hom.app n ≫
        (srcTgtCleavage.pullbackId (a, b)).hom.app ((looseHomToFiber a b).obj n) =
      (looseHomToFiber a b).map ((restrictFunctorIdIso a b).hom.app n) ≫ 𝟙 _ ≫ 𝟙 _
    simp only [restrictFunctorCompLooseHomToFiberIso_hom_app, Category.comp_id]
    -- Split pair endpoints make the object equality reflexive.
    erw [eqToHom_refl, Category.id_comp]
    exact congrArg Iso.hom (srcTgtCleavage_pullbackId_app (a, b) n)
  naturality_comp {A B C} f g := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (n : LooseHom A.as.unop.1 A.as.unop.2) ↦ ?_))
    rcases A with ⟨⟨⟨a, b⟩⟩⟩
    rcases B with ⟨⟨⟨c, d⟩⟩⟩
    rcases C with ⟨⟨⟨e, z⟩⟩⟩
    rcases f with ⟨⟨f₁, f₂⟩⟩
    rcases g with ⟨⟨g₁, g₂⟩⟩
    -- Componentwise, `Cat` whiskerings and associators reduce to images, components, and
    -- identities.
    change (restrictFunctorCompLooseHomToFiberIso ((g₁, g₂) ≫ (f₁, f₂))).hom.app n ≫
        (srcTgtCleavage.pullbackComp' (g₁, g₂) (f₁, f₂) ((g₁, g₂) ≫ (f₁, f₂)) rfl).hom.app
          ((looseHomToFiber a b).obj n) =
      (looseHomToFiber e z).map
          ((restrictFunctorCompIso (g₁, g₂) (f₁, f₂) ((g₁, g₂) ≫ (f₁, f₂)) rfl).hom.app n) ≫
        𝟙 _ ≫
        (restrictFunctorCompLooseHomToFiberIso (g₁, g₂)).hom.app
          ((restrictFunctor f₁ f₂).obj n) ≫
        𝟙 _ ≫
        (srcTgtCleavage.pullback (g₁, g₂)).map
          ((restrictFunctorCompLooseHomToFiberIso (f₁, f₂)).hom.app n) ≫
        𝟙 _
    simp only [restrictFunctorCompLooseHomToFiberIso_hom_app, Category.id_comp, Category.comp_id]
    -- Split pair endpoints make all three `eqToHom` object equalities reflexive.
    erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Functor.map_id,
      Category.id_comp, Category.comp_id, Category.comp_id]
    exact congrArg Iso.hom (srcTgtCleavage_pullbackComp'_app (g₁, g₂) (f₁, f₂)
      ((g₁, g₂) ≫ (f₁, f₂)) rfl n)

@[simp]
theorem restrictPseudofunctorToCleavage_app (A : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctorToCleavage (D := D)).app A =
      (looseHomToFiber A.as.unop.1 A.as.unop.2).toCatHom := (rfl)

@[simp]
theorem restrictPseudofunctorToCleavage_naturality {A B : LocallyDiscrete (D × D)ᵒᵖ} (f : A ⟶ B) :
    (restrictPseudofunctorToCleavage (D := D)).naturality f =
      Cat.Hom.isoMk (restrictFunctorCompLooseHomToFiberIso f.as.unop) := (rfl)

/-- Every component of `restrictPseudofunctorToCleavage` is an equivalence of categories. -/
instance isEquivalence_restrictPseudofunctorToCleavage_app (A : LocallyDiscrete (D × D)ᵒᵖ) :
    ((restrictPseudofunctorToCleavage (D := D)).app A).toFunctor.IsEquivalence := by
  rw [restrictPseudofunctorToCleavage_app, Functor.toCatHom_toFunctor, ← fiberEquivLooseHom_inverse]
  exact (fiberEquivLooseHom A.as.unop.1 A.as.unop.2).isEquivalence_inverse

/-- `restrictPseudofunctor` is equivalent to the pseudofunctor of the restriction cleavage
`srcTgtCleavage`. -/
noncomputable def restrictPseudofunctorEquivCleavage :
    Bicategory.Equivalence (restrictPseudofunctor (D := D)) srcTgtCleavage.pseudofunctor :=
  (restrictPseudofunctorToCleavage (D := D)).equivalenceOfIsEquivalence

@[simp]
theorem restrictPseudofunctorEquivCleavage_hom :
    (restrictPseudofunctorEquivCleavage (D := D)).hom = restrictPseudofunctorToCleavage := (rfl)

/-- The strong transformation identifying `extendPseudofunctor` with the pseudofunctor of
the extension cocleavage `srcTgtCocleavage`. Its component at `(a, b)` is `looseHomToFiber a b`. -/
-- Exposed so its component and naturality lemmas elaborate with concrete endpoint types.
@[expose]
noncomputable def extendPseudofunctorToCocleavage :
    extendPseudofunctor (D := D) ⟶ srcTgtCocleavage.pseudofunctor where
  app A := (looseHomToFiber A.as.1 A.as.2).toCatHom
  naturality f := Cat.Hom.isoMk (extendFunctorCompLooseHomToFiberIso f.as)
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete
      (extendPseudofunctor (D := D)) srcTgtCocleavage.pseudofunctor
      (fun A ↦ (looseHomToFiber A.as.1 A.as.2).toCatHom)
      (fun f ↦ Cat.Hom.isoMk (extendFunctorCompLooseHomToFiberIso f.as)) η
  naturality_id A := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (m : LooseHom A.as.1 A.as.2) ↦ ?_))
    rcases A with ⟨⟨a, b⟩⟩
    -- Componentwise, `Cat` whiskerings and unitors reduce to images, components, and identities.
    change (extendFunctorCompLooseHomToFiberIso (𝟙 (a, b))).hom.app m ≫
        (srcTgtCocleavage.pushforwardId (a, b)).hom.app ((looseHomToFiber a b).obj m) =
      (looseHomToFiber a b).map ((extendFunctorIdIso a b).inv.app m) ≫ 𝟙 _ ≫ 𝟙 _
    simp only [extendFunctorCompLooseHomToFiberIso_hom_app, Category.comp_id]
    -- Split pair endpoints make the object equality reflexive.
    erw [eqToHom_refl, Category.id_comp]
    exact congrArg Iso.hom (srcTgtCocleavage_pushforwardId_app (a, b) m)
  naturality_comp {A B C} f g := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (m : LooseHom A.as.1 A.as.2) ↦ ?_))
    rcases A with ⟨⟨a, b⟩⟩
    rcases B with ⟨⟨c, d⟩⟩
    rcases C with ⟨⟨e, z⟩⟩
    rcases f with ⟨⟨f₁, f₂⟩⟩
    rcases g with ⟨⟨g₁, g₂⟩⟩
    -- Componentwise, `Cat` whiskerings and associators reduce to images, components, and
    -- identities.
    change (extendFunctorCompLooseHomToFiberIso ((f₁, f₂) ≫ (g₁, g₂))).hom.app m ≫
        (srcTgtCocleavage.pushforwardComp' (f₁, f₂) (g₁, g₂) ((f₁, f₂) ≫ (g₁, g₂)) rfl).hom.app
          ((looseHomToFiber a b).obj m) =
      (looseHomToFiber e z).map
          ((extendFunctorCompIso (f₁, f₂) (g₁, g₂) ((f₁, f₂) ≫ (g₁, g₂)) rfl).hom.app m) ≫
        𝟙 _ ≫
        (extendFunctorCompLooseHomToFiberIso (g₁, g₂)).hom.app
          ((extendFunctor f₁ f₂).obj m) ≫
        𝟙 _ ≫
        (srcTgtCocleavage.pushforward (g₁, g₂)).map
          ((extendFunctorCompLooseHomToFiberIso (f₁, f₂)).hom.app m) ≫
        𝟙 _
    simp only [extendFunctorCompLooseHomToFiberIso_hom_app, Category.id_comp, Category.comp_id]
    -- Split pair endpoints make all three `eqToHom` object equalities reflexive.
    erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Functor.map_id,
      Category.id_comp, Category.comp_id, Category.comp_id]
    exact congrArg Iso.hom (srcTgtCocleavage_pushforwardComp'_app (f₁, f₂) (g₁, g₂)
      ((f₁, f₂) ≫ (g₁, g₂)) rfl m)

@[simp]
theorem extendPseudofunctorToCocleavage_app (A : LocallyDiscrete (D × D)) :
    (extendPseudofunctorToCocleavage (D := D)).app A =
      (looseHomToFiber A.as.1 A.as.2).toCatHom := (rfl)

@[simp]
theorem extendPseudofunctorToCocleavage_naturality {A B : LocallyDiscrete (D × D)} (f : A ⟶ B) :
    (extendPseudofunctorToCocleavage (D := D)).naturality f =
      Cat.Hom.isoMk (extendFunctorCompLooseHomToFiberIso f.as) := (rfl)

/-- Every component of `extendPseudofunctorToCocleavage` is an equivalence of categories. -/
instance isEquivalence_extendPseudofunctorToCocleavage_app (A : LocallyDiscrete (D × D)) :
    ((extendPseudofunctorToCocleavage (D := D)).app A).toFunctor.IsEquivalence := by
  rw [extendPseudofunctorToCocleavage_app, Functor.toCatHom_toFunctor, ← fiberEquivLooseHom_inverse]
  exact (fiberEquivLooseHom A.as.1 A.as.2).isEquivalence_inverse

/-- `extendPseudofunctor` is equivalent to the pseudofunctor of the extension cocleavage
`srcTgtCocleavage`. -/
noncomputable def extendPseudofunctorEquivCocleavage :
    Bicategory.Equivalence (extendPseudofunctor (D := D)) srcTgtCocleavage.pseudofunctor :=
  (extendPseudofunctorToCocleavage (D := D)).equivalenceOfIsEquivalence

@[simp]
theorem extendPseudofunctorEquivCocleavage_hom :
    (extendPseudofunctorEquivCocleavage (D := D)).hom = extendPseudofunctorToCocleavage := (rfl)

end FiberEquivalence

end TauCeti.IsEquipment
