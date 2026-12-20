/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fiber
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Functor
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor

/-!
# Restriction as a pseudofunctor

Restriction along pairs of tight arrows forms a contravariant pseudofunctor with values
in the globular hom-categories. Its comparison isomorphisms are the canonical comparisons
between composite and iterated restrictions. Their coherence follows from the cleavage of
the source–target fibration, using the equivalence between its fibers and globular
hom-categories.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti.IsEquipment

open CategoryTheory PseudoDoubleCategoryStruct Opposite LooseArrow
open scoped CategoryTheory.Bicategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
  [IsEquipment D]

/-- Restriction along a composite pair of tight arrows is naturally isomorphic to
iterated restriction, with the composite pair supplied explicitly. -/
noncomputable def restrictFunctorCompIso {A B C : D × D} (f : A ⟶ B) (g : B ⟶ C)
    (fg : A ⟶ C) (h : f ≫ g = fg) :
    restrictFunctor fg.1 fg.2 ≅ restrictFunctor g.1 g.2 ⋙ restrictFunctor f.1 f.2 := by
  subst fg
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases C with ⟨e, z⟩
  rcases f with ⟨f, f'⟩
  rcases g with ⟨g, g'⟩
  -- Product arrows now compute componentwise, including the functor endpoints.
  simp only [prod_comp]
  exact NatIso.ofComponents (fun n ↦ (restrictCompIso f g n f' g').toIso)
    (by
      intro n n' α
      -- The component endpoints are restriction functor objects; reduce them before
      -- rewriting the hom-category compositions as globular compositions.
      erw [GlobularIso.toIso_hom, GlobularIso.toIso_hom, Functor.comp_map,
        restrictFunctor_map, restrictFunctor_map, restrictFunctor_map,
        LooseHom.comp_def, LooseHom.comp_def]
      erw [← Globular.comp_def, ← Globular.comp_def]
      exact restrictCompIso_naturality f g f' g' α)

theorem restrictFunctorCompIso_hom_app {A B C : D × D} (f : A ⟶ B) (g : B ⟶ C)
    (n : LooseHom C.1 C.2) :
    (restrictFunctorCompIso f g (f ≫ g) rfl).hom.app n =
      (restrictCompIso f.1 g.1 n f.2 g.2).hom := by
  erw [restrictFunctorCompIso, NatIso.ofComponents_hom_app _ _, GlobularIso.toIso_hom]

theorem restrictFunctorCompIso_inv_app {A B C : D × D} (f : A ⟶ B) (g : B ⟶ C)
    (n : LooseHom C.1 C.2) :
    (restrictFunctorCompIso f g (f ≫ g) rfl).inv.app n =
      (restrictCompIso f.1 g.1 n f.2 g.2).inv := by
  erw [restrictFunctorCompIso, NatIso.ofComponents_inv_app _ _, GlobularIso.toIso_inv]

/-- Under the fiber equivalence, the restriction composition comparison is the
composition comparison of the source–target cleavage. -/
@[simp]
theorem srcTgtCleavage_pullbackComp'_app {A B C : D × D} (f : A ⟶ B) (g : B ⟶ C)
    (fg : A ⟶ C) (h : f ≫ g = fg) (n : LooseHom C.1 C.2) :
    (srcTgtCleavage.pullbackComp' f g fg h).app ((looseHomToFiber C.1 C.2).obj n) =
      (looseHomToFiber A.1 A.2).mapIso ((restrictFunctorCompIso f g fg h).app n) := by
  subst fg
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases C with ⟨e, z⟩
  rcases f with ⟨f, f'⟩
  rcases g with ⟨g, g'⟩
  apply Iso.ext
  rw [Iso.app_hom, Functor.mapIso_hom, Iso.app_hom, restrictFunctorCompIso_hom_app]
  have h := congrArg Iso.hom (srcTgtCleavage_pullbackComp_app f g n f' g')
  simp only [Iso.app_hom, Functor.mapIso_hom, GlobularIso.toIso_hom,
    Functor.Cleavage.pullbackComp] at h
  -- The product-arrow constructor and its pair representation reduce to the same arrows.
  convert h using 1
  rfl

/-- The identity comparison of the source–target cleavage is the identity
comparison for restriction on globular hom-categories. -/
@[simp]
theorem srcTgtCleavage_pullbackId_app (A : D × D) (n : LooseHom A.1 A.2) :
    (srcTgtCleavage.pullbackId A).app ((looseHomToFiber A.1 A.2).obj n) =
      (looseHomToFiber A.1 A.2).mapIso ((restrictFunctorIdIso A.1 A.2).app n) := by
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  rw [Iso.app_hom, Functor.Cleavage.fiberInclusion_map_pullbackId_hom_app,
    Functor.mapIso_hom, Iso.app_hom, restrictFunctorIdIso_hom_app]
  rfl

/-- Pullback along a pair takes a loose arrow in its fiber to its restriction. -/
theorem srcTgtCleavage_pullback_restrictFunctor_obj {A B : D × D} (f : A ⟶ B)
    (n : LooseHom B.1 B.2) :
    (srcTgtCleavage.pullback f).obj ((looseHomToFiber B.1 B.2).obj n) =
      (looseHomToFiber A.1 A.2).obj ((restrictFunctor f.1 f.2).obj n) := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases f with ⟨f, g⟩
  rfl

/-- Pullback along a pair acts on the fiber images of globular morphisms by restriction. -/
theorem srcTgtCleavage_pullback_restrictFunctor_map {A B : D × D} (f : A ⟶ B)
    {m n : LooseHom B.1 B.2} (α : m ⟶ n) :
    (srcTgtCleavage.pullback f).map ((looseHomToFiber B.1 B.2).map α) =
      (looseHomToFiber A.1 A.2).map ((restrictFunctor f.1 f.2).map α) := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases f with ⟨f, g⟩
  rw [restrictFunctor_map]
  exact srcTgtCleavage_pullback_map f g α

/-- Associativity of restriction's composition comparisons at arbitrary composite frames. -/
theorem restrictFunctorCompIso_assoc {A B C E : D × D}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E) (fg : A ⟶ C) (gh : B ⟶ E) (fgh : A ⟶ E)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : f ≫ gh = fgh)
    (n : LooseHom E.1 E.2) :
    (restrictFunctorCompIso f gh fgh hfgh).hom.app n ≫
        (restrictFunctor f.1 f.2).map ((restrictFunctorCompIso g h gh hgh).hom.app n) =
      (restrictFunctorCompIso fg h fgh (by rw [← hfgh, ← hgh, ← hfg, Category.assoc])).hom.app n ≫
        (restrictFunctorCompIso f g fg hfg).hom.app ((restrictFunctor h.1 h.2).obj n) := by
  -- Splitting the endpoint pairs lets the chosen fiber objects compute to restrictions.
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases C with ⟨e, z⟩
  rcases E with ⟨i, j⟩
  apply (fiberEquivLooseHom a b).inverse.map_injective
  have hc := srcTgtCleavage.pullbackComp'_hom_app_map_pullbackComp'_hom_app
    f g h fg gh fgh hfg hgh hfgh ((looseHomToFiber i j).obj n)
  simp only [← Iso.app_hom] at hc
  erw [srcTgtCleavage_pullbackComp'_app, srcTgtCleavage_pullbackComp'_app,
    srcTgtCleavage_pullbackComp'_app, srcTgtCleavage_pullbackComp'_app] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom] at hc
  erw [srcTgtCleavage_pullback_restrictFunctor_map] at hc
  erw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_comp]
  exact hc

/-- Restriction's composition comparison followed by the inner identity comparison is
an identity morphism. -/
theorem restrictFunctorCompIso_comp_id {A B : D × D} (f : A ⟶ B)
    (n : LooseHom B.1 B.2) :
    (restrictFunctorCompIso f (𝟙 B) f (Category.comp_id f)).hom.app n ≫
        (restrictFunctor f.1 f.2).map ((restrictFunctorIdIso B.1 B.2).hom.app n) = 𝟙 _ := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  apply (fiberEquivLooseHom a b).inverse.map_injective
  have hc := srcTgtCleavage.pullbackComp'_hom_app_map_pullbackId_hom_app
    f (Category.comp_id f) ((looseHomToFiber c d).obj n)
  simp only [← Iso.app_hom] at hc
  -- The fiber comparison has definitionally equal endpoints after splitting the pairs.
  erw [srcTgtCleavage_pullbackComp'_app, srcTgtCleavage_pullbackId_app] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom] at hc
  erw [srcTgtCleavage_pullback_restrictFunctor_map] at hc
  erw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_id]
  exact hc

/-- Restriction's composition comparison followed by the outer identity comparison is
an identity morphism. -/
theorem restrictFunctorCompIso_id_comp {A B : D × D} (f : A ⟶ B)
    (n : LooseHom B.1 B.2) :
    (restrictFunctorCompIso (𝟙 A) f f (Category.id_comp f)).hom.app n ≫
        (restrictFunctorIdIso A.1 A.2).hom.app ((restrictFunctor f.1 f.2).obj n) = 𝟙 _ := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  apply (fiberEquivLooseHom a b).inverse.map_injective
  have hc := srcTgtCleavage.pullbackComp'_hom_app_pullbackId_hom_app
    f (Category.id_comp f) ((looseHomToFiber c d).obj n)
  simp only [← Iso.app_hom] at hc
  erw [srcTgtCleavage_pullbackComp'_app, srcTgtCleavage_pullbackId_app] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom] at hc
  erw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_id]
  exact hc

/-- The contravariant pseudofunctor of restriction on globular hom-categories. It sends
`(a, b)` to `LooseHom a b` and a reversed pair of tight arrows to restriction. -/
-- Expose the object and arrow maps so the dependent comparison formulas have concrete
-- globular hom-categories as endpoints.
@[expose]
noncomputable def restrictPseudofunctor :
    LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun A ↦ Cat.of (LooseHom A.unop.1 A.unop.2))
    (fun f ↦ restrictFunctor f.unop.1 f.unop.2)
    (fun A ↦ restrictFunctorIdIso A.unop.1 A.unop.2)
    (fun f g fg h ↦ restrictFunctorCompIso g.unop f.unop fg.unop
      (by rw [← h]; rfl))
    (fun f g h fg gh fgh hfg hgh hfgh n ↦ by
      exact restrictFunctorCompIso_assoc h.unop g.unop f.unop gh.unop fg.unop fgh.unop
        (by rw [← hgh]; rfl) (by rw [← hfg]; rfl) (by rw [← hfgh]; rfl) n)
    (fun f n ↦ restrictFunctorCompIso_comp_id f.unop n)
    (fun f n ↦ restrictFunctorCompIso_id_comp f.unop n)

@[simp]
theorem restrictPseudofunctor_obj (A : LocallyDiscrete (D × D)ᵒᵖ) :
    restrictPseudofunctor.obj A = Cat.of (LooseHom A.as.unop.1 A.as.unop.2) := by
  rfl

@[simp]
theorem restrictPseudofunctor_map_toFunctor {A B : LocallyDiscrete (D × D)ᵒᵖ}
    (f : A ⟶ B) :
    (restrictPseudofunctor.map f).toFunctor = restrictFunctor f.as.unop.1 f.as.unop.2 := by
  rfl

/-- The unit comparison is the canonical restriction-to-identity comparison. -/
@[simp]
theorem restrictPseudofunctor_mapId (A : LocallyDiscrete (D × D)ᵒᵖ) :
    restrictPseudofunctor.mapId A =
      Cat.Hom.isoMk (restrictFunctorIdIso A.as.unop.1 A.as.unop.2) := by
  rfl

/-- The composition comparison is the canonical composite-restriction comparison. -/
@[simp]
theorem restrictPseudofunctor_mapComp {A B C : LocallyDiscrete (D × D)ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C) :
    restrictPseudofunctor.mapComp f g =
      Cat.Hom.isoMk (restrictFunctorCompIso g.as.unop f.as.unop (f.as ≫ g.as).unop rfl) := by
  rfl

end TauCeti.IsEquipment
