/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Functional
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.FiniteProjective
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Finitely generated projective modules over a sheaf of rings form a prestack

Let `C` be a category with a Grothendieck topology `J`. A presheaf of commutative `R`-algebras on
`C` is a functor `P : C ⥤ (CommAlgCat R)ᵒᵖ`; its algebra at `X` is `(P.obj X).unop`. Restricting the
module pseudofunctor `TauCeti.CommAlgCat.moduleFamily R` along `P` gives the pseudofunctor
`P.op.toPseudofunctor.comp (moduleFamily R)` on `C`, whose fibre at `X` is the category of modules
over the algebra at `X`, with extension of scalars as pullback.

If the presheaf of sets underlying `P` is a sheaf, then the finitely generated projective modules in
this pseudofunctor form a prestack: morphisms between them satisfy descent
(`TauCeti.CommAlgCat.isPrestack_comp_fullsubcategory`). Unlike effective descent, this needs neither
flatness of the restriction maps of `P` nor any relation between the values of `P` on fibre products
and tensor products. The reason is that a morphism into a finitely generated projective module `N`
is determined by its coordinates with respect to a dual basis of `N`, which are sections of the
sheaf. Accordingly only the target has to be finitely generated and projective
(`TauCeti.CommAlgCat.bijective_toDescentData_map`).

## Main declarations

* `TauCeti.CommAlgCat.sectionsPresheaf P`: the presheaf of sets underlying `P`.
* `TauCeti.CommAlgCat.comp_moduleFamily_pullHom`: the pullbacks of morphisms in the pseudofunctor
  above, in terms of extension of scalars.
* `TauCeti.CommAlgCat.bijective_toDescentData_map`: descent of morphisms from a module to a finitely
  generated projective module along a family for which `P` satisfies the sheaf condition.
* `TauCeti.CommAlgCat.isPrestackFor_comp_fullsubcategory`,
  `TauCeti.CommAlgCat.isPrestack_comp_fullsubcategory`: any full subpseudofunctor consisting of
  finitely generated projective modules is a prestack.

## References

* [Stacks Project, Definition 026F](https://stacks.math.columbia.edu/tag/026F), for prestacks.
-/

public section

universe v' u' u

open CategoryTheory Opposite Bicategory ModuleCat
open Pseudofunctor.LocallyDiscreteOpToCat

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {C : Type u'} [Category.{v'} C] (P : C ⥤ (CommAlgCat.{u} R)ᵒᵖ)

-- The body is exposed so that the sections over `X` are seen to be the elements of `P.obj X`.
/-- The presheaf of sets underlying a functor `P : C ⥤ (CommAlgCat R)ᵒᵖ`, regarded as a presheaf of
`R`-algebras on `C`. -/
@[expose]
def sectionsPresheaf : Cᵒᵖ ⥤ Type u :=
  P.op ⋙ unopUnop (CommAlgCat.{u} R) ⋙ forget (CommAlgCat.{u} R)

@[simp]
lemma sectionsPresheaf_map_apply {X Y : C} (f : Y ⟶ X) (a : (P.obj X).unop) :
    (sectionsPresheaf P).map f.op a = (P.map f).unop.hom a :=
  rfl

/-- The composition isomorphisms of the restriction of `moduleFamily R` along `P` are
`ModuleCat.extendScalarsComp'` (hom part). -/
lemma comp_moduleFamily_mapComp'_hom_app {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (gf : Z ⟶ X)
    (h : f.op.toLoc ≫ g.op.toLoc = gf.op.toLoc) (N : ModuleCat.{u} (P.obj X).unop) :
    ((P.op.toPseudofunctor.comp (moduleFamily R)).mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
      h).hom.toNatTrans.app N =
      (extendScalarsComp' (P.map f).unop.hom.toRingHom (P.map g).unop.hom.toRingHom
        (P.map gf).unop.hom.toRingHom
        (by obtain rfl : g ≫ f = gf := congrArg (·.as.unop) h; rw [P.map_comp]; rfl)).hom.app N :=
  -- The arguments of `moduleFamily_mapComp'_hom_app` are given in the form in which they occur on
  -- the right-hand side; `P.op.toPseudofunctor.map f.op.toLoc` is `(P.map f).op.toLoc` by
  -- definition.
  (congrArg (fun e ↦ e.hom.toNatTrans.app N) (Pseudofunctor.comp_mapComp'_eq_mapComp'
    P.op.toPseudofunctor (moduleFamily R) f.op.toLoc g.op.toLoc gf.op.toLoc h)).trans
    (moduleFamily_mapComp'_hom_app (P.map f).op.toLoc (P.map g).op.toLoc (P.map gf).op.toLoc _ N)

/-- The composition isomorphisms of the restriction of `moduleFamily R` along `P` are
`ModuleCat.extendScalarsComp'` (inv part). -/
lemma comp_moduleFamily_mapComp'_inv_app {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (gf : Z ⟶ X)
    (h : f.op.toLoc ≫ g.op.toLoc = gf.op.toLoc) (N : ModuleCat.{u} (P.obj X).unop) :
    ((P.op.toPseudofunctor.comp (moduleFamily R)).mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
      h).inv.toNatTrans.app N =
      (extendScalarsComp' (P.map f).unop.hom.toRingHom (P.map g).unop.hom.toRingHom
        (P.map gf).unop.hom.toRingHom
        (by obtain rfl : g ≫ f = gf := congrArg (·.as.unop) h; rw [P.map_comp]; rfl)).inv.app N :=
  -- The arguments of `moduleFamily_mapComp'_inv_app` are given in the form in which they occur on
  -- the right-hand side; `P.op.toPseudofunctor.map f.op.toLoc` is `(P.map f).op.toLoc` by
  -- definition.
  (congrArg (fun e ↦ e.inv.toNatTrans.app N) (Pseudofunctor.comp_mapComp'_eq_mapComp'
    P.op.toPseudofunctor (moduleFamily R) f.op.toLoc g.op.toLoc gf.op.toLoc h)).trans
    (moduleFamily_mapComp'_inv_app (P.map f).op.toLoc (P.map g).op.toLoc (P.map gf).op.toLoc _ N)

/-- **Pullback of morphisms for the restriction of `moduleFamily R` along `P`.** The pullback along
`g : Y' ⟶ Y` of a morphism between extensions of scalars is its extension of scalars, conjugated by
the composition isomorphisms `ModuleCat.extendScalarsComp'`. -/
lemma comp_moduleFamily_pullHom {X₁ X₂ Y Y' : C}
    {M : ModuleCat.{u} (P.obj X₁).unop} {N : ModuleCat.{u} (P.obj X₂).unop}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (extendScalars (P.map f₁).unop.hom.toRingHom).obj M ⟶
      (extendScalars (P.map f₂).unop.hom.toRingHom).obj N)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    pullHom (F := P.op.toPseudofunctor.comp (moduleFamily R)) (M₁ := M) (M₂ := N)
      φ g gf₁ gf₂ h₁ h₂ =
      (extendScalarsComp' (P.map f₁).unop.hom.toRingHom (P.map g).unop.hom.toRingHom
        (P.map gf₁).unop.hom.toRingHom (by subst h₁; rw [P.map_comp]; rfl)).hom.app M ≫
      (extendScalars (P.map g).unop.hom.toRingHom).map φ ≫
      (extendScalarsComp' (P.map f₂).unop.hom.toRingHom (P.map g).unop.hom.toRingHom
        (P.map gf₂).unop.hom.toRingHom (by subst h₂; rw [P.map_comp]; rfl)).inv.app N := by
  unfold pullHom
  rw [comp_moduleFamily_mapComp'_hom_app, comp_moduleFamily_mapComp'_inv_app]
  -- The pullback functor along `g` is extension of scalars along `P.map g` by definition.
  rfl

/-- The coordinates of the pullback of a morphism along `g : Y' ⟶ Y` are the images of its
coordinates under the ring map `P.map g`. -/
lemma extendScalarsFunctional_pullHom {X₁ X₂ Y Y' : C}
    {M : ModuleCat.{u} (P.obj X₁).unop} {N : ModuleCat.{u} (P.obj X₂).unop}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (extendScalars (P.map f₁).unop.hom.toRingHom).obj M ⟶
      (extendScalars (P.map f₂).unop.hom.toRingHom).obj N)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂)
    (ε : N →ₗ[(P.obj X₂).unop] (P.obj X₂).unop) (m : M) :
    extendScalarsFunctional (P.map gf₂).unop.hom.toRingHom ε (ModuleCat.Hom.hom
      (pullHom (F := P.op.toPseudofunctor.comp (moduleFamily R)) (M₁ := M) (M₂ := N)
        φ g gf₁ gf₂ h₁ h₂) (ExtendScalars.oneTmul (P.map gf₁).unop.hom.toRingHom M m)) =
      (P.map g).unop.hom (extendScalarsFunctional (P.map f₂).unop.hom.toRingHom ε
        (φ.hom (ExtendScalars.oneTmul (P.map f₁).unop.hom.toRingHom M m))) := by
  rw [comp_moduleFamily_pullHom]
  exact extendScalarsFunctional_conj_extendScalarsComp' _ _ _ _ _ _ _ φ ε m

/-- **Descent of morphisms into a finitely generated projective module.** Let `f i : X i ⟶ S` be a
family for which the presheaf of sets underlying `P` satisfies the sheaf condition. If `N` is a
finitely generated projective module over the algebra at `S`, then for every module `M` over that
algebra, morphisms `M ⟶ N` are the same as morphisms between the canonical descent data of `M` and
`N`. -/
theorem bijective_toDescentData_map {ι : Type*} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)
    (hf : (Presieve.ofArrows X f).IsSheafFor (sectionsPresheaf P))
    (M N : ModuleCat.{u} (P.obj S).unop) [Module.Finite (P.obj S).unop N]
    [Module.Projective (P.obj S).unop N] :
    Function.Bijective (((P.op.toPseudofunctor.comp (moduleFamily R)).toDescentData f).map
      (X := M) (Y := N)) := by
  rw [Presieve.isSheafFor_ofArrows_iff_bijective_toCompatible] at hf
  rw [Function.bijective_iff_existsUnique]
  intro g
  -- The coordinates of the `g i` agree on overlaps, because the `g i` do.
  have hg (ε : N →ₗ[(P.obj S).unop] (P.obj S).unop) (m : M) :
      Presieve.Arrows.Compatible (sectionsPresheaf P) f fun i ↦
        extendScalarsFunctional (P.map (f i)).unop.hom.toRingHom ε (ModuleCat.Hom.hom (g.hom i)
            (ExtendScalars.oneTmul (P.map (f i)).unop.hom.toRingHom M m)) := by
    intro i i' Z q q' hq
    rw [sectionsPresheaf_map_apply, sectionsPresheaf_map_apply]
    have h := Pseudofunctor.DescentData.pullHom_hom_eq_pullHom_hom g (q ≫ f i) q q' rfl hq.symm
    refine (extendScalarsFunctional_pullHom P (M := M) (N := N) (g.hom i) q (q ≫ f i) (q ≫ f i)
      rfl rfl ε m).symm.trans (.trans ?_ (extendScalarsFunctional_pullHom P (M := M) (N := N)
        (g.hom i') q' (q ≫ f i) (q ≫ f i) hq.symm hq.symm ε m))
    exact congrArg (fun k ↦ extendScalarsFunctional (N := N) (P.map (q ≫ f i)).unop.hom.toRingHom ε
      (ModuleCat.Hom.hom k
        (ExtendScalars.oneTmul (P.map (q ≫ f i)).unop.hom.toRingHom M m))) h
  -- The restriction map of `sectionsPresheaf P` along `f i` is the ring map of `P.map (f i)`
  -- (`sectionsPresheaf_map_apply`), and the component at `i` of the morphism of descent data
  -- induced by `φ` is the extension of scalars of `φ` along it (`moduleFamily_map`). Both hold by
  -- definition, and are used in this form below.
  obtain ⟨φ, hφ, hu⟩ := ModuleCat.existsUnique_extendScalars_map_eq (M := M) (N := N)
    (fun i ↦ (P.map (f i)).unop.hom.toRingHom)
    {x | Presieve.Arrows.Compatible (sectionsPresheaf P) f x}
    ⟨fun a _ ↦ (Presieve.Arrows.toCompatible (sectionsPresheaf P) f a).property,
      fun a _ b _ h ↦ hf.1 (Subtype.ext h), fun x hx ↦ (hf.2 ⟨x, hx⟩).imp fun a ha ↦
        ⟨Set.mem_univ _, congrArg Subtype.val ha⟩⟩ (fun i ↦ g.hom i) hg
  exact ⟨φ, Pseudofunctor.DescentData.Hom.ext (funext hφ), fun ψ hψ ↦
    hu ψ fun i ↦ congrArg (fun d ↦ d.hom i) hψ⟩

section FullSubcategory

variable (Q : (moduleFamily.{u} R).ObjectProperty) [Q.IsClosedUnderMapObj]
  (hQ : ∀ S, Q.prop S ≤ (finiteProjective R).prop S)

include hQ

open Pseudofunctor in
/-- Let `Q` be a property of modules which is stable under extension of scalars and implies that the
module is finitely generated and projective. The modules with this property satisfy descent of
morphisms along every presieve for which the presheaf of sets underlying `P` satisfies the sheaf
condition. -/
theorem isPrestackFor_comp_fullsubcategory {S : C} {T : Presieve S}
    (hT : T.IsSheafFor (sectionsPresheaf P)) :
    (P.op.toPseudofunctor.comp Q.fullsubcategory).IsPrestackFor T := by
  obtain ⟨ι, X, f, rfl⟩ := T.exists_eq_ofArrows
  rw [isPrestackFor_ofArrows_iff, Functor.FullyFaithful.nonempty_iff_map_bijective]
  intro M N
  have key (M N : ModuleCat.{u} (P.obj S).unop)
      (hN : Module.Finite (P.obj S).unop N ∧ Module.Projective (P.obj S).unop N) :=
    have ⟨_, _⟩ := hN
    bijective_toDescentData_map P f hT M N
  -- Compare with all modules, along the inclusion of the modules with the property `Q`.
  let η := P.op.toPseudofunctor.whiskerLeft (ObjectProperty.ι Q)
  refine (StrongTrans.bijective_toDescentData_map_iff η f
    (fun U ↦ (Q.prop _).fullyFaithfulι) M N).2 ?_
  -- The images of `M` and `N` under `η` are the underlying modules, by definition.
  generalize hM : (η.app _).toFunctor.obj M = M'
  generalize hN : (η.app _).toFunctor.obj N = N'
  obtain rfl : M.obj = M' := hM
  obtain rfl : N.obj = N' := hN
  exact key M.obj N.obj (finiteProjective_prop_iff.1 (hQ _ _ N.property))

/-- **Finitely generated projective modules over a sheaf of rings form a prestack.** Let
`P : C ⥤ (CommAlgCat R)ᵒᵖ` be a presheaf of `R`-algebras on a site whose underlying presheaf of sets
is a sheaf, and let `Q` be a property of modules which is stable under extension of scalars and
implies that the module is finitely generated and projective. Then the pseudofunctor of modules over
`P` with the property `Q` is a prestack. -/
theorem isPrestack_comp_fullsubcategory {J : GrothendieckTopology C}
    (hJ : Presieve.IsSheaf J (sectionsPresheaf P)) :
    (P.op.toPseudofunctor.comp Q.fullsubcategory).IsPrestack J :=
  .of_isPrestackFor fun _ T hT ↦ isPrestackFor_comp_fullsubcategory P Q hQ (hJ T hT)

end FullSubcategory

end TauCeti.CommAlgCat
