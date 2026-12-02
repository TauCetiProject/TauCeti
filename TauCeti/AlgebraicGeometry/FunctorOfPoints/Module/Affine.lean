/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Basic

/-!
# Modules over a corepresentable functor

For a commutative `R`-algebra `B`, modules over the corepresentable functor
`h_B = yoneda.obj (op B)` on the algebraic affine site are the same as `B`-modules
(Strickland, Formal schemes and formal groups, Proposition 2.47). A point of `h_B` at `A` is an
algebra map `x : B → A`; the module attached to a `B`-module `N` has value `A ⊗_{B,x} N` at `x`
(`TauCeti.FunctorOfPoints.Module.ofModuleCat`), and a module over `h_B` is recovered from its
value at the universal point `𝟙 B` through its base change isomorphisms.

## Main definitions

* `TauCeti.FunctorOfPoints.moduleCorepresentableEquiv B : Module (yoneda.obj (op B)) ≌
  ModuleCat B`: evaluation at the universal point `𝟙 B`, with inverse `N ↦ (x ↦ A ⊗_{B,x} N)`.
* `TauCeti.FunctorOfPoints.moduleCorepresentablePullbackIso g`: for `g : B ⟶ B'`, the
  equivalence turns pullback along `h_{B'} → h_B` into extension of scalars along `g`.

## Implementation notes

The base change isomorphisms of `ofModuleCat N` are the inverses of Mathlib's composition
isomorphisms of extension of scalars, in Tau Ceti's form `ModuleCat.extendScalarsComp'`. The
point `F.map φ x` has underlying algebra map `x ≫ φ` definitionally, and `x` is definitionally the
image of the universal point under `x`, which lets the unit isomorphism be the inverse of the base
change isomorphism of a module from the universal point.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] (B : CommAlgCat.{u} R)

namespace Module

/-- The module over `h_B` attached to a `B`-module `N`: at a point `x : B → A` it is
`A ⊗_{B,x} N`. -/
@[simps]
noncomputable def ofModuleCat (N : ModuleCat.{u} B) : Module (yoneda.obj (op B)) where
  obj x := (ModuleCat.extendScalars (x.unop.hom : B →+* _)).obj N
  baseChange {A A'} φ x := ((ModuleCat.extendScalarsComp' (x.unop.hom : B →+* A)
    (φ.hom : A →+* A') (((yoneda.obj (op B)).map φ.op.op x).unop.hom : B →+* A') rfl).app N).symm
  baseChange_id {A} x :=
    ModuleCat.extendScalarsComp'_inv_app_id (x.unop.hom : B →+* A) ((𝟙 A : A ⟶ A).hom : A →+* A)
      _ rfl rfl N
  baseChange_comp {A A' A''} φ ψ x :=
    ModuleCat.extendScalarsComp'_inv_app_assoc (x.unop.hom : B →+* A) (φ.hom : A →+* A')
      (ψ.hom : A' →+* A'') _ ((φ ≫ ψ).hom : A →+* A'') _ _ rfl rfl rfl rfl N

/-- The functor sending a `B`-module `N` to the module `x ↦ A ⊗_{B,x} N` over `h_B`. -/
@[simps]
noncomputable def ofModuleCatFunctor : ModuleCat.{u} B ⥤ Module (yoneda.obj (op B)) where
  obj := ofModuleCat B
  map {N N'} g := ⟨fun {A} x ↦ (ModuleCat.extendScalars (x.unop.hom : B →+* A)).map g,
    fun φ x ↦ (ModuleCat.extendScalarsComp' _ _ _ rfl).inv.naturality g⟩

/-- Evaluation of a module over `h_B` at the universal point `𝟙 B`. -/
@[simps]
def evalUniversal : Module (yoneda.obj (op B)) ⥤ ModuleCat.{u} B where
  obj M := M.obj (𝟙 (op B))
  map f := f.app (𝟙 (op B))

end Module

open TauCeti.FunctorOfPoints.Module in
/-- Modules over the corepresentable functor `h_B` are `B`-modules: the equivalence is evaluation
at the universal point `𝟙 B`, with inverse `N ↦ (x ↦ A ⊗_{B,x} N)`. -/
noncomputable def moduleCorepresentableEquiv : Module (yoneda.obj (op B)) ≌ ModuleCat.{u} B :=
  CategoryTheory.Equivalence.mk (evalUniversal B) (ofModuleCatFunctor B)
    (NatIso.ofComponents (fun M ↦ isoMk (fun x ↦ (M.baseChange x.unop (𝟙 (op B))).symm)
      (fun {A A'} φ x ↦ by
        let g := x.unop
        let y := (yoneda.obj (op B)).map g.op.op (𝟙 (op B))
        change (ModuleCat.extendScalars (φ.hom : A →+* A')).map (M.baseChange g (𝟙 (op B))).inv ≫
            (ModuleCat.extendScalarsComp' (g.hom : B →+* A) (φ.hom : A →+* A')
              ((g ≫ φ).hom : B →+* A') rfl).inv.app (M.obj (𝟙 (op B))) =
          (M.baseChange φ y).hom ≫ (M.baseChange (g ≫ φ) (𝟙 (op B))).inv
        refine (Iso.eq_comp_inv _).2 ?_
        rw [M.baseChange_comp g φ (𝟙 (op B))]
        -- `erw` and an explicit term: the points `F.map φ (F.map g 1)` and `F.map (g ≫ φ) 1`
        -- agree only definitionally, so the goal is not type-correct for `simp` at reducible
        -- transparency.
        erw [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
        exact (congrArg (· ≫ _) ((ModuleCat.extendScalars _).map_id _)).trans
          ((Category.id_comp _).trans
            ((congrArg _ (eqToHom_refl _ rfl)).trans (Category.comp_id _)))))
      (fun {X Y} f ↦ by
        refine hom_ext fun x ↦ ?_
        change f.app ((yoneda.obj (op B)).map x.unop.op.op (𝟙 (op B))) ≫
            (Y.baseChange x.unop (𝟙 (op B))).inv =
          (X.baseChange x.unop (𝟙 (op B))).inv ≫ (ModuleCat.extendScalars _).map (f.app _)
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (f.naturality x.unop (𝟙 (op B))).symm))
    (NatIso.ofComponents (fun N ↦ (ModuleCat.extendScalarsId'
      (rfl : ((𝟙 B : B ⟶ B).hom : B →+* B) = RingHom.id B)).app N)
      (fun g ↦ (ModuleCat.extendScalarsId'
        (rfl : ((𝟙 B : B ⟶ B).hom : B →+* B) = RingHom.id B)).hom.naturality g))

@[simp]
lemma moduleCorepresentableEquiv_functor :
    (moduleCorepresentableEquiv B).functor = Module.evalUniversal B :=
  rfl

@[simp]
lemma moduleCorepresentableEquiv_inverse :
    (moduleCorepresentableEquiv B).inverse = Module.ofModuleCatFunctor B :=
  rfl

variable {B} in
open TauCeti.FunctorOfPoints.Module in
/-- `moduleCorepresentableEquiv` is compatible with pullback: for `g : B → B'`, pulling back along
`h_{B'} → h_B` corresponds to extension of scalars along `g`. -/
@[simps! hom_app inv_app]
noncomputable def moduleCorepresentablePullbackIso {B' : CommAlgCat.{u} R} (g : B ⟶ B') :
    pullback (yoneda.map g.op) ⋙ (moduleCorepresentableEquiv B').functor ≅
      (moduleCorepresentableEquiv B).functor ⋙ ModuleCat.extendScalars (g.hom : B →+* B') :=
  NatIso.ofComponents (fun M ↦ (M.baseChange g (𝟙 (op B))).symm)
    (fun {M M'} f ↦ by
      change f.app ((yoneda.obj (op B)).map g.op.op (𝟙 (op B))) ≫
          (M'.baseChange g (𝟙 (op B))).inv =
        (M.baseChange g (𝟙 (op B))).inv ≫ (ModuleCat.extendScalars _).map (f.app (𝟙 (op B)))
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (f.naturality g (𝟙 (op B))).symm)

end TauCeti.FunctorOfPoints
