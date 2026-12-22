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

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] (B : CommAlgCat.{u} R)

namespace Module

/-- The module over `h_B` attached to a `B`-module `N`: at a point `x : B → A` it is
`A ⊗_{B,x} N`. -/
@[expose, simps]
noncomputable def ofModuleCat (N : ModuleCat.{u} B) : Module (yoneda.obj (op B)) where
  obj x := (ModuleCat.extendScalars (x.unop.hom : B →+* _)).obj N
  baseChange {A A'} φ x := ((ModuleCat.extendScalarsComp' (x.unop.hom : B →+* A)
    (φ.hom : A →+* A') (((yoneda.obj (op B)).map φ.op.op x).unop.hom : B →+* A') rfl).app N).symm
  baseChange_id {A} x :=
    ModuleCat.extendScalarsComp'_comp_id_inv_app (x.unop.hom : B →+* A)
      ((𝟙 A : A ⟶ A).hom : A →+* A) _ rfl rfl N
  baseChange_comp {A A' A''} φ ψ x :=
    ModuleCat.extendScalarsComp'_assoc_inv_app (x.unop.hom : B →+* A) (φ.hom : A →+* A')
      (ψ.hom : A' →+* A'') _ ((φ ≫ ψ).hom : A →+* A'') _ _ rfl rfl rfl rfl N

/-- The functor sending a `B`-module `N` to the module `x ↦ A ⊗_{B,x} N` over `h_B`. -/
@[expose, simps]
noncomputable def ofModuleCatFunctor : ModuleCat.{u} B ⥤ Module (yoneda.obj (op B)) where
  obj := ofModuleCat B
  map {N N'} g := ⟨fun {A} x ↦ (ModuleCat.extendScalars (x.unop.hom : B →+* A)).map g,
    fun φ x ↦ (ModuleCat.extendScalarsComp' _ _ _ rfl).inv.naturality g⟩

/-- Evaluation of a module over `h_B` at the universal point `𝟙 B`. -/
@[expose, simps]
def evalUniversal : Module (yoneda.obj (op B)) ⥤ ModuleCat.{u} B where
  obj M := M.obj (𝟙 (op B))
  map f := f.app (𝟙 (op B))

variable {B}

/-- The base change isomorphism of a module over `h_B` from the universal point `𝟙 B` to a point
`x : B → A`, which is the image of `𝟙 B` under `x`. -/
noncomputable def universalBaseChange (M : Module (yoneda.obj (op B))) {A : CommAlgCat.{u} R}
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    (ModuleCat.extendScalars (x.unop.hom : B →+* A)).obj (M.obj (𝟙 (op B))) ≅ M.obj x :=
  -- The point `(yoneda.obj (op B)).map x.unop.op.op (𝟙 (op B))` is `x` by definition.
  M.baseChange x.unop (𝟙 (op B))

/-- `universalBaseChange M x` is the base change isomorphism of `M` along `x` from the universal
point; its target `M.obj x` is `M.obj (F.map x (𝟙 B))` by definition. -/
lemma universalBaseChange_eq (M : Module (yoneda.obj (op B))) {A : CommAlgCat.{u} R}
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    universalBaseChange M x = M.baseChange x.unop (𝟙 (op B)) :=
  (rfl)

@[reassoc]
lemma universalBaseChange_hom_naturality {M M' : Module (yoneda.obj (op B))} (f : M ⟶ M')
    {A : CommAlgCat.{u} R} (x : (yoneda.obj (op B)).obj (op (op A))) :
    (ModuleCat.extendScalars (x.unop.hom : B →+* A)).map (f.app (𝟙 (op B))) ≫
        (universalBaseChange M' x).hom =
      (universalBaseChange M x).hom ≫ f.app x :=
  f.naturality x.unop (𝟙 (op B))

@[reassoc]
lemma universalBaseChange_inv_naturality {M M' : Module (yoneda.obj (op B))} (f : M ⟶ M')
    {A : CommAlgCat.{u} R} (x : (yoneda.obj (op B)).obj (op (op A))) :
    f.app x ≫ (universalBaseChange M' x).inv =
      (universalBaseChange M x).inv ≫
        (ModuleCat.extendScalars (x.unop.hom : B →+* A)).map (f.app (𝟙 (op B))) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, universalBaseChange_hom_naturality]

/-- The base change isomorphism from the universal point to `F.map φ x` factors through the one
to `x`. This is the cocycle condition of `M` along `x` and `φ` at the universal point. -/
lemma universalBaseChange_map (M : Module (yoneda.obj (op B))) {A A' : CommAlgCat.{u} R}
    (φ : A ⟶ A') (x : (yoneda.obj (op B)).obj (op (op A))) :
    (universalBaseChange M ((yoneda.obj (op B)).map φ.op.op x)).hom =
      (ModuleCat.extendScalarsComp' (x.unop.hom : B →+* A) (φ.hom : A →+* A')
          (((yoneda.obj (op B)).map φ.op.op x).unop.hom : B →+* A') rfl).hom.app
          (M.obj (𝟙 (op B))) ≫
        (ModuleCat.extendScalars (φ.hom : A →+* A')).map (universalBaseChange M x).hom ≫
          (M.baseChange φ x).hom :=
  -- The final `eqToHom` of the cocycle condition is between definitionally equal points.
  (M.baseChange_comp x.unop φ (𝟙 (op B))).trans
    (congrArg (_ ≫ _ ≫ ·) ((congrArg (_ ≫ ·) (eqToHom_refl _ rfl)).trans (Category.comp_id _)))

lemma universalBaseChange_universal (M : Module (yoneda.obj (op B))) :
    (universalBaseChange M (𝟙 (op B))).hom =
      (ModuleCat.extendScalarsId' (rfl : ((𝟙 B : B ⟶ B).hom : B →+* B) = RingHom.id B)).hom.app
        (M.obj (𝟙 (op B))) :=
  (M.baseChange_id (𝟙 (op B))).trans ((congrArg (_ ≫ ·) (eqToHom_refl _ rfl)).trans
    (Category.comp_id _))

/-- The inverses of `universalBaseChange` commute with base change: they are compatible with
the base change isomorphisms of `M` and of `ofModuleCat B (M.obj (𝟙 (op B)))`, which are the
inverses of `ModuleCat.extendScalarsComp'`. -/
lemma universalBaseChange_inv_baseChange (M : Module (yoneda.obj (op B)))
    {A A' : CommAlgCat.{u} R} (φ : A ⟶ A') (x : (yoneda.obj (op B)).obj (op (op A))) :
    (ModuleCat.extendScalars (φ.hom : A →+* A')).map (universalBaseChange M x).inv ≫
        (ModuleCat.extendScalarsComp' (x.unop.hom : B →+* A) (φ.hom : A →+* A')
          (((yoneda.obj (op B)).map φ.op.op x).unop.hom : B →+* A') rfl).inv.app
          (M.obj (𝟙 (op B))) =
      (M.baseChange φ x).hom ≫
        (universalBaseChange M ((yoneda.obj (op B)).map φ.op.op x)).inv := by
  rw [Iso.eq_comp_inv, universalBaseChange_map]
  simp [← Functor.map_comp_assoc]

lemma universalBaseChange_universal_inv (M : Module (yoneda.obj (op B))) :
    (universalBaseChange M (𝟙 (op B))).inv ≫
      (ModuleCat.extendScalarsId' (rfl : ((𝟙 B : B ⟶ B).hom : B →+* B) = RingHom.id B)).hom.app
        (M.obj (𝟙 (op B))) = 𝟙 _ := by
  rw [Iso.inv_comp_eq, universalBaseChange_universal, Category.comp_id]

variable (B)

end Module

open TauCeti.FunctorOfPoints.Module in
/-- Modules over the corepresentable functor `h_B` are `B`-modules: the equivalence is evaluation
at the universal point `𝟙 B`, with inverse `N ↦ (x ↦ A ⊗_{B,x} N)`. The unit isomorphism at a
point `x` is the inverse of `universalBaseChange`, the counit is the unitor of extension of
scalars. -/
@[expose]
noncomputable def moduleCorepresentableEquiv : Module (yoneda.obj (op B)) ≌ ModuleCat.{u} B :=
  CategoryTheory.Equivalence.mk' (evalUniversal B) (ofModuleCatFunctor B)
    (NatIso.ofComponents (fun M ↦ isoMk (fun x ↦ (universalBaseChange M x).symm)
      (fun φ x ↦ universalBaseChange_inv_baseChange M φ x))
      (fun f ↦ hom_ext fun x ↦ universalBaseChange_inv_naturality f x))
    (NatIso.ofComponents (fun N ↦ (ModuleCat.extendScalarsId'
      (rfl : ((𝟙 B : B ⟶ B).hom : B →+* B) = RingHom.id B)).app N)
      (fun g ↦ (ModuleCat.extendScalarsId'
        (rfl : ((𝟙 B : B ⟶ B).hom : B →+* B) = RingHom.id B)).hom.naturality g))
    (fun M ↦ universalBaseChange_universal_inv M)

@[simp]
lemma moduleCorepresentableEquiv_functor :
    (moduleCorepresentableEquiv B).functor = Module.evalUniversal B :=
  rfl

@[simp]
lemma moduleCorepresentableEquiv_inverse :
    (moduleCorepresentableEquiv B).inverse = Module.ofModuleCatFunctor B :=
  rfl

@[simp]
lemma moduleCorepresentableEquiv_unitIso_hom_app_app (M : Module (yoneda.obj (op B)))
    {A : CommAlgCat.{u} R} (x : (yoneda.obj (op B)).obj (op (op A))) :
    ((moduleCorepresentableEquiv B).unitIso.hom.app M).app x =
      (Module.universalBaseChange M x).inv :=
  rfl

@[simp]
lemma moduleCorepresentableEquiv_unitIso_inv_app_app (M : Module (yoneda.obj (op B)))
    {A : CommAlgCat.{u} R} (x : (yoneda.obj (op B)).obj (op (op A))) :
    ((moduleCorepresentableEquiv B).unitIso.inv.app M).app x =
      (Module.universalBaseChange M x).hom :=
  rfl

@[simp]
lemma moduleCorepresentableEquiv_counitIso_hom_app (N : ModuleCat.{u} B) :
    (moduleCorepresentableEquiv B).counitIso.hom.app N =
      (ModuleCat.extendScalarsId' (rfl : ((𝟙 B : B ⟶ B).hom : B →+* B) = RingHom.id B)).hom.app
        N :=
  rfl

@[simp]
lemma moduleCorepresentableEquiv_counitIso_inv_app (N : ModuleCat.{u} B) :
    (moduleCorepresentableEquiv B).counitIso.inv.app N =
      (ModuleCat.extendScalarsId' (rfl : ((𝟙 B : B ⟶ B).hom : B →+* B) = RingHom.id B)).inv.app
        N :=
  rfl

variable {B} in
open TauCeti.FunctorOfPoints.Module in
/-- `moduleCorepresentableEquiv` is compatible with pullback: for `g : B → B'`, pulling back along
`h_{B'} → h_B` corresponds to extension of scalars along `g`. -/
noncomputable def moduleCorepresentablePullbackIso {B' : CommAlgCat.{u} R} (g : B ⟶ B') :
    pullback (yoneda.map g.op) ⋙ (moduleCorepresentableEquiv B').functor ≅
      (moduleCorepresentableEquiv B).functor ⋙ ModuleCat.extendScalars (g.hom : B →+* B') :=
  -- The left side at `M` is `M.obj ((yoneda.map g.op).app _ (𝟙 (op B')))` after unfolding
  -- `pullbackObj`, and that point is `𝟙 (op B') ≫ g.op`, which is `g.op` by definition
  -- (`Category.id_comp` holds by `rfl` in `CommAlgCat` and its opposite). So the components are
  -- the inverses of `universalBaseChange` at the point `g.op`.
  NatIso.ofComponents (fun M ↦ (universalBaseChange M g.op).symm)
    (fun f ↦ universalBaseChange_inv_naturality f g.op)

variable {B} in
@[simp]
lemma moduleCorepresentablePullbackIso_hom_app {B' : CommAlgCat.{u} R} (g : B ⟶ B')
    (M : Module (yoneda.obj (op B))) :
    (moduleCorepresentablePullbackIso g).hom.app M = (Module.universalBaseChange M g.op).inv :=
  (rfl)

variable {B} in
@[simp]
lemma moduleCorepresentablePullbackIso_inv_app {B' : CommAlgCat.{u} R} (g : B ⟶ B')
    (M : Module (yoneda.obj (op B))) :
    (moduleCorepresentablePullbackIso g).inv.app M = (Module.universalBaseChange M g.op).hom :=
  (rfl)

end TauCeti.FunctorOfPoints
