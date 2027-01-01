/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
public import TauCeti.CategoryTheory.Sites.Descent.Monoidal
public import TauCeti.CategoryTheory.Sites.Descent.PullHomMapObj

/-!
# Restricting morphisms of pullbacks of modules

The restriction maps of Mathlib's presheaves of morphisms `Pseudofunctor.presheafHom` of the
pullback pseudofunctor of modules `TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor` are
`Pseudofunctor.LocallyDiscreteOpToCat.pullHom`: a morphism `φ : f^* M ⟶ f'^* N` restricts along
`g` to `g^* φ`, read through the composition isomorphisms of pullback. This file records how
`pullHom` interacts with identities and composition, with multiplication by global functions
(`Scheme.Modules.globalSectionsSmul`), with pullbacks of morphisms of the modules themselves and
with tensor products, and how composites of restrictions act on sections.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.pullHomMapObj_eq_pullbackCompIsoOfCommSq` and
  `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_pullHomMapObj_hom_eq`: changing the base
  of a local morphism pulls it back between the two square comparisons.
* `AlgebraicGeometry.Scheme.Modules.pullHom_globalSectionsSmul`: restricting multiplication by
  `r` along `g` gives multiplication by `g^♯ r`.
* `AlgebraicGeometry.Scheme.Modules.pullHomMapObj_globalSectionsSmul`: the corresponding rule
  when the restriction also changes the pulled-back module.
* `AlgebraicGeometry.Scheme.Modules.pullHom_globalSectionsSmul_comp`: the same, composed with a
  morphism `φ`.
* `AlgebraicGeometry.Scheme.Modules.modulesPullHom_id`,
  `AlgebraicGeometry.Scheme.Modules.modulesPullHom_comp`: restriction respects identities and
  composition of the restricted morphisms.
* `AlgebraicGeometry.Scheme.Modules.modulesPullHom_map`: restricting `f^* u` along `g` gives
  `(g ≫ f)^* u`.
* `AlgebraicGeometry.Scheme.Modules.modulesPullHom_id_map`: restricting along the identity changes
  nothing.
* `AlgebraicGeometry.Scheme.Modules.modulesPullHom_modulesPullHom`: restricting along `g` and then
  along `g'` is restricting along `g' ≫ g`.
* `AlgebraicGeometry.Scheme.Modules.pullHom_comp_pullback_map`: restricting `φ ≫ f'^* ψ` gives the
  restriction of `φ` followed by the pullback of `ψ`.
* `AlgebraicGeometry.Scheme.Modules.modulesPullHom_eq_iff`: the restriction of `φ` along `g` is the
  morphism `ψ` when `g^* φ` and `ψ` form a commutative square with the comparisons of pullback.
* `AlgebraicGeometry.Scheme.Modules.modulesPullHom_map_comp_map`: restricting
  `f₁^* u ≫ φ ≫ f₂^* v` gives the restriction of `φ` between the pullbacks of `u` and `v`.
* `AlgebraicGeometry.Scheme.Modules.modulesPullHom_comp_modulesPullHom_eq_iff`,
  `AlgebraicGeometry.Scheme.Modules.modulesPullHom_eq_id_iff`: a cocycle or unit condition on
  restrictions, read as an equation of morphisms of sheaves of modules.
* `AlgebraicGeometry.Scheme.Modules.modulesPullHom_app_modulesPullHom_app_of_comp_eq`,
  `AlgebraicGeometry.Scheme.Modules.modulesPullHom_app_of_eq_id`: a cocycle or unit condition on
  restrictions, read on sections.
* `AlgebraicGeometry.Scheme.Modules.pullHom_pullbackObjUnitIso`: restricting the identification
  `f₁^* 𝒪 ≅ 𝒪 ≅ f₂^* 𝒪` of two pullbacks of the structure sheaf gives the corresponding
  identification, so that these identifications satisfy the cocycle condition
  (`AlgebraicGeometry.Scheme.Modules.pullHom_pullbackObjUnitIso_comp_pullHom`).
* `AlgebraicGeometry.Scheme.Modules.pullHom_δ_comp_tensorHom_comp_μ`: restricting `φ₁ ⊗ φ₂`, read
  through the tensor comparisons of pullback, gives the tensor product of the restrictions.
* `AlgebraicGeometry.Scheme.Modules.pullHom_tensor_comp_pullHom_tensor` and
  `AlgebraicGeometry.Scheme.Modules.pullHom_tensor_eq_id`: tensor products preserve cocycle
  and unit equations for these restrictions.
* `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.presheafHom_map_hom`: restriction of a
  Hom section pulls back its underlying morphism and applies the pullback composition comparisons.
* `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.presheafHom_map_eq_iff`: two Hom sections
  have equal restrictions exactly when the pullbacks of their underlying morphisms agree.
* `TauCeti.AlgebraicGeometry.qcohSmul`: multiplication by a global function on a quasi-coherent
  module, as a morphism in the categories of
  `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor`, with the same interaction with `pullHom`
  (`TauCeti.AlgebraicGeometry.pullHom_qcohSmul`, `TauCeti.AlgebraicGeometry.pullHom_qcohSmul_comp`)
  and with the gluing morphisms of descent data
  (`TauCeti.AlgebraicGeometry.qcohSmul_eq_hom_comp`).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

/-- Given squares `k ≫ f₁ = a ≫ g` and `k ≫ f₂ = b ≫ g`, the restriction of a local
module morphism `φ : f₁^* M ⟶ f₂^* N` on the objects pulled back along `g` is `k^* φ`
conjugated by the square comparisons. -/
lemma pullHomMapObj_eq_pullbackCompIsoOfCommSq {X Y P Q : Scheme.{u}} {g : Y ⟶ X}
    {k : Q ⟶ P} {f₁ f₂ : P ⟶ X} {a b : Q ⟶ Y} (ha : k ≫ f₁ = a ≫ g) (hb : k ≫ f₂ = b ≫ g)
    {M N : X.Modules} (φ : (pullback f₁).obj M ⟶ (pullback f₂).obj N) :
    pullHomMapObj (F := modulesPseudofunctor) (M := M) (N := N) g φ k a b ha hb =
      (pullbackCompIsoOfCommSq ⟨ha⟩).inv.app M ≫ (pullback k).map φ ≫
        (pullbackCompIsoOfCommSq ⟨hb⟩).hom.app N := by
  have h := pullHomMapObj_def (F := modulesPseudofunctor) g φ k a b ha hb
  rw [modulesPseudofunctor_mapComp'_inv_toNatTrans_app g a _ rfl,
    modulesPseudofunctor_mapComp'_hom_toNatTrans_app g b _ rfl] at h
  simp only [pullbackCongr_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id, ← modulesPullHom_eq_pullHom] at h
  -- Composition in the fibres of `modulesPseudofunctor` is, by definition, composition of
  -- morphisms of sheaves of modules, so we apply the formula with `exact`.
  exact h.trans (pullbackComp_hom_app_comp_modulesPullHom_comp_pullbackComp_inv_app ha hb φ)

/-- Multiplication by a global function commutes with the restriction maps `pullHom` of the
presheaves of morphisms of the pullback pseudofunctor of modules: restricting multiplication by
`r` on `f^* M` along `g` gives multiplication by `g^♯ r` on `(g ≫ f)^* M`. -/
lemma pullHom_globalSectionsSmul {X Y Y' : Scheme.{u}} {M : X.Modules} (f : Y ⟶ X)
    (r : Γ(Y, ⊤)) (g : Y' ⟶ Y) (gf : Y' ⟶ X) (hgf : g ≫ f = gf) :
    pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := M) (f₁ := f) (f₂ := f)
        (globalSectionsSmul ((pullback f).obj M) r) g gf gf hgf hgf =
      globalSectionsSmul ((pullback gf).obj M) (g.appTop r) := by
  rw [modulesPseudofunctor_pullHom, pullback_map_globalSectionsSmul]
  have key {A B C : Y'.Modules} (e₁ : A ≅ B) (e₂ : B ≅ C) (r' : Γ(Y', ⊤)) :
      e₂.inv ≫ e₁.inv ≫ globalSectionsSmul A r' ≫ e₁.hom ≫ e₂.hom = globalSectionsSmul C r' := by
    rw [globalSectionsSmul_naturality_assoc, globalSectionsSmul_naturality, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id_assoc]
  exact key ((pullbackComp g f).app M) ((pullbackCongr hgf).app M) _

/-- Restricting multiplication by `r` and changing the pulled-back module transports the
scalar action to multiplication by the image of `r` under `s`. -/
lemma pullHomMapObj_globalSectionsSmul {W X Y Z : Scheme.{u}} (i : X ⟶ Y)
    {f : W ⟶ Y} (M : Y.Modules) (r : Γ(W, ⊤)) (s : Z ⟶ W) (a : Z ⟶ X)
    (h : s ≫ f = a ≫ i) :
    pullHomMapObj (F := modulesPseudofunctor) i (f₁ := f) (f₂ := f)
        (globalSectionsSmul ((pullback f).obj M) r) s a a h h =
      globalSectionsSmul ((pullback a).obj ((pullback i).obj M)) (s.appTop r) := by
  rw [pullHomMapObj_eq_pullbackCompIsoOfCommSq, pullback_map_globalSectionsSmul]
  -- The scalar acts on `(pullback s).obj ((pullback f).obj M)` in the goal, and on the source
  -- `(pullback f ⋙ pullback s).obj M` of `e` in the naturality lemma. The two agree by
  -- `Functor.comp_obj`, but `rw` does not match them. So we move the scalar past `e.inv` with
  -- `trans`, and then cancel `e`.
  let e := (pullbackCompIsoOfCommSq (CommSq.mk h)).app M
  exact (globalSectionsSmul_naturality_assoc e.inv (s.appTop r) e.hom).symm.trans
    (by simp only [e.inv_hom_id, Category.comp_id, Functor.comp_obj])

/-- Restricting a morphism `φ` composed with multiplication by a global function `r` gives the
restriction of `φ` composed with multiplication by the pullback of `r`. -/
lemma pullHom_globalSectionsSmul_comp {X X' Y Y' : Scheme.{u}} {M : X.Modules} {N : X'.Modules}
    {f : Y ⟶ X} {f' : Y ⟶ X'} (r : Γ(Y, ⊤)) (φ : (pullback f).obj M ⟶ (pullback f').obj N)
    (g : Y' ⟶ Y) (gf : Y' ⟶ X) (gf' : Y' ⟶ X') (hgf : g ≫ f = gf) (hgf' : g ≫ f' = gf') :
    pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := f) (f₂ := f')
        (globalSectionsSmul ((pullback f).obj M) r ≫ φ) g gf gf' hgf hgf' =
      globalSectionsSmul ((pullback gf).obj M) (g.appTop r) ≫
        pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := f) (f₂ := f') φ g gf gf'
          hgf hgf' :=
  (Pseudofunctor.pullHom_comp _ _ g gf gf gf' hgf hgf hgf').trans
    (congrArg (· ≫ _) (pullHom_globalSectionsSmul f r g gf hgf))

/-- The restriction of a composite `φ ≫ ψ` along `g` is the composite of the restrictions of `φ`
and `ψ`, as morphisms of sheaves of modules. -/
@[reassoc]
lemma modulesPullHom_comp {X₁ X₂ X₃ Y Y' : Scheme.{u}} {M₁ : X₁.Modules} {M₂ : X₂.Modules}
    {M₃ : X₃.Modules} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {f₃ : Y ⟶ X₃}
    (φ : (pullback f₁).obj M₁ ⟶ (pullback f₂).obj M₂)
    (ψ : (pullback f₂).obj M₂ ⟶ (pullback f₃).obj M₃) (g : Y' ⟶ Y)
    (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (gf₃ : Y' ⟶ X₃)
    (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) (hgf₃ : g ≫ f₃ = gf₃) :
    modulesPullHom (φ ≫ ψ) g gf₁ gf₃ hgf₁ hgf₃ =
      modulesPullHom φ g gf₁ gf₂ hgf₁ hgf₂ ≫ modulesPullHom ψ g gf₂ gf₃ hgf₂ hgf₃ := by
  rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom]
  -- Composition in the categories of `modulesPseudofunctor` is, by definition, composition of
  -- morphisms of sheaves of modules.
  exact Pseudofunctor.pullHom_comp (F := modulesPseudofunctor) (M₁ := M₁) (M₂ := M₂) (M₃ := M₃)
    φ ψ g gf₁ gf₂ gf₃ hgf₁ hgf₂ hgf₃

/-- The restriction of `f^* u` along `g` is `(g ≫ f)^* u`, as a morphism of sheaves of modules. -/
@[simp]
lemma modulesPullHom_map {X Y Y' : Scheme.{u}} {M N : X.Modules} (u : M ⟶ N) (f : Y ⟶ X)
    (g : Y' ⟶ Y) (gf : Y' ⟶ X) (hgf : g ≫ f = gf) :
    modulesPullHom ((pullback f).map u) g gf gf hgf hgf = (pullback gf).map u := by
  rw [modulesPullHom_eq_pullHom]
  -- The functors of `modulesPseudofunctor` are, by definition, the pullback functors of modules.
  exact Pseudofunctor.pullHom_map (F := modulesPseudofunctor) u f g gf hgf

/-- The restriction of the identity of `f^* M` along `g` is the identity of `(g ≫ f)^* M`. -/
@[simp]
lemma modulesPullHom_id {X Y Y' : Scheme.{u}} {M : X.Modules} (f : Y ⟶ X) (g : Y' ⟶ Y)
    (gf : Y' ⟶ X) (hgf : g ≫ f = gf) :
    modulesPullHom (𝟙 ((pullback f).obj M)) g gf gf hgf hgf = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_id, modulesPullHom_map, CategoryTheory.Functor.map_id]

/-- The restriction of `φ : f₁^* M₁ ⟶ f₂^* M₂` along the identity is `φ`. -/
@[simp]
lemma modulesPullHom_id_map {X₁ X₂ Y : Scheme.{u}} {M₁ : X₁.Modules} {M₂ : X₂.Modules}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} (φ : (pullback f₁).obj M₁ ⟶ (pullback f₂).obj M₂) :
    modulesPullHom φ (𝟙 Y) f₁ f₂ (Category.id_comp f₁) (Category.id_comp f₂) = φ := by
  rw [modulesPullHom_eq_pullHom]
  -- The categories of `modulesPseudofunctor` are, by definition, those of sheaves of modules.
  exact pullHom_id (F := modulesPseudofunctor) φ

/-- Restricting `φ : f₁^* M₁ ⟶ f₂^* M₂` along `g` and then along `g'` is restricting it along
`g' ≫ g`. -/
@[simp]
lemma modulesPullHom_modulesPullHom {X₁ X₂ Y Y' Y'' : Scheme.{u}} {M₁ : X₁.Modules}
    {M₂ : X₂.Modules} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (pullback f₁).obj M₁ ⟶ (pullback f₂).obj M₂) (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁)
    (gf₂ : Y' ⟶ X₂) (g' : Y'' ⟶ Y') (g'f₁ : Y'' ⟶ X₁) (g'f₂ : Y'' ⟶ X₂)
    (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) (hg'f₁ : g' ≫ gf₁ = g'f₁)
    (hg'f₂ : g' ≫ gf₂ = g'f₂) :
    modulesPullHom (modulesPullHom φ g gf₁ gf₂ hgf₁ hgf₂) g' g'f₁ g'f₂ hg'f₁ hg'f₂ =
      modulesPullHom φ (g' ≫ g) g'f₁ g'f₂ (by rw [Category.assoc, hgf₁, hg'f₁])
        (by rw [Category.assoc, hgf₂, hg'f₂]) := by
  rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom]
  -- The categories of `modulesPseudofunctor` are, by definition, those of sheaves of modules.
  exact pullHom_pullHom (F := modulesPseudofunctor) φ g gf₁ gf₂ g' g'f₁ g'f₂ hgf₁ hgf₂ hg'f₁ hg'f₂

/-- Restricting a morphism `φ` followed by the pullback of a morphism `ψ` gives the restriction of
`φ` followed by the pullback of `ψ`. -/
lemma pullHom_comp_pullback_map {X X' Y Y' : Scheme.{u}} {M : X.Modules} {N N' : X'.Modules}
    {f : Y ⟶ X} {f' : Y ⟶ X'} (φ : (pullback f).obj M ⟶ (pullback f').obj N) (ψ : N ⟶ N')
    (g : Y' ⟶ Y) (gf : Y' ⟶ X) (gf' : Y' ⟶ X') (hgf : g ≫ f = gf) (hgf' : g ≫ f' = gf') :
    pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N') (f₁ := f) (f₂ := f')
        (φ ≫ (pullback f').map ψ) g gf gf' hgf hgf' =
      pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := f) (f₂ := f') φ g gf gf'
          hgf hgf' ≫ (pullback gf').map ψ :=
  (Pseudofunctor.pullHom_comp (F := modulesPseudofunctor) (M₁ := M) (M₂ := N) (M₃ := N')
    (f₁ := f) (f₂ := f') (f₃ := f') φ ((pullback f').map ψ) g gf gf' gf' hgf hgf' hgf').trans
      (congrArg (_ ≫ ·) (Pseudofunctor.pullHom_map (F := modulesPseudofunctor) ψ f' g gf' hgf'))

/-- The restriction of `φ : f₁^* M₁ ⟶ f₂^* M₂` along `g` is `ψ : gf₁^* M₁ ⟶ gf₂^* M₂` exactly when
`g^* φ` and `ψ` agree through the identifications `g^* fᵢ^* Mᵢ ≅ gfᵢ^* Mᵢ`. -/
lemma modulesPullHom_eq_iff {X₁ X₂ Y Y' : Scheme.{u}} {M₁ : X₁.Modules} {M₂ : X₂.Modules}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} (φ : (pullback f₁).obj M₁ ⟶ (pullback f₂).obj M₂) (g : Y' ⟶ Y)
    (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂)
    (ψ : (pullback gf₁).obj M₁ ⟶ (pullback gf₂).obj M₂) :
    modulesPullHom φ g gf₁ gf₂ hgf₁ hgf₂ = ψ ↔
      (pullback g).map φ ≫ (pullbackComp g f₂).hom.app M₂ ≫ (pullbackCongr hgf₂).hom.app M₂ =
        (pullbackComp g f₁).hom.app M₁ ≫ (pullbackCongr hgf₁).hom.app M₁ ≫ ψ := by
  rw [modulesPullHom_eq_pullHom, modulesPseudofunctor_pullHom, ← Iso.app_inv, ← Iso.app_inv,
    Iso.inv_comp_eq, Iso.inv_comp_eq, Iso.app_hom, Iso.app_hom]

/-- Restricting `φ`, preceded by the pullback of a morphism `u` and followed by the pullback of a
morphism `v`, gives the restriction of `φ`, preceded and followed by the pullbacks of `u` and
`v`. -/
lemma modulesPullHom_map_comp_map {X₁ X₂ Y Y' : Scheme.{u}} {M M' : X₁.Modules}
    {N N' : X₂.Modules} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} (u : M' ⟶ M)
    (φ : (pullback f₁).obj M ⟶ (pullback f₂).obj N) (v : N ⟶ N') (g : Y' ⟶ Y)
    (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    modulesPullHom ((pullback f₁).map u ≫ φ ≫ (pullback f₂).map v) g gf₁ gf₂ hgf₁ hgf₂ =
      (pullback gf₁).map u ≫ modulesPullHom φ g gf₁ gf₂ hgf₁ hgf₂ ≫ (pullback gf₂).map v := by
  rw [modulesPullHom_comp _ _ g gf₁ gf₁ gf₂ hgf₁ hgf₁ hgf₂,
    modulesPullHom_comp _ _ g gf₁ gf₂ gf₂ hgf₁ hgf₂ hgf₂, modulesPullHom_map, modulesPullHom_map]

/-- The restrictions of `φ : f₁^* M₁ ⟶ f₂^* M₂` along `g` and of `ψ : f₂'^* M₂ ⟶ f₃^* M₃` along
`g'` compose to the restriction of `χ : f₁'^* M₁ ⟶ f₃'^* M₃` along `g''` as morphisms of sheaves of
modules exactly when they do so as morphisms in the categories of `modulesPseudofunctor`. -/
lemma modulesPullHom_comp_modulesPullHom_eq_iff {X₁ X₂ X₃ Y Y' Y'' T : Scheme.{u}}
    {M₁ : X₁.Modules} {M₂ : X₂.Modules} {M₃ : X₃.Modules} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    {f₂' : Y' ⟶ X₂} {f₃ : Y' ⟶ X₃} {f₁' : Y'' ⟶ X₁} {f₃' : Y'' ⟶ X₃}
    (φ : (pullback f₁).obj M₁ ⟶ (pullback f₂).obj M₂)
    (ψ : (pullback f₂').obj M₂ ⟶ (pullback f₃).obj M₃)
    (χ : (pullback f₁').obj M₁ ⟶ (pullback f₃').obj M₃)
    {g : T ⟶ Y} {g' : T ⟶ Y'} {g'' : T ⟶ Y''} {gf₁ : T ⟶ X₁} {gf₂ : T ⟶ X₂} {gf₃ : T ⟶ X₃}
    {h₁ : g ≫ f₁ = gf₁} {h₂ : g ≫ f₂ = gf₂} {h₃ : g' ≫ f₂' = gf₂} {h₄ : g' ≫ f₃ = gf₃}
    {h₅ : g'' ≫ f₁' = gf₁} {h₆ : g'' ≫ f₃' = gf₃} :
    modulesPullHom φ g gf₁ gf₂ h₁ h₂ ≫ modulesPullHom ψ g' gf₂ gf₃ h₃ h₄ =
        modulesPullHom χ g'' gf₁ gf₃ h₅ h₆ ↔
      pullHom (F := modulesPseudofunctor) (X₁ := X₁) (X₂ := X₂) φ g gf₁ gf₂ h₁ h₂ ≫
          pullHom (F := modulesPseudofunctor) (X₁ := X₂) (X₂ := X₃) ψ g' gf₂ gf₃ h₃ h₄ =
        pullHom (F := modulesPseudofunctor) (X₁ := X₁) (X₂ := X₃) χ g'' gf₁ gf₃ h₅ h₆ := by
  rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom]
  -- Composition in the categories of `modulesPseudofunctor` is, by definition, composition of
  -- morphisms of sheaves of modules.
  rfl

/-- The restriction of `φ : f₁^* M ⟶ f₂^* M` along `g` is the identity of a sheaf of modules
exactly when it is the identity in the categories of `modulesPseudofunctor`. -/
lemma modulesPullHom_eq_id_iff {Y Z T : Scheme.{u}} {f₁ f₂ : Y ⟶ Z} {M : Z.Modules}
    (φ : (pullback f₁).obj M ⟶ (pullback f₂).obj M) {g : T ⟶ Y} {gf : T ⟶ Z}
    {h₁ : g ≫ f₁ = gf} {h₂ : g ≫ f₂ = gf} :
    modulesPullHom φ g gf gf h₁ h₂ = 𝟙 _ ↔
      pullHom (F := modulesPseudofunctor) (X₁ := Z) (X₂ := Z) φ g gf gf h₁ h₂ = 𝟙 _ := by
  rw [modulesPullHom_eq_pullHom]
  -- The identity of `modulesPseudofunctor.obj T` is, by definition, that of sheaves of modules.
  rfl

/-- If the restrictions of `φ : f₁^* M ⟶ f₂^* M` along `g` and then along `g'` compose to its
restriction along `g''`, as in a cocycle condition, then on sections applying the first two
restrictions in turn is applying the third. -/
lemma modulesPullHom_app_modulesPullHom_app_of_comp_eq {Y Z T : Scheme.{u}} {f₁ f₂ : Y ⟶ Z}
    {M : Z.Modules} (φ : (pullback f₁).obj M ⟶ (pullback f₂).obj M)
    {g g' g'' : T ⟶ Y} {gf₁ gf gf₂ : T ⟶ Z} {h₁ : g ≫ f₁ = gf₁} {h₂ : g ≫ f₂ = gf}
    {h₃ : g' ≫ f₁ = gf} {h₄ : g' ≫ f₂ = gf₂} {h₅ : g'' ≫ f₁ = gf₁} {h₆ : g'' ≫ f₂ = gf₂}
    (hc : pullHom (F := modulesPseudofunctor) (X₁ := Z) (X₂ := Z) φ g gf₁ gf h₁ h₂ ≫
        pullHom (F := modulesPseudofunctor) (X₁ := Z) (X₂ := Z) φ g' gf gf₂ h₃ h₄ =
      pullHom (F := modulesPseudofunctor) (X₁ := Z) (X₂ := Z) φ g'' gf₁ gf₂ h₅ h₆)
    (U : T.Opens) (x : Γ((pullback gf₁).obj M, U)) :
    (modulesPullHom φ g' gf gf₂ h₃ h₄).app U ((modulesPullHom φ g gf₁ gf h₁ h₂).app U x) =
      (modulesPullHom φ g'' gf₁ gf₂ h₅ h₆).app U x := by
  rw [← (modulesPullHom_comp_modulesPullHom_eq_iff φ φ φ).mpr hc, Hom.comp_app,
    ConcreteCategory.comp_apply]

/-- If the restriction of `φ : f₁^* M ⟶ f₂^* M` along `g` is the identity, as in a unit
condition, then it acts as the identity on sections. -/
lemma modulesPullHom_app_of_eq_id {Y Z T : Scheme.{u}} {f₁ f₂ : Y ⟶ Z} {M : Z.Modules}
    (φ : (pullback f₁).obj M ⟶ (pullback f₂).obj M) {g : T ⟶ Y} {gf : T ⟶ Z}
    {h₁ : g ≫ f₁ = gf} {h₂ : g ≫ f₂ = gf}
    (hc : pullHom (F := modulesPseudofunctor) (X₁ := Z) (X₂ := Z) φ g gf gf h₁ h₂ = 𝟙 _)
    (U : T.Opens) (x : Γ((pullback gf).obj M, U)) :
    (modulesPullHom φ g gf gf h₁ h₂).app U x = x := by
  rw [(modulesPullHom_eq_id_iff φ).mpr hc, Hom.id_app, ConcreteCategory.id_apply]

open MonoidalCategory in
/-- Restricting the identification `f₁^* 𝒪 ≅ 𝒪 ≅ f₂^* 𝒪` of two pullbacks of the structure sheaf
along `g` gives the identification `gf₁^* 𝒪 ≅ 𝒪 ≅ gf₂^* 𝒪`. -/
lemma pullHom_pullbackObjUnitIso {X₁ X₂ Y Y' : Scheme.{u}} (f₁ : Y ⟶ X₁) (f₂ : Y ⟶ X₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ X₁.Modules)) (M₂ := (𝟙_ X₂.Modules))
        (f₁ := f₁) (f₂ := f₂)
        ((pullbackObjUnitIso f₁).hom ≫ (pullbackObjUnitIso f₂).inv :
          (pullback f₁).obj (𝟙_ X₁.Modules) ⟶ (pullback f₂).obj (𝟙_ X₂.Modules)) g gf₁ gf₂
        hgf₁ hgf₂ =
      (pullbackObjUnitIso gf₁).hom ≫ (pullbackObjUnitIso gf₂).inv := by
  rw [← pullback_ε, ← pullback_ε, ← pullback_η, ← pullback_η]
  -- The fibres and functors of `modulesPseudofunctor` are the categories of modules and the
  -- pullback functors, with their monoidal structures, by definition.
  exact Pseudofunctor.pullHom_η_comp_ε (F := modulesPseudofunctor) g gf₁ gf₂ hgf₁ hgf₂

/-- The identifications `r^* 𝒪 ≅ 𝒪 ≅ b^* 𝒪` of two pullbacks of the structure sheaf satisfy the
cocycle condition: restricting along `d₁` and then along `d₂` composes to restricting along `d₀`,
whenever the endpoints match. -/
lemma pullHom_pullbackObjUnitIso_comp_pullHom {Y Z T : Scheme.{u}} (r b : Y ⟶ Z)
    (d₁ d₂ d₀ : T ⟶ Y) (A B C : T ⟶ Z) (h₁ : d₁ ≫ r = A) (h₂ : d₁ ≫ b = B) (h₃ : d₂ ≫ r = B)
    (h₄ : d₂ ≫ b = C) (h₅ : d₀ ≫ r = A) (h₆ : d₀ ≫ b = C) :
    pullHom (F := modulesPseudofunctor)
        (pullbackObjUnitIso r ≪≫ (pullbackObjUnitIso b).symm).hom d₁ A B h₁ h₂ ≫
      pullHom (F := modulesPseudofunctor)
        (pullbackObjUnitIso r ≪≫ (pullbackObjUnitIso b).symm).hom d₂ B C h₃ h₄ =
    pullHom (F := modulesPseudofunctor)
      (pullbackObjUnitIso r ≪≫ (pullbackObjUnitIso b).symm).hom d₀ A C h₅ h₆ := by
  rw [Iso.trans_hom, Iso.symm_hom, ← pullback_ε, ← pullback_η]
  -- The fibres and functors of `modulesPseudofunctor` are the categories of modules and the
  -- pullback functors, with their monoidal structures, by definition.
  exact Pseudofunctor.pullHom_η_comp_ε_comp_pullHom (F := modulesPseudofunctor)
    d₁ d₂ d₀ A B C h₁ h₂ h₃ h₄ h₅ h₆

open Functor.LaxMonoidal Functor.OplaxMonoidal MonoidalCategory in
/-- Restriction commutes with tensor products: restricting `φ₁ ⊗ φ₂`, read through the tensor
comparisons `f^* (M₁ ⊗ M₂) ≅ f^* M₁ ⊗ f^* M₂` of the strong monoidal pullback, gives the tensor
product of the restrictions of `φ₁` and `φ₂`. -/
lemma pullHom_δ_comp_tensorHom_comp_μ {X X' Y Y' : Scheme.{u}} {M₁ M₂ : X.Modules}
    {N₁ N₂ : X'.Modules} {f : Y ⟶ X} {f' : Y ⟶ X'}
    (φ₁ : (pullback f).obj M₁ ⟶ (pullback f').obj N₁)
    (φ₂ : (pullback f).obj M₂ ⟶ (pullback f').obj N₂)
    (g : Y' ⟶ Y) (gf : Y' ⟶ X) (gf' : Y' ⟶ X') (hgf : g ≫ f = gf) (hgf' : g ≫ f' = gf') :
    pullHom (F := modulesPseudofunctor) (M₁ := (M₁ ⊗ M₂ : X.Modules))
        (M₂ := (N₁ ⊗ N₂ : X'.Modules)) (f₁ := f) (f₂ := f')
        (δ (pullback f) M₁ M₂ ≫ (φ₁ ⊗ₘ φ₂ : (_ : Y.Modules) ⊗ _ ⟶ _) ≫ μ (pullback f') N₁ N₂) g gf
          gf' hgf hgf' =
      δ (pullback gf) M₁ M₂ ≫
        (pullHom (F := modulesPseudofunctor) (M₁ := M₁) (M₂ := N₁) (f₁ := f) (f₂ := f') φ₁ g gf gf'
            hgf hgf' ⊗ₘ
          pullHom (F := modulesPseudofunctor) (M₁ := M₂) (M₂ := N₂) (f₁ := f) (f₂ := f') φ₂ g gf
            gf' hgf hgf') ≫
        μ (pullback gf') N₁ N₂ :=
  -- The fibres and functors of `modulesPseudofunctor` are the categories of modules and the
  -- pullback functors, with their monoidal structures, by definition.
  Pseudofunctor.pullHom_δ_comp_tensorHom_comp_μ (F := modulesPseudofunctor) φ₁ φ₂ g gf gf' hgf hgf'

open Functor.LaxMonoidal Functor.OplaxMonoidal MonoidalCategory in
/-- Tensor products preserve a cocycle equation for restrictions of morphisms between
pullbacks, with the tensor comparisons inserted on either side. -/
lemma pullHom_tensor_comp_pullHom_tensor {Y Z T : Scheme.{u}} {M N : Z.Modules}
    {r b : Y ⟶ Z}
    (φ : (pullback r).obj M ⟶ (pullback b).obj M)
    (ψ : (pullback r).obj N ⟶ (pullback b).obj N)
    (d₁ d₂ d₀ : T ⟶ Y) (A B C : T ⟶ Z)
    (h₁ : d₁ ≫ r = A) (h₂ : d₁ ≫ b = B) (h₃ : d₂ ≫ r = B)
    (h₄ : d₂ ≫ b = C) (h₅ : d₀ ≫ r = A) (h₆ : d₀ ≫ b = C)
    (hφ : pullHom (F := modulesPseudofunctor) φ d₁ A B h₁ h₂ ≫
      pullHom (F := modulesPseudofunctor) φ d₂ B C h₃ h₄ =
        pullHom (F := modulesPseudofunctor) φ d₀ A C h₅ h₆)
    (hψ : pullHom (F := modulesPseudofunctor) ψ d₁ A B h₁ h₂ ≫
      pullHom (F := modulesPseudofunctor) ψ d₂ B C h₃ h₄ =
        pullHom (F := modulesPseudofunctor) ψ d₀ A C h₅ h₆) :
    pullHom (F := modulesPseudofunctor)
        (δ (pullback r) M N ≫ (φ ⊗ₘ ψ : (_ : Y.Modules) ⊗ _ ⟶ _) ≫
          μ (pullback b) M N) d₁ A B h₁ h₂ ≫
      pullHom (F := modulesPseudofunctor)
        (δ (pullback r) M N ≫ (φ ⊗ₘ ψ : (_ : Y.Modules) ⊗ _ ⟶ _) ≫
          μ (pullback b) M N) d₂ B C h₃ h₄ =
      pullHom (F := modulesPseudofunctor)
        (δ (pullback r) M N ≫ (φ ⊗ₘ ψ : (_ : Y.Modules) ⊗ _ ⟶ _) ≫
          μ (pullback b) M N) d₀ A C h₅ h₆ :=
  -- The fibres and functors of `modulesPseudofunctor` are the categories of modules and the
  -- pullback functors, with their monoidal structures, by definition.
  Pseudofunctor.pullHom_δ_comp_tensorHom_comp_μ_comp_pullHom (F := modulesPseudofunctor)
    d₁ d₂ d₀ A B C h₁ h₂ h₃ h₄ h₅ h₆ hφ hψ

open Functor.LaxMonoidal Functor.OplaxMonoidal MonoidalCategory in
/-- Tensor products preserve a unit equation for restrictions of morphisms between
pullbacks, with the tensor comparisons inserted on either side. -/
lemma pullHom_tensor_eq_id {Y Z T : Scheme.{u}} {M N : Z.Modules} {r b : Y ⟶ Z}
    (φ : (pullback r).obj M ⟶ (pullback b).obj M)
    (ψ : (pullback r).obj N ⟶ (pullback b).obj N)
    (d : T ⟶ Y) (A : T ⟶ Z) (hr : d ≫ r = A) (hb : d ≫ b = A)
    (hφ : pullHom (F := modulesPseudofunctor) φ d A A hr hb = 𝟙 _)
    (hψ : pullHom (F := modulesPseudofunctor) ψ d A A hr hb = 𝟙 _) :
    pullHom (F := modulesPseudofunctor)
        (δ (pullback r) M N ≫ (φ ⊗ₘ ψ : (_ : Y.Modules) ⊗ _ ⟶ _) ≫
          μ (pullback b) M N) d A A hr hb = 𝟙 _ :=
  -- The fibres and functors of `modulesPseudofunctor` are the categories of modules and the
  -- pullback functors, with their monoidal structures, by definition.
  Pseudofunctor.pullHom_δ_comp_tensorHom_comp_μ_eq_id (F := modulesPseudofunctor)
    d A hr hb hφ hψ

end AlgebraicGeometry.Scheme.Modules

open Opposite AlgebraicGeometry Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat
  TauCeti.AlgebraicGeometry.Descent Scheme.Modules

namespace TauCeti.AlgebraicGeometry

/-- For two squares over `g` with common top map `k`, the underlying module map of the
restriction of a local morphism of quasi-coherent sheaves to the objects pulled back along
`g` is its pullback along `k` conjugated by the square comparisons. -/
lemma Descent.qcohPseudofunctor_pullHomMapObj_hom_eq {X Y P Q : Scheme.{u}} {g : Y ⟶ X}
    {k : Q ⟶ P} {f₁ f₂ : P ⟶ X} {a b : Q ⟶ Y} (ha : k ≫ f₁ = a ≫ g) (hb : k ≫ f₂ = b ≫ g)
    {M N : qcohPseudofunctor.obj (.mk (op X))}
    (φ : (qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj M ⟶
      (qcohPseudofunctor.map f₂.op.toLoc).toFunctor.obj N) :
    (pullHomMapObj (F := qcohPseudofunctor) (M := M) (N := N) g φ k a b ha hb).hom =
      (pullbackCompIsoOfCommSq ⟨ha⟩).inv.app M.obj ≫ (Scheme.Modules.pullback k).map φ.hom ≫
        (pullbackCompIsoOfCommSq ⟨hb⟩).hom.app N.obj := by
  rw [pullHomMapObj_def]
  simp only [op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp]
  -- The last two factors meet at the restriction of `N` along `g.op.toLoc ≫ b.op.toLoc` in the
  -- goal, after the simplification above, and along `(b ≫ g).op.toLoc` in the formula. The two
  -- agree by definition, but `rw` does not match them, so we apply the formula with `exact`.
  exact qcohPseudofunctor_mapComp_inv_comp_pullHom_comp_mapComp_hom_hom ha hb φ

/-! ### Multiplication by functions on quasi-coherent modules -/

/-- Multiplication by a global function on a quasi-coherent module, as a morphism in the
categories of the pseudofunctor `qcohPseudofunctor`. -/
noncomputable abbrev qcohSmul {Y : Scheme.{u}} (M : qcohPseudofunctor.obj (.mk (op Y)))
    (r : Γ(Y, ⊤)) : M ⟶ M :=
  ObjectProperty.homMk (globalSectionsSmul (M : QuasicoherentSheaf Y).obj r)

/-- Pullback takes multiplication by a global function to multiplication by its pullback. -/
@[simp]
lemma map_qcohSmul {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (M : qcohPseudofunctor.obj (.mk (op Z))) (r : Γ(Z, ⊤)) :
    (qcohPseudofunctor.map f.op.toLoc).toFunctor.map (qcohSmul M r) =
      qcohSmul _ (f.appTop r) :=
  ObjectProperty.hom_ext _
    (pullback_map_globalSectionsSmul f (M : QuasicoherentSheaf Z).obj r)

@[reassoc]
lemma qcohSmul_naturality {Y : Scheme.{u}} {M N : qcohPseudofunctor.obj (.mk (op Y))}
    (φ : M ⟶ N) (r : Γ(Y, ⊤)) : qcohSmul M r ≫ φ = φ ≫ qcohSmul N r :=
  ObjectProperty.hom_ext _ (globalSectionsSmul_naturality φ.hom r)

@[simp]
lemma qcohSmul_one {Y : Scheme.{u}} (M : qcohPseudofunctor.obj (.mk (op Y))) :
    qcohSmul M 1 = 𝟙 M :=
  ObjectProperty.hom_ext _ (globalSectionsSmul_one _)

lemma qcohSmul_mul {Y : Scheme.{u}} (M : qcohPseudofunctor.obj (.mk (op Y))) (r s : Γ(Y, ⊤)) :
    qcohSmul M (r * s) = qcohSmul M r ≫ qcohSmul M s :=
  ObjectProperty.hom_ext _ ((congrArg _ (mul_comm r s)).trans (globalSectionsSmul_mul _ s r))

/-- Restricting multiplication by `r` on a pullback along `g` is multiplication by `g^♯ r`. -/
lemma pullHom_qcohSmul {X₁ Y Y' : Scheme.{u}} {M : qcohPseudofunctor.obj (.mk (op X₁))}
    {f₁ : Y ⟶ X₁} (r : Γ(Y, ⊤)) (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (hgf₁ : g ≫ f₁ = gf₁) :
    pullHom (qcohSmul ((qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj M) r) g gf₁ gf₁ hgf₁
      hgf₁ = qcohSmul _ (g.appTop r) := by
  apply ObjectProperty.hom_ext
  rw [qcohPseudofunctor_pullHom_hom]
  exact pullHom_globalSectionsSmul f₁ r g gf₁ hgf₁

/-- Restricting `φ` composed with multiplication by `r` gives the restriction of `φ` composed with
multiplication by the pullback of `r`. -/
lemma pullHom_qcohSmul_comp {X₁ X₂ Y Y' : Scheme.{u}}
    {M₁ : qcohPseudofunctor.obj (.mk (op X₁))} {M₂ : qcohPseudofunctor.obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} (r : Γ(Y, ⊤))
    (φ : (qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      (qcohPseudofunctor.map f₂.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom (qcohSmul _ r ≫ φ) g gf₁ gf₂ hgf₁ hgf₂ =
      qcohSmul _ (g.appTop r) ≫ pullHom φ g gf₁ gf₂ hgf₁ hgf₂ := by
  apply ObjectProperty.hom_ext
  rw [qcohPseudofunctor_pullHom_hom]
  exact pullHom_globalSectionsSmul_comp r φ.hom g gf₁ gf₂ hgf₁ hgf₂

/-- Multiplication by a function commutes with the gluing isomorphisms of a descent datum. -/
lemma qcohSmul_eq_hom_comp {ι : Type*} {S : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S}
    (D : qcohPseudofunctor.DescentData f) {Y : Scheme.{u}} (q : Y ⟶ S)
    {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q)
    (r : Γ(Y, ⊤)) :
    qcohSmul _ r = D.hom q f₁ f₂ hf₁ hf₂ ≫ qcohSmul _ r ≫ D.hom q f₂ f₁ hf₂ hf₁ := by
  rw [← qcohSmul_naturality_assoc, D.hom_comp, D.hom_self q f₁ hf₁, Category.comp_id]

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor

open AlgebraicGeometry Opposite Scheme.Modules
open Pseudofunctor.LocallyDiscreteOpToCat

variable {S : Scheme.{u}} (M N : QuasicoherentSheaf S) {U V : Over S}

/-- Restriction in the quasi-coherent Hom presheaf pulls back the underlying morphism
and transports its source and target along the pullback composition isomorphisms. -/
lemma presheafHom_map_hom (f : U ⟶ V) (x : (qcohPseudofunctor.presheafHom M N).obj (op V)) :
    let e := pullbackComp f.left V.hom ≪≫ pullbackCongr f.w
    ((qcohPseudofunctor.presheafHom M N).map f.op x).hom =
      e.inv.app M.obj ≫ (pullback f.left).map x.hom ≫ e.hom.app N.obj :=
  qcohPseudofunctor_pullHom_hom_eq (L := M) (M := N) x _ _ _ f.w f.w

/-- Two elements of the quasi-coherent Hom presheaf have equal restrictions exactly when
the pullbacks of their underlying morphisms are equal. -/
lemma presheafHom_map_eq_iff (f : U ⟶ V)
    (x y : (qcohPseudofunctor.presheafHom M N).obj (op V)) :
    (qcohPseudofunctor.presheafHom M N).map f.op x =
        (qcohPseudofunctor.presheafHom M N).map f.op y ↔
      (pullback f.left).map x.hom = (pullback f.left).map y.hom := by
  let e := pullbackComp f.left V.hom ≪≫ pullbackCongr f.w
  let c := Iso.homCongr (e.app M.obj) (e.app N.obj)
  -- Type the comparisons in the underlying module category: the Hom presheaf
  -- uses bundled quasi-coherent objects, which rewriting does not unfold.
  have hx : ((qcohPseudofunctor.presheafHom M N).map f.op x).hom =
      c ((pullback f.left).map x.hom) := presheafHom_map_hom M N f x
  have hy : ((qcohPseudofunctor.presheafHom M N).map f.op y).hom =
      c ((pullback f.left).map y.hom) := presheafHom_map_hom M N f y
  constructor
  · intro h
    exact c.injective (hx.symm.trans ((congrArg (·.hom) h).trans hy))
  · intro h
    apply ObjectProperty.hom_ext
    exact hx.trans ((congrArg c h).trans hy.symm)

end TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor
