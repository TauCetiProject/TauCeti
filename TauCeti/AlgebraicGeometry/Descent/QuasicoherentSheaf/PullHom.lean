/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Restricting morphisms of pullbacks of modules

The restriction maps of Mathlib's presheaves of morphisms `Pseudofunctor.presheafHom` of the
pullback pseudofunctor of modules `TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor` are
`Pseudofunctor.LocallyDiscreteOpToCat.pullHom`: a morphism `φ : f^* M ⟶ f'^* N` restricts along
`g` to `g^* φ`, read through the composition isomorphisms of pullback. This file records how
`pullHom` interacts with multiplication by global functions (`Scheme.Modules.globalSectionsSmul`),
with pullbacks of morphisms of the modules themselves and with tensor products.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.pullHom_globalSectionsSmul`: restricting multiplication by
  `r` along `g` gives multiplication by `g^♯ r`.
* `AlgebraicGeometry.Scheme.Modules.pullHom_globalSectionsSmul_comp`: the same, composed with a
  morphism `φ`.
* `AlgebraicGeometry.Scheme.Modules.pullHom_comp_pullback_map`: restricting `φ ≫ f'^* ψ` gives the
  restriction of `φ` followed by the pullback of `ψ`.
* `AlgebraicGeometry.Scheme.Modules.pullHom_δ_comp_tensorHom_comp_μ`: restricting `φ₁ ⊗ φ₂`, read
  through the tensor comparisons of pullback, gives the tensor product of the restrictions.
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

open Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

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
        μ (pullback gf') N₁ N₂ := by
  subst hgf hgf'
  -- `rw` cannot rewrite the left side: its motive is not type-correct, because the tensor product
  -- `M₁ ⊗ M₂` is formed in `X.Modules` rather than in the fibre of `modulesPseudofunctor`.
  refine (modulesPseudofunctor_pullHom (M₁ := M₁ ⊗ M₂) (M₂ := N₁ ⊗ N₂) _ g _ _ rfl rfl).trans ?_
  rw [modulesPseudofunctor_pullHom, modulesPseudofunctor_pullHom]
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  have key : (pullbackComp g f).inv.app (M₁ ⊗ M₂) ≫
      (pullback g).map (δ (pullback f) M₁ M₂ ≫ (φ₁ ⊗ₘ φ₂) ≫ μ (pullback f') N₁ N₂) ≫
        (pullbackComp g f').hom.app (N₁ ⊗ N₂) =
      δ (pullback (g ≫ f)) M₁ M₂ ≫
        ((pullbackComp g f).inv.app M₁ ≫ (pullback g).map φ₁ ≫ (pullbackComp g f').hom.app N₁ ⊗ₘ
          (pullbackComp g f).inv.app M₂ ≫ (pullback g).map φ₂ ≫
            (pullbackComp g f').hom.app N₂) ≫ μ (pullback (g ≫ f')) N₁ N₂ := by
    have hμ := NatTrans.IsMonoidal.tensor (τ := (pullbackComp g f').hom) N₁ N₂
    rw [Functor.LaxMonoidal.comp_μ, Category.assoc] at hμ
    rw [pullback_comp_δ, Category.assoc, Category.assoc, Category.assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Iso.hom_inv_id_app_assoc, ← tensorHom_comp_tensorHom_assoc, ← hμ]
    simp
  exact key

end AlgebraicGeometry.Scheme.Modules

open Opposite AlgebraicGeometry Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat
  TauCeti.AlgebraicGeometry.Descent Scheme.Modules

namespace TauCeti.AlgebraicGeometry

/-! ### Multiplication by functions on quasi-coherent modules -/

/-- Multiplication by a global function on a quasi-coherent module, as a morphism in the
categories of the pseudofunctor `qcohPseudofunctor`. -/
noncomputable abbrev qcohSmul {Y : Scheme.{u}} (M : qcohPseudofunctor.obj (.mk (op Y)))
    (r : Γ(Y, ⊤)) : M ⟶ M :=
  ObjectProperty.homMk (globalSectionsSmul (M : QuasicoherentSheaf Y).obj r)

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
