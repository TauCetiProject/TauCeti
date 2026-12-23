/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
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
with pullbacks of morphisms of the modules themselves and with tensor products, and how composites
of restrictions act on sections.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.modulesPullHom_id` and
  `AlgebraicGeometry.Scheme.Modules.modulesPullHom_modulesPullHom`: restriction along the identity
  and along a composite.
* `AlgebraicGeometry.Scheme.Modules.pullback_map_comp_eq_iff_modulesPullHom_eq`: two morphisms
  have equal restrictions around a commutative square exactly when their pullbacks agree through
  the comparison `Scheme.Modules.pullbackCompIsoOfCommSq`.
* `AlgebraicGeometry.Scheme.Modules.pullHom_globalSectionsSmul`: restricting multiplication by
  `r` along `g` gives multiplication by `g^♯ r`.
* `AlgebraicGeometry.Scheme.Modules.pullHom_globalSectionsSmul_comp`: the same, composed with a
  morphism `φ`.
* `AlgebraicGeometry.Scheme.Modules.pullHom_comp_pullback_map`: restricting `φ ≫ f'^* ψ` gives the
  restriction of `φ` followed by the pullback of `ψ`.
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

open Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

/-- Restricting a morphism of pullbacks along the identity does nothing. -/
@[simp]
lemma modulesPullHom_id {X₁ X₂ Y : Scheme.{u}} {M₁ : X₁.Modules} {M₂ : X₂.Modules} {f₁ : Y ⟶ X₁}
    {f₂ : Y ⟶ X₂} (φ : (pullback f₁).obj M₁ ⟶ (pullback f₂).obj M₂) :
    modulesPullHom φ (𝟙 Y) f₁ f₂ (Category.id_comp f₁) (Category.id_comp f₂) = φ :=
  (modulesPullHom_eq_pullHom ..).trans
    (pullHom_id (F := modulesPseudofunctor) φ)

/-- Restricting a morphism of pullbacks along `a` and then along `b` is restricting it along
`b ≫ a`. -/
@[simp]
lemma modulesPullHom_modulesPullHom {X₁ X₂ Y Y' Y'' : Scheme.{u}} {M₁ : X₁.Modules}
    {M₂ : X₂.Modules} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (pullback f₁).obj M₁ ⟶ (pullback f₂).obj M₂) (a : Y' ⟶ Y)
    (p₁ : Y' ⟶ X₁) (p₂ : Y' ⟶ X₂) (b : Y'' ⟶ Y') (q₁ : Y'' ⟶ X₁) (q₂ : Y'' ⟶ X₂)
    (h₁ : a ≫ f₁ = p₁) (h₂ : a ≫ f₂ = p₂) (h₁' : b ≫ p₁ = q₁) (h₂' : b ≫ p₂ = q₂) :
    modulesPullHom (modulesPullHom φ a p₁ p₂ h₁ h₂) b q₁ q₂ h₁' h₂' =
      modulesPullHom φ (b ≫ a) q₁ q₂ (by rw [Category.assoc, h₁, h₁'])
        (by rw [Category.assoc, h₂, h₂']) := by
  rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom]
  exact pullHom_pullHom (F := modulesPseudofunctor) φ a p₁ p₂ b
    q₁ q₂ h₁ h₂ h₁' h₂'

/-- Around a commutative square `a ≫ g₁ = b ≫ g₂`, morphisms `φ₁ : g₁^* M ⟶ g₁^* N` and
`φ₂ : g₂^* M ⟶ g₂^* N` have pullbacks along `a` and `b` that agree through the comparison
`a^* g₁^* ≅ b^* g₂^*` exactly when their restrictions along `a` and `b` are equal. -/
lemma pullback_map_comp_eq_iff_modulesPullHom_eq {X Y U₁ U₂ : Scheme.{u}} {M N : X.Modules}
    {a : Y ⟶ U₁} {b : Y ⟶ U₂} {g₁ : U₁ ⟶ X} {g₂ : U₂ ⟶ X} (sq : CommSq a b g₁ g₂)
    (φ₁ : (pullback g₁).obj M ⟶ (pullback g₁).obj N)
    (φ₂ : (pullback g₂).obj M ⟶ (pullback g₂).obj N) :
    (pullback a).map φ₁ ≫ (pullbackCompIsoOfCommSq sq).hom.app N =
        (pullbackCompIsoOfCommSq sq).hom.app M ≫ (pullback b).map φ₂ ↔
      modulesPullHom φ₁ a _ _ rfl rfl = modulesPullHom φ₂ b _ _ sq.w.symm sq.w.symm := by
  rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom, modulesPseudofunctor_pullHom,
    modulesPseudofunctor_pullHom, pullbackCompIsoOfCommSq_hom_app, pullbackCompIsoOfCommSq_hom_app,
    ← cancel_epi ((pullbackComp a g₁).inv.app M),
    ← cancel_mono ((pullbackComp b g₂).hom.app N ≫ (pullbackCongr sq.w.symm).hom.app N)]
  simp [pullbackCongr]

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
  rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom]
  rw [← hc]
  -- Composition in the categories of `modulesPseudofunctor` is, by definition, composition of
  -- morphisms of sheaves of modules.
  rfl

/-- If the restriction of `φ : f₁^* M ⟶ f₂^* M` along `g` is the identity, as in a unit
condition, then it acts as the identity on sections. -/
lemma modulesPullHom_app_of_eq_id {Y Z T : Scheme.{u}} {f₁ f₂ : Y ⟶ Z} {M : Z.Modules}
    (φ : (pullback f₁).obj M ⟶ (pullback f₂).obj M) {g : T ⟶ Y} {gf : T ⟶ Z}
    {h₁ : g ≫ f₁ = gf} {h₂ : g ≫ f₂ = gf}
    (hc : pullHom (F := modulesPseudofunctor) (X₁ := Z) (X₂ := Z) φ g gf gf h₁ h₂ = 𝟙 _)
    (U : T.Opens) (x : Γ((pullback gf).obj M, U)) :
    (modulesPullHom φ g gf gf h₁ h₂).app U x = x := by
  rw [modulesPullHom_eq_pullHom]
  rw [hc]
  -- The identity of `modulesPseudofunctor.obj T` is, by definition, that of sheaves of modules.
  rfl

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
  subst hgf₁ hgf₂
  refine (modulesPseudofunctor_pullHom _ _ _ _ rfl rfl).trans ?_
  rw [← pullbackObjUnitIso_comp, ← pullbackObjUnitIso_inv_comp]
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  -- The sides differ only in the instance composing `g^* f₁^* 𝒪 ⟶ g^* f₂^* 𝒪`: that of the
  -- categories of `modulesPseudofunctor`, which is by definition that of `Y'.Modules`.
  rfl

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
  rw [Iso.trans_hom, Iso.symm_hom, pullHom_pullbackObjUnitIso, pullHom_pullbackObjUnitIso,
    pullHom_pullbackObjUnitIso]
  exact (Category.assoc _ _ _).trans (congrArg _ (Iso.inv_hom_id_assoc _ _))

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
          μ (pullback b) M N) d₀ A C h₅ h₆ := by
  have e₁ := pullHom_δ_comp_tensorHom_comp_μ φ ψ d₁ A B h₁ h₂
  have e₂ := pullHom_δ_comp_tensorHom_comp_μ φ ψ d₂ B C h₃ h₄
  have e₀ := pullHom_δ_comp_tensorHom_comp_μ φ ψ d₀ A C h₅ h₆
  -- Fix composition in `T.Modules`, rather than its definitionally equal pseudofunctor
  -- fibre, so that the monoidal coherence lemmas match without unfolding the pseudofunctor.
  refine (congrArg₂ (fun (f : (pullback A).obj (M ⊗ N) ⟶ (pullback B).obj (M ⊗ N))
    (g : (pullback B).obj (M ⊗ N) ⟶ (pullback C).obj (M ⊗ N)) ↦ f ≫ g) e₁ e₂).trans ?_
  have key (a : (pullback A).obj M ⟶ (pullback B).obj M)
      (b : (pullback A).obj N ⟶ (pullback B).obj N)
      (c : (pullback B).obj M ⟶ (pullback C).obj M)
      (d : (pullback B).obj N ⟶ (pullback C).obj N) :
      (δ (pullback A) M N ≫ (a ⊗ₘ b) ≫ μ (pullback B) M N) ≫
          (δ (pullback B) M N ≫ (c ⊗ₘ d) ≫ μ (pullback C) M N) =
        δ (pullback A) M N ≫ ((a ≫ c) ⊗ₘ (b ≫ d)) ≫ μ (pullback C) M N := by
    simp [Category.assoc]
  refine (key _ _ _ _).trans (Eq.trans ?_ e₀.symm)
  exact congrArg₂ (fun (a : (pullback A).obj M ⟶ (pullback C).obj M)
    (b : (pullback A).obj N ⟶ (pullback C).obj N) ↦
      δ (pullback A) M N ≫ (a ⊗ₘ b) ≫ μ (pullback C) M N) hφ hψ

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
          μ (pullback b) M N) d A A hr hb = 𝟙 _ := by
  refine (pullHom_δ_comp_tensorHom_comp_μ φ ψ d A A hr hb).trans ?_
  simp only [hφ, hψ]
  -- The identity in the pseudofunctor fibre is that in `T.Modules`; use the latter
  -- explicitly to apply monoidal coherence without unfolding the pullback functor.
  change δ (pullback A) M N ≫
    (𝟙 ((pullback A).obj M) ⊗ₘ 𝟙 ((pullback A).obj N)) ≫ μ (pullback A) M N =
      𝟙 ((pullback A).obj (M ⊗ N))
  simp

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
