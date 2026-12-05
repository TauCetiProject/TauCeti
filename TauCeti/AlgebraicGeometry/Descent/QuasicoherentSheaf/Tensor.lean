/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom

/-!
# Tensor products of morphisms under descent restriction

Restriction for the module pullback pseudofunctor commutes with tensoring morphisms
between pulled-back modules.
-/

public section

open CategoryTheory MonoidalCategory Pseudofunctor.LocallyDiscreteOpToCat
open TauCeti.AlgebraicGeometry.Descent

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}} (a : Y ⟶ X) {M₁ M₂ N₁ N₂ : X.Modules}

/-- Restriction of a tensor of morphisms of pulled-back modules tensors the restricted morphisms. -/
lemma pullHom_tensorPullbackHom
    (m : (pullback a).obj M₁ ⟶ (pullback a).obj M₂)
    (n : (pullback a).obj N₁ ⟶ (pullback a).obj N₂)
    (b : Z ⟶ Y) (c : Z ⟶ X) (hc : b ≫ a = c) :
    pullHom (F := modulesPseudofunctor)
      (M₁ := (M₁ ⊗ N₁ : X.Modules)) (M₂ := (M₂ ⊗ N₂ : X.Modules))
      (f₁ := a) (f₂ := a) (tensorPullbackHom a m n) b c c hc hc =
      tensorPullbackHom c
        (pullHom (F := modulesPseudofunctor) (M₁ := M₁) (M₂ := M₂) (f₁ := a) (f₂ := a)
          m b c c hc hc)
        (pullHom (F := modulesPseudofunctor) (M₁ := N₁) (M₂ := N₂) (f₁ := a) (f₂ := a)
          n b c c hc hc) := by
  subst c
  rw [modulesPseudofunctor_pullHom, modulesPseudofunctor_pullHom,
    modulesPseudofunctor_pullHom]
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_inv, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id, Category.id_comp]
  rw [pullback_map_tensorPullbackHom_comp, Iso.inv_hom_id_app_assoc]

end AlgebraicGeometry.Scheme.Modules
