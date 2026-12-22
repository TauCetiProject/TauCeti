/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Pushout
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Pushout
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Family
public import TauCeti.CategoryTheory.Category.Cat
public import TauCeti.CategoryTheory.Sites.Descent.DescentToCoalgebra.Basic

/-!
# Base change for the module pseudofunctor

For a pullback square `p ≫ f = q ≫ g` in the affine test category `(CommAlgCat R)ᵒᵖ`, that is a
pushout square of algebras `S → X, S → Y, X → P, Y → P`, the base change map
`f^* g_* M ⟶ p_* q^* M` of `moduleAdjFamily R` is the map `X ⊗_S M ⟶ P ⊗_Y M`,
`x ⊗ m ↦ p(x) ⊗ m`. Since `P` is the tensor product `X ⊗_S Y`, this map is an isomorphism
(Mathlib's `Algebra.IsPushout.cancelBaseChange`), so `moduleAdjFamily R` satisfies
`Pseudofunctor.HasPullbackBaseChange` (`TauCeti.CommAlgCat.moduleAdjFamily_hasPullbackBaseChange`).
This is the input needed to read descent data for modules as coalgebras.

## Main declarations

* `TauCeti.CommAlgCat.moduleAdjFamily_descentBaseChangeApp_eq`: the base change map written with
  the unit and counit of extension and restriction of scalars and `ModuleCat.extendScalarsComp'`.
* `TauCeti.CommAlgCat.moduleAdjFamily_descentBaseChangeApp_one_tmul`: it sends `1 ⊗ m` to `1 ⊗ m`.
* `TauCeti.CommAlgCat.moduleAdjFamily_hasPullbackBaseChange`, using
  `ModuleCat.isIso_of_isPushout_of_one_tmul`.
-/

public section

universe v u

open CategoryTheory Opposite Bicategory ModuleCat
open scoped ChangeOfRings TensorProduct


namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

section

variable {P X Y S : (CommAlgCat.{v} R)ᵒᵖ} (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S)
    (hw : p ≫ f = q ≫ g) (M : ModuleCat.{v} Y.unop)

/-- The base change map of `moduleAdjFamily R` at a commutative square `p ≫ f = q ≫ g`, written
with modules: the unit of extension and restriction along `p`, the two composition isomorphisms
`ModuleCat.extendScalarsComp'` and the counit of extension and restriction along `g`. -/
lemma moduleAdjFamily_descentBaseChangeApp_eq :
    (moduleAdjFamily R).descentBaseChangeApp p q f g hw M =
      (extendRestrictScalarsAdj p.unop.hom.toRingHom).unit.app
        ((extendScalars f.unop.hom.toRingHom).obj ((restrictScalars g.unop.hom.toRingHom).obj M)) ≫
        (restrictScalars p.unop.hom.toRingHom).map
          ((extendScalarsComp' f.unop.hom.toRingHom p.unop.hom.toRingHom
            (p ≫ f).unop.hom.toRingHom rfl).inv.app
              ((restrictScalars g.unop.hom.toRingHom).obj M)) ≫
        (restrictScalars p.unop.hom.toRingHom).map
          ((extendScalarsComp' g.unop.hom.toRingHom q.unop.hom.toRingHom
            (p ≫ f).unop.hom.toRingHom (by rw [hw]; rfl)).hom.app
              ((restrictScalars g.unop.hom.toRingHom).obj M)) ≫
        (restrictScalars p.unop.hom.toRingHom).map
          ((extendScalars q.unop.hom.toRingHom).map
            ((extendRestrictScalarsAdj g.unop.hom.toRingHom).counit.app M)) := by
  -- `M` is retyped as an object of the fibre so that the rewrites below are type-correct.
  have e := (moduleAdjFamily R).descentBaseChangeApp_def p q f g hw
    (show ((moduleAdjFamily R).comp Adj.forget₁).obj (.mk (op Y)) from M)
  simp only [moduleAdjFamily_comp_forget₁_mapComp'_hom_app,
    moduleAdjFamily_comp_forget₁_mapComp'_inv_app] at e
  exact e

/-- The base change map of `moduleAdjFamily R` sends `1 ⊗ m` to `1 ⊗ m`. -/
-- The `show` fixes the source and target as modules: as fibres of `moduleAdjFamily R` they carry
-- no `ModuleCat` coercion to functions.
lemma moduleAdjFamily_descentBaseChangeApp_one_tmul (m : M) :
    ModuleCat.Hom.hom (show (extendScalars f.unop.hom.toRingHom).obj
        ((restrictScalars g.unop.hom.toRingHom).obj M) ⟶
        (restrictScalars p.unop.hom.toRingHom).obj ((extendScalars q.unop.hom.toRingHom).obj M) from
      (moduleAdjFamily R).descentBaseChangeApp p q f g hw M)
      ((1 : X.unop) ⊗ₜ[S.unop, f.unop.hom.toRingHom]
        (show (restrictScalars g.unop.hom.toRingHom).obj M from m)) =
      (show (restrictScalars p.unop.hom.toRingHom).obj ((extendScalars q.unop.hom.toRingHom).obj M)
        from (1 : P.unop) ⊗ₜ[Y.unop, q.unop.hom.toRingHom] m) := by
  dsimp only
  rw [moduleAdjFamily_descentBaseChangeApp_eq]
  have hA := extendScalarsComp'_inv_app_one_tmul f.unop.hom.toRingHom p.unop.hom.toRingHom
    (p ≫ f).unop.hom.toRingHom rfl ((restrictScalars g.unop.hom.toRingHom).obj M) m
  have hB := extendScalarsComp'_hom_app_one_tmul g.unop.hom.toRingHom q.unop.hom.toRingHom
    (p ≫ f).unop.hom.toRingHom (by rw [hw]; rfl) ((restrictScalars g.unop.hom.toRingHom).obj M) m
  have hC := extendRestrictScalarsAdj_counit_app_apply_one_tmul g.unop.hom.toRingHom M m
  -- The unit sends `z` to `1 ⊗ z`, and restriction of scalars does not change maps, so the
  -- composite evaluates to the following nested application; the `erw`s cross the definitional
  -- equalities between the module structures of extended and restricted modules.
  change ConcreteCategory.hom ((extendScalars q.unop.hom.toRingHom).map
      ((extendRestrictScalarsAdj g.unop.hom.toRingHom).counit.app M))
    (ConcreteCategory.hom ((extendScalarsComp' g.unop.hom.toRingHom q.unop.hom.toRingHom
      (p ≫ f).unop.hom.toRingHom (by rw [hw]; rfl)).hom.app
        ((restrictScalars g.unop.hom.toRingHom).obj M))
    (ConcreteCategory.hom ((extendScalarsComp' f.unop.hom.toRingHom p.unop.hom.toRingHom
      (p ≫ f).unop.hom.toRingHom rfl).inv.app ((restrictScalars g.unop.hom.toRingHom).obj M))
      ((1 : P.unop) ⊗ₜ[X.unop, p.unop.hom.toRingHom]
        ((1 : X.unop) ⊗ₜ[S.unop, f.unop.hom.toRingHom]
          (show (restrictScalars g.unop.hom.toRingHom).obj M from m))))) = _
  dsimp only
  erw [hA, hB, ExtendScalars.map_tmul, hC]
  rfl

end

/-- The module pseudofunctor `moduleAdjFamily R` satisfies base change along pullback squares of
the affine test category, that is, along pushouts of commutative `R`-algebras. -/
theorem moduleAdjFamily_hasPullbackBaseChange : (moduleAdjFamily R).HasPullbackBaseChange := by
  intro P X Y S p q f g h
  have hP := CommAlgCat.isPushout_forget₂ h.unop
  have (M : ((moduleAdjFamily R).obj (.mk (op Y))).obj) :
      IsIso (((moduleAdjFamily R).descentBaseChangeMap p q f g h.w).toNatTrans.app M) := by
    rw [Pseudofunctor.descentBaseChangeMap_app]
    exact ModuleCat.isIso_of_isPushout_of_one_tmul f.unop.hom.toRingHom g.unop.hom.toRingHom
      p.unop.hom.toRingHom q.unop.hom.toRingHom hP.flip M
      ((moduleAdjFamily R).descentBaseChangeApp p q f g h.w M)
      (moduleAdjFamily_descentBaseChangeApp_one_tmul p q f g h.w M)
  exact Cat.Hom₂.isIso_of_isIso_app _

end TauCeti.CommAlgCat
