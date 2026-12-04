/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Pushout
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Family
public import TauCeti.CategoryTheory.Category.Cat
public import TauCeti.CategoryTheory.Sites.Descent.DescentToCoalgebra.Basic
public import Mathlib.Algebra.Category.Ring.Constructions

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

* `ModuleCat.isIso_of_isPushout_of_one_tmul`: along a pushout square of commutative rings, a module
  map `X ⊗_S M ⟶ P ⊗_Y M` with `1 ⊗ m ↦ 1 ⊗ m` is an isomorphism.
* `TauCeti.CommAlgCat.moduleAdjFamily_comp_forget₁_mapComp'_hom_app` and its `inv` version: the
  composition isomorphisms of `moduleAdjFamily R` at arbitrary factorizations are
  `ModuleCat.extendScalarsComp'`.
* `TauCeti.CommAlgCat.moduleAdjFamily_hasPullbackBaseChange`.
-/

public section

universe v u

open CategoryTheory Opposite Bicategory ModuleCat
open scoped ChangeOfRings TensorProduct

namespace ModuleCat

variable {S X Y P : Type u} [CommRing S] [CommRing X] [CommRing Y] [CommRing P]
  (F : S →+* X) (G : S →+* Y) (Pm : X →+* P) (Q : Y →+* P)

/-- Let `S → X`, `S → Y`, `X → P`, `Y → P` be a pushout square of commutative rings and `M` a
`Y`-module. A morphism of `X`-modules `X ⊗_S M ⟶ P ⊗_Y M` sending `1 ⊗ m` to `1 ⊗ m` is an
isomorphism: it agrees with `Algebra.IsPushout.cancelBaseChange`. -/
theorem isIso_of_isPushout_of_one_tmul (hw : Pm.comp F = Q.comp G)
    (h : IsPushout (CommRingCat.ofHom F) (CommRingCat.ofHom G) (CommRingCat.ofHom Pm)
      (CommRingCat.ofHom Q)) (M : ModuleCat.{u} Y)
    (φ : (extendScalars F).obj ((restrictScalars G).obj M) ⟶
      (restrictScalars Pm).obj ((extendScalars Q).obj M))
    (hφ : ∀ m : M, φ ((1 : X) ⊗ₜ[S, F] (show (restrictScalars G).obj M from m)) =
      (show (restrictScalars Pm).obj ((extendScalars Q).obj M) from (1 : P) ⊗ₜ[Y, Q] m)) :
    IsIso φ := by
  let _ : Algebra S X := F.toAlgebra
  let _ : Algebra S Y := G.toAlgebra
  let _ : Algebra X P := Pm.toAlgebra
  let _ : Algebra Y P := Q.toAlgebra
  let _ : Algebra S P := (Pm.comp F).toAlgebra
  have : IsScalarTower S X P := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower S Y P := IsScalarTower.of_algebraMap_eq (fun s ↦ congr($hw s))
  have : Algebra.IsPushout S X Y P := CommRingCat.isPushout_iff_isPushout.mp h
  let _ : Module S M := Module.compHom M G
  have : IsScalarTower S Y M := ⟨fun s y m ↦ mul_smul (G s) y m⟩
  let e := Algebra.IsPushout.cancelBaseChange S X Y P M
  have key : ∀ z, φ z = e.symm (show X ⊗[S] M from z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add e.symm a b).symm)
    | tmul x m =>
      let T := (extendScalars F).obj ((restrictScalars G).obj M)
      let U := (restrictScalars Pm).obj ((extendScalars Q).obj M)
      have h1 : (show T from x ⊗ₜ[S, F] m) =
          (show X from x) • (show T from (1 : X) ⊗ₜ[S, F] m) := by
        dsimp only
        erw [ExtendScalars.smul_tmul, mul_one]
        rfl
      have h4 : (show X from x) • (show U from (1 : P) ⊗ₜ[Y, Q] (show M from m)) =
          (show U from Pm x ⊗ₜ[Y, Q] (show M from m)) := by
        dsimp only
        erw [ExtendScalars.smul_tmul, mul_one]
        rfl
      have h2 : e.symm ((show X from x) ⊗ₜ[S] (show M from m)) = Pm x ⊗ₜ[Y] (show M from m) :=
        Algebra.IsPushout.cancelBaseChange_symm_tmul S X Y P M (show X from x) m
      have hc : φ (show T from x ⊗ₜ[S, F] m) = (show U from Pm x ⊗ₜ[Y, Q] (show M from m)) := by
       calc φ (show T from x ⊗ₜ[S, F] m)
          = φ ((show X from x) • (show T from (1 : X) ⊗ₜ[S, F] m)) := congrArg _ h1
        _ = (show X from x) • φ (show T from (1 : X) ⊗ₜ[S, F] m) := map_smul _ _ _
        _ = (show X from x) • (show U from (1 : P) ⊗ₜ[Y, Q] (show M from m)) := by
          rw [hφ m]
        _ = (show U from Pm x ⊗ₜ[Y, Q] (show M from m)) := h4
      exact hc.trans h2.symm
  rw [ConcreteCategory.isIso_iff_bijective]
  have : ⇑(ConcreteCategory.hom φ) = fun z ↦ e.symm (show X ⊗[S] M from z) := funext key
  rw [this]
  exact e.symm.bijective

end ModuleCat

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- The composition isomorphisms of `moduleAdjFamily R` at an arbitrary factorization
`f ≫ g = fg` are `ModuleCat.extendScalarsComp'` (hom part). -/
lemma moduleAdjFamily_comp_forget₁_mapComp'_hom_app
    {S T U : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ} (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U)
    (h : f ≫ g = fg) (N : ((moduleAdjFamily R).comp Adj.forget₁).obj S) :
    (((moduleAdjFamily R).comp Adj.forget₁).mapComp' f g fg h).hom.toNatTrans.app N =
      (extendScalarsComp' f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom
        fg.as.unop.unop.hom.toRingHom (by subst h; rfl)).hom.app N := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact (congrArg (fun e ↦ e.hom.app N)
    (extendScalarsComp'_rfl f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom)).symm

/-- The composition isomorphisms of `moduleAdjFamily R` at an arbitrary factorization
`f ≫ g = fg` are `ModuleCat.extendScalarsComp'` (inv part). -/
lemma moduleAdjFamily_comp_forget₁_mapComp'_inv_app
    {S T U : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ} (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U)
    (h : f ≫ g = fg) (N : ((moduleAdjFamily R).comp Adj.forget₁).obj S) :
    (((moduleAdjFamily R).comp Adj.forget₁).mapComp' f g fg h).inv.toNatTrans.app N =
      (extendScalarsComp' f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom
        fg.as.unop.unop.hom.toRingHom (by subst h; rfl)).inv.app N := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact (congrArg (fun e ↦ e.inv.app N)
    (extendScalarsComp'_rfl f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom)).symm

section

variable {P X Y S : (CommAlgCat.{v} R)ᵒᵖ} (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S)
    (hw : p ≫ f = q ≫ g) (M : ModuleCat.{v} Y.unop)

/-- The base change map of `moduleAdjFamily R` at a commutative square, as a morphism of
`ModuleCat`. -/
private noncomputable def baseChangeHom :
    (extendScalars f.unop.hom.toRingHom).obj ((restrictScalars g.unop.hom.toRingHom).obj M) ⟶
      (restrictScalars p.unop.hom.toRingHom).obj ((extendScalars q.unop.hom.toRingHom).obj M) :=
  (moduleAdjFamily R).descentBaseChangeApp p q f g hw M

/-- `baseChangeHom` unfolded: unit of `p^* ⊣ p_*`, the two composition isomorphisms and the
counit of `g^* ⊣ g_*`. -/
private lemma baseChangeHom_eq :
    baseChangeHom p q f g hw M =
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
  unfold baseChangeHom
  -- `M` is retyped as an object of the fibre so that the rewrites below are type-correct.
  have e := (moduleAdjFamily R).descentBaseChangeApp_eq p q f g hw
    (show ((moduleAdjFamily R).comp Adj.forget₁).obj (.mk (op Y)) from M)
  simp only [moduleAdjFamily_comp_forget₁_mapComp'_hom_app,
    moduleAdjFamily_comp_forget₁_mapComp'_inv_app] at e
  exact e

/-- The base change map sends `1 ⊗ m` to `1 ⊗ m`. -/
private lemma baseChangeHom_one_tmul (m : M) :
    baseChangeHom p q f g hw M ((1 : X.unop) ⊗ₜ[S.unop, f.unop.hom.toRingHom]
      (show (restrictScalars g.unop.hom.toRingHom).obj M from m)) =
      (show (restrictScalars p.unop.hom.toRingHom).obj ((extendScalars q.unop.hom.toRingHom).obj M)
        from (1 : P.unop) ⊗ₜ[Y.unop, q.unop.hom.toRingHom] m) := by
  rw [baseChangeHom_eq]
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
      p.unop.hom.toRingHom q.unop.hom.toRingHom (by ext x; exact congr($(h.w).unop.hom x)) hP.flip M
      (baseChangeHom p q f g h.w M) (baseChangeHom_one_tmul p q f g h.w M)
  exact Cat.Hom₂.isIso_of_isIso_app _

end TauCeti.CommAlgCat
