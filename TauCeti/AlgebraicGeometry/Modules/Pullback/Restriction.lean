/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Restriction of sections along an open immersion

The restriction adjunction transports a section through its pushforward description.
The structure sheaf map transposes to the canonical restriction unit isomorphism.
The comparison of restriction with pullback identifies transposes along the two adjunctions, and
transposes along `f^* ⊣ f_*` are compared through equalities of their data.
-/

public section

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- Along an open immersion `j`, the isomorphism `j^* M ≅ M|_X ≅ N` obtained from `e : M|_X ≅ N` is
the transpose of `x : M ⟶ j_* N` along `j^* ⊣ j_*` if `e` is its transpose along the restriction
adjunction. -/
theorem restrictFunctorIsoPullback_symm_app_trans_hom {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] {M : Y.Modules} {N : X.Modules} (e : M.restrict j ≅ N)
    (x : M ⟶ (pushforward j).obj N) (he : e.hom = ((restrictAdjunction j).homEquiv M N).symm x) :
    ((restrictFunctorIsoPullback j).symm.app M ≪≫ e).hom =
      ((pullbackPushforwardAdjunction j).homEquiv M N).symm x := by
  rw [Iso.trans_hom, he, ← restrictFunctorIsoPullback_hom_app_comp_homEquiv_symm]
  exact ((restrictFunctorIsoPullback j).app M).inv_hom_id_assoc _

/-- Transposes along `f^* ⊣ f_*` of equal morphisms with equal data are equal. -/
theorem pullbackPushforwardAdjunction_homEquiv_symm_heq {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {M : Y.Modules} {M' : Y'.Modules} {N : X.Modules} {N' : X'.Modules}
    {x : M ⟶ (pushforward f).obj N} {x' : M' ⟶ (pushforward f').obj N'}
    (hX : X = X') (hY : Y = Y') (hf : f ≍ f') (hM : M ≍ M') (hN : N ≍ N') (hx : x ≍ x') :
    ((pullbackPushforwardAdjunction f).homEquiv M N).symm x ≍
      ((pullbackPushforwardAdjunction f').homEquiv M' N').symm x' := by
  subst hX hY
  cases hf
  cases hM
  cases hN
  cases hx
  rfl

/-- A transpose along `f^* ⊣ f_*` is an isomorphism if a transpose of an equal morphism with equal
data is. This transports invertibility between different categories of modules, which the equality
of transposes alone does not do. -/
theorem isIso_pullbackPushforwardAdjunction_homEquiv_symm_congr {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {M : Y.Modules} {M' : Y'.Modules} {N : X.Modules} {N' : X'.Modules}
    {x : M ⟶ (pushforward f).obj N} {x' : M' ⟶ (pushforward f').obj N'}
    (h : IsIso (((pullbackPushforwardAdjunction f).homEquiv M N).symm x))
    (hX : X = X') (hY : Y = Y') (hf : f ≍ f') (hM : M ≍ M') (hN : N ≍ N') (hx : x ≍ x') :
    IsIso (((pullbackPushforwardAdjunction f').homEquiv M' N').symm x') := by
  subst hX hY
  cases hf
  cases hM
  cases hN
  cases hx
  exact h

/-- The transpose of the structure sheaf map is the restriction unit isomorphism. -/
@[simp] theorem restrictAdjunction_homEquiv_symm_unitToPushforwardObjUnit
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] :
    ((Scheme.Modules.restrictAdjunction j).homEquiv (𝟙_ Y.Modules)
      (𝟙_ X.Modules)).symm (SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom) =
      (Scheme.Modules.restrictUnitIso j).hom := by
  refine (Scheme.Modules.restrictFunctorIsoPullback_hom_app_comp_homEquiv_symm j
    (M := 𝟙_ Y.Modules) (N := 𝟙_ X.Modules) _).symm.trans ?_
  refine Eq.trans (congrArg (_ ≫ ·) ((Equiv.symm_apply_eq _).2
    (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom j).symm)) ?_
  exact Scheme.Modules.restrictFunctorIsoPullback_unit j

/-- A section restricts to a given local section if their images agree under an adjoint
pair of comparison maps whose restriction is invertible. -/
theorem restrictUnitIso_inv_comp_restrictFunctor_map_eq {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] {M : Y.Modules} {N : X.Modules}
    (p : M ⟶ (Scheme.Modules.pushforward j).obj N)
    (e : M.restrict j ≅ N)
    (he : e.hom = ((Scheme.Modules.restrictAdjunction j).homEquiv _ _).symm p)
    (x : 𝟙_ Y.Modules ⟶ M) (y : 𝟙_ X.Modules ⟶ M.restrict j)
    (h : x ≫ p = SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward j).map (y ≫ e.hom)) :
    (Scheme.Modules.restrictUnitIso j).inv ≫ (Scheme.Modules.restrictFunctor j).map x = y := by
  apply (cancel_mono e.hom).mp
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) he)).trans ?_
  refine (congrArg (_ ≫ ·) ((Scheme.Modules.restrictAdjunction j).homEquiv_naturality_left_symm
    x p).symm).trans ?_
  refine (congrArg (_ ≫ ·) (congrArg _ h)).trans ?_
  refine (congrArg (_ ≫ ·) ((Scheme.Modules.restrictAdjunction j).homEquiv_naturality_right_symm
    (X := 𝟙_ Y.Modules) (Y := 𝟙_ X.Modules) _ _)).trans ?_
  have hu := restrictAdjunction_homEquiv_symm_unitToPushforwardObjUnit j
  exact (congrArg (_ ≫ ·) (congrArg (· ≫ _) hu)).trans (Iso.inv_hom_id_assoc _ _)

end AlgebraicGeometry.Scheme.Modules
