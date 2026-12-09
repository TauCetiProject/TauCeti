/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Coherence of exterior powers under pullback

The canonical exterior-power comparison respects the identity and composition isomorphisms
of module pullback. These equations concern the actual mate of the pushforward comparison,
not a separately chosen isomorphism. They require no quasicoherence or finiteness hypotheses.
Consequently the comparison also respects the identification of pullbacks along equal morphisms
(`TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_congr`), and around a commutative
square `g_X ≫ f = f' ≫ g_Y` the comparisons along its two sides agree
(`TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp_comm`).

The pushforward equations are checked on sheafified wedges of local sections; the pullback
equations follow from Mathlib's conjugacy of the canonical pullback and pushforward comparisons
by `CategoryTheory.Adjunction.app_comp_map_app_eq_app_of_mateEquiv` and
`CategoryTheory.Adjunction.app_comp_map_app_eq_app_comp_map_app_comp_app_of_mateEquiv`.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.16.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y Z : Scheme.{u}}

/-- The exterior-power comparison for identity pushforward agrees with the canonical
identification of identity pushforward. -/
@[reassoc]
theorem pushforwardExteriorPowerComparison_id (n : ℕ) (M : X.Modules) :
    (SheafOfModules.pushforwardExteriorPowerComparison (S := X.sheaf) (R := X.sheaf)
      (𝟙 X : X ⟶ X).toRingCatSheafHom n).app M ≫
        (Scheme.Modules.pushforwardId X).hom.app
          ((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M) =
      (_root_.SheafOfModules.exteriorPower X.sheaf n).map
        ((Scheme.Modules.pushforwardId X).hom.app M) := by
  apply SheafOfModules.exteriorPower_hom_ext n
    ((Scheme.Modules.pushforward (𝟙 X)).obj M)
  intro U m
  -- Identity pushforward and its comparison act identically on sections.
  erw [_root_.SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ModuleCat.comp_apply]
  erw [SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
      (S := X.sheaf) (R := X.sheaf) (𝟙 X : X ⟶ X).toRingCatSheafHom n M U m,
    _root_.SheafOfModules.exteriorPower_map_val_app_mk (R := X.sheaf)]
  rfl

/-- The exterior-power comparison for composite pushforward is the composite of the two
successive comparisons, through the canonical pushforward composition isomorphism. -/
@[reassoc]
theorem pushforwardExteriorPowerComparison_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (M : X.Modules) :
    (SheafOfModules.pushforwardExteriorPowerComparison (S := Z.sheaf) (R := Y.sheaf)
        g.toRingCatSheafHom n).app ((Scheme.Modules.pushforward f).obj M) ≫
        (Scheme.Modules.pushforward g).map
          ((SheafOfModules.pushforwardExteriorPowerComparison (S := Y.sheaf) (R := X.sheaf)
            f.toRingCatSheafHom n).app M) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app
          ((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M) =
      (_root_.SheafOfModules.exteriorPower Z.sheaf n).map
          ((Scheme.Modules.pushforwardComp f g).hom.app M) ≫
        (SheafOfModules.pushforwardExteriorPowerComparison (S := Z.sheaf) (R := X.sheaf)
          (f ≫ g : X ⟶ Z).toRingCatSheafHom n).app M := by
  apply SheafOfModules.exteriorPower_hom_ext (R := Z.sheaf) n
    ((Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f).obj M))
  intro U m
  -- Display evaluation of the composites: rewriting their projections searches through the
  -- scheme-module wrappers, whereas composition on sections is ordinary function composition.
  change ((Scheme.Modules.pushforwardComp f g).hom.app
      ((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M)).val.app U
      (((Scheme.Modules.pushforward g).map
        ((SheafOfModules.pushforwardExteriorPowerComparison (S := Y.sheaf) (R := X.sheaf)
          f.toRingCatSheafHom n).app M)).val.app U
        (((SheafOfModules.pushforwardExteriorPowerComparison (S := Z.sheaf) (R := Y.sheaf)
          g.toRingCatSheafHom n).app ((Scheme.Modules.pushforward f).obj M)).val.app U _)) =
    ((SheafOfModules.pushforwardExteriorPowerComparison (S := Z.sheaf) (R := X.sheaf)
      (f ≫ g : X ⟶ Z).toRingCatSheafHom n).app M).val.app U
      (((_root_.SheafOfModules.exteriorPower Z.sheaf n).map
        ((Scheme.Modules.pushforwardComp f g).hom.app M)).val.app U _)
  erw [SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (S := Z.sheaf) (R := Y.sheaf) g.toRingCatSheafHom n
    ((Scheme.Modules.pushforward f).obj M)]
  erw [SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (S := Y.sheaf) (R := X.sheaf) f.toRingCatSheafHom n M]
  erw [_root_.SheafOfModules.exteriorPower_map_val_app_mk (R := Z.sheaf)]
  erw [SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (S := Z.sheaf) (R := X.sheaf) (f ≫ g : X ⟶ Z).toRingCatSheafHom n M]
  rfl

/-- The exterior-power comparison along the identity is induced by the canonical identity
isomorphism of module pullback. -/
@[simp, reassoc]
theorem pullbackExteriorPowerComparison_id (n : ℕ) (M : X.Modules) :
    (Scheme.Modules.pullbackExteriorPowerComparison (𝟙 X) n).app M ≫
        (_root_.SheafOfModules.exteriorPower X.sheaf n).map
          ((Scheme.Modules.pullbackId X).hom.app M) =
      (Scheme.Modules.pullbackId X).hom.app
        ((_root_.SheafOfModules.exteriorPower X.sheaf n).obj M) := by
  let W : X.Modules ⥤ X.Modules := _root_.SheafOfModules.exteriorPower X.sheaf n
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)
  let c : TwoSquare W _ _ W := Scheme.Modules.pullbackExteriorPowerComparison (𝟙 X) n
  let q : TwoSquare (Scheme.Modules.pushforward (𝟙 X)) W W (Scheme.Modules.pushforward (𝟙 X)) :=
    SheafOfModules.pushforwardExteriorPowerComparison (S := X.sheaf) (R := X.sheaf)
      (𝟙 X : X ⟶ X).toRingCatSheafHom n
  have hcq : mateEquiv adj adj c = q :=
    Scheme.Modules.mateEquiv_pullbackExteriorPowerComparison (𝟙 X) n
  -- The typed endofunctor `W` avoids repeatedly reconstructing the scheme's sheaf category.
  exact adj.app_comp_map_app_eq_app_of_mateEquiv (Scheme.Modules.pullbackId X).hom
    (Scheme.Modules.pushforwardId X) (Scheme.Modules.conjugateEquiv_pullbackId_hom X) c q hcq
    (pushforwardExteriorPowerComparison_id n) M

/-- The exterior-power comparison for a composite agrees with the two successive comparisons,
using the canonical composition isomorphism of module pullback. -/
@[reassoc]
theorem pullbackExteriorPowerComparison_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (M : Z.Modules) :
    (Scheme.Modules.pullbackExteriorPowerComparison (f ≫ g) n).app M ≫
        (_root_.SheafOfModules.exteriorPower X.sheaf n).map
          ((Scheme.Modules.pullbackComp f g).inv.app M) =
      (Scheme.Modules.pullbackComp f g).inv.app
          ((_root_.SheafOfModules.exteriorPower Z.sheaf n).obj M) ≫
        (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullbackExteriorPowerComparison g n).app M) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison f n).app
          ((Scheme.Modules.pullback g).obj M) := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction g
  let B := Scheme.Modules.pullbackPushforwardAdjunction f
  let C := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let W₁ : Z.Modules ⥤ Z.Modules := _root_.SheafOfModules.exteriorPower Z.sheaf n
  let W₂ : Y.Modules ⥤ Y.Modules := _root_.SheafOfModules.exteriorPower Y.sheaf n
  let W₃ : X.Modules ⥤ X.Modules := _root_.SheafOfModules.exteriorPower X.sheaf n
  let c₁ : TwoSquare W₁ _ _ W₂ := Scheme.Modules.pullbackExteriorPowerComparison g n
  let c₂ : TwoSquare W₂ _ _ W₃ := Scheme.Modules.pullbackExteriorPowerComparison f n
  let c₃ : TwoSquare W₁ _ _ W₃ := Scheme.Modules.pullbackExteriorPowerComparison (f ≫ g) n
  let q₁ : TwoSquare (Scheme.Modules.pushforward g) W₂ W₁ (Scheme.Modules.pushforward g) :=
    SheafOfModules.pushforwardExteriorPowerComparison (S := Z.sheaf) (R := Y.sheaf)
      g.toRingCatSheafHom n
  let q₂ : TwoSquare (Scheme.Modules.pushforward f) W₃ W₂ (Scheme.Modules.pushforward f) :=
    SheafOfModules.pushforwardExteriorPowerComparison (S := Y.sheaf) (R := X.sheaf)
      f.toRingCatSheafHom n
  let q₃ : TwoSquare (Scheme.Modules.pushforward (f ≫ g)) W₃ W₁
      (Scheme.Modules.pushforward (f ≫ g)) :=
    SheafOfModules.pushforwardExteriorPowerComparison (S := Z.sheaf) (R := X.sheaf)
      (f ≫ g : X ⟶ Z).toRingCatSheafHom n
  have h₁ : mateEquiv A A c₁ = q₁ :=
    Scheme.Modules.mateEquiv_pullbackExteriorPowerComparison g n
  have h₂ : mateEquiv B B c₂ = q₂ :=
    Scheme.Modules.mateEquiv_pullbackExteriorPowerComparison f n
  have h₃ : mateEquiv C C c₃ = q₃ :=
    Scheme.Modules.mateEquiv_pullbackExteriorPowerComparison (f ≫ g) n
  exact A.app_comp_map_app_eq_app_comp_map_app_comp_app_of_mateEquiv B C
    (Scheme.Modules.pullbackComp f g).inv (Scheme.Modules.pushforwardComp f g).hom
    (Scheme.Modules.conjugateEquiv_pullbackComp_inv f g)
    c₁ c₂ c₃ q₁ q₂ q₃ h₁ h₂ h₃ (pushforwardExteriorPowerComparison_comp f g n) M

section CommSq

variable {X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g_X : X' ⟶ X} {g_Y : Y' ⟶ Y}

/-- The exterior-power comparison commutes with the identification of pullbacks along equal
morphisms. -/
theorem pullbackExteriorPowerComparison_congr {a b : X' ⟶ X} (e : a = b) (p : ℕ)
    (M : X.Modules) :
    (Scheme.Modules.pullbackExteriorPowerComparison a p).app M ≫
        (SheafOfModules.exteriorPower X'.sheaf p).map
          ((Scheme.Modules.pullbackCongr e).hom.app M) =
      (Scheme.Modules.pullbackCongr e).hom.app ((SheafOfModules.exteriorPower X.sheaf p).obj M) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison b p).app M := by
  subst e
  -- `pullbackCongr rfl` is the identity. Restate the goal with the exterior power as an
  -- endofunctor of `X'.Modules`, so that `Functor.map_id` applies to it.
  let W : X'.Modules ⥤ X'.Modules := SheafOfModules.exteriorPower X'.sheaf p
  change _ ≫ W.map (𝟙 _) = 𝟙 _ ≫ _
  rw [W.map_id, Category.comp_id, Category.id_comp]

open Scheme.Modules in
/-- Around a commutative square `g_X ≫ f = f' ≫ g_Y`, the exterior-power comparisons along the two
sides agree, up to the identifications of iterated pullbacks. -/
theorem pullbackExteriorPowerComparison_comp_comm (w : g_X ≫ f = f' ≫ g_Y) (p : ℕ)
    (M : Y.Modules) :
    (pullback g_X).map ((pullbackExteriorPowerComparison f p).app M) ≫
        (pullbackExteriorPowerComparison g_X p).app ((pullback f).obj M) ≫
        (SheafOfModules.exteriorPower X'.sheaf p).map ((pullbackComp g_X f).hom.app M) ≫
        (SheafOfModules.exteriorPower X'.sheaf p).map ((pullbackCongr w).hom.app M) ≫
        (SheafOfModules.exteriorPower X'.sheaf p).map ((pullbackComp f' g_Y).inv.app M) =
      (pullbackComp g_X f).hom.app ((SheafOfModules.exteriorPower Y.sheaf p).obj M) ≫
        (pullbackCongr w).hom.app ((SheafOfModules.exteriorPower Y.sheaf p).obj M) ≫
        (pullbackComp f' g_Y).inv.app ((SheafOfModules.exteriorPower Y.sheaf p).obj M) ≫
        (pullback f').map ((pullbackExteriorPowerComparison g_Y p).app M) ≫
        (pullbackExteriorPowerComparison f' p).app ((pullback g_Y).obj M) := by
  -- Name the functors and comparison maps with their types in the categories of modules on
  -- schemes, so that all composites below are taken there and can be rewritten.
  let WX : X.Modules ⥤ X.Modules := SheafOfModules.exteriorPower X.sheaf p
  let WY : Y.Modules ⥤ Y.Modules := SheafOfModules.exteriorPower Y.sheaf p
  let WY' : Y'.Modules ⥤ Y'.Modules := SheafOfModules.exteriorPower Y'.sheaf p
  let W : X'.Modules ⥤ X'.Modules := SheafOfModules.exteriorPower X'.sheaf p
  let cf : (pullback f).obj (WY.obj M) ⟶ WX.obj ((pullback f).obj M) :=
    (pullbackExteriorPowerComparison f p).app M
  let cgX : (pullback g_X).obj (WX.obj ((pullback f).obj M)) ⟶
      W.obj ((pullback g_X).obj ((pullback f).obj M)) :=
    (pullbackExteriorPowerComparison g_X p).app ((pullback f).obj M)
  let cgY : (pullback g_Y).obj (WY.obj M) ⟶ WY'.obj ((pullback g_Y).obj M) :=
    (pullbackExteriorPowerComparison g_Y p).app M
  let cf' : (pullback f').obj (WY'.obj ((pullback g_Y).obj M)) ⟶
      W.obj ((pullback f').obj ((pullback g_Y).obj M)) :=
    (pullbackExteriorPowerComparison f' p).app ((pullback g_Y).obj M)
  let c₁ : (pullback (g_X ≫ f)).obj (WY.obj M) ⟶ W.obj ((pullback (g_X ≫ f)).obj M) :=
    (pullbackExteriorPowerComparison (g_X ≫ f) p).app M
  let c₂ : (pullback (f' ≫ g_Y)).obj (WY.obj M) ⟶ W.obj ((pullback (f' ≫ g_Y)).obj M) :=
    (pullbackExteriorPowerComparison (f' ≫ g_Y) p).app M
  have A1 : c₁ ≫ W.map ((pullbackComp g_X f).inv.app M) =
      (pullbackComp g_X f).inv.app (WY.obj M) ≫ (pullback g_X).map cf ≫ cgX :=
    pullbackExteriorPowerComparison_comp g_X f p M
  have A2 : c₁ ≫ W.map ((pullbackCongr w).hom.app M) =
      (pullbackCongr w).hom.app (WY.obj M) ≫ c₂ :=
    pullbackExteriorPowerComparison_congr w p M
  have A3 : c₂ ≫ W.map ((pullbackComp f' g_Y).inv.app M) =
      (pullbackComp f' g_Y).inv.app (WY.obj M) ≫ (pullback f').map cgY ≫ cf' :=
    pullbackExteriorPowerComparison_comp f' g_Y p M
  have A1' : (pullback g_X).map cf ≫ cgX =
      (pullbackComp g_X f).hom.app (WY.obj M) ≫ c₁ ≫ W.map ((pullbackComp g_X f).inv.app M) := by
    rw [A1, Iso.hom_inv_id_app_assoc]
  -- Restate the goal with the named maps, whose composites are taken in `X'.Modules`.
  change (pullback g_X).map cf ≫ cgX ≫ W.map ((pullbackComp g_X f).hom.app M) ≫
      W.map ((pullbackCongr w).hom.app M) ≫ W.map ((pullbackComp f' g_Y).inv.app M) =
    (pullbackComp g_X f).hom.app (WY.obj M) ≫ (pullbackCongr w).hom.app (WY.obj M) ≫
      (pullbackComp f' g_Y).inv.app (WY.obj M) ≫ (pullback f').map cgY ≫ cf'
  rw [reassoc_of% A1', ← W.map_comp_assoc, Iso.inv_hom_id_app, W.map_id, Category.id_comp,
    reassoc_of% A2, A3]

end CommSq

end

end TauCeti.AlgebraicGeometry
