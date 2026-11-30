/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Pullback.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior powers commute with pullback of sheaves of modules

For every morphism of ringed spaces `(f, φ) : (Y, 𝒪_Y) → (X, 𝒪_X)` and every `n : ℕ`, the
canonical comparison `f^* (⋀ⁿ M) ⟶ ⋀ⁿ (f^* M)` (`SheafOfModules.pullbackExteriorPowerComparison`
applied to `SheafOfModules.pullbackPushforwardAdjunction φ`) is an isomorphism for every sheaf of
`𝒪_X`-modules `M`, without quasi-coherence, finiteness, or flatness hypotheses.

On stalks at `y ∈ Y`, using the stalk equivalences for pullback
(`TauCeti.SheafOfModules.pullbackStalkEquiv`) and for exterior powers
(`SheafOfModules.exteriorPowerStalkEquiv`), the stalk map identifies with the canonical
scalar-extension isomorphism
`𝒪_{Y,y} ⊗_{𝒪_{X,f(y)}} ⋀ⁿ M_{f(y)} ≃ ⋀ⁿ (𝒪_{Y,y} ⊗_{𝒪_{X,f(y)}} M_{f(y)})`
from `TauCeti.exteriorPower.equivBaseChange` and `LinearEquiv.exteriorPower`. Since every stalk map
is bijective, the comparison is an isomorphism.

## Main declarations

* `SheafOfModules.pullbackExteriorPowerComparison_stalk`: computes the stalk map of the
  pullback exterior-power comparison at any point `y : Y`.
* `SheafOfModules.isIso_pullbackExteriorPowerComparison`: the comparison
  `pullbackExteriorPowerComparison (pullbackPushforwardAdjunction φ) n` is an isomorphism.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct
open TauCeti.SheafOfModules (ringCatSheaf stalkAlgebra pullbackStalkEquiv
  pullbackStalkEquiv_tmul_germ pullbackUnitApp)

universe u

namespace SheafOfModules

noncomputable section

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))
  [(pushforward.{u} φ).IsRightAdjoint]
  (M : SheafOfModules.{u} (ringCatSheaf 𝒪X))

private def pullbackExteriorPowerStalkSource (y : Y) (n : ℕ) :
    letI := stalkAlgebra φ y
    ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) ⊗[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
      (⋀[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]^n ↑(TopCat.Presheaf.stalk M.val.presheaf (f y)))
      ≃ₗ[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)]
        ↑(TopCat.Presheaf.stalk ((pullback φ).obj ((exteriorPower 𝒪X n).obj M)).val.presheaf y) :=
  letI := stalkAlgebra φ y
  (M.exteriorPowerStalkEquiv (f y) n).symm.baseChange _ _ ≪≫ₗ
    pullbackStalkEquiv φ ((exteriorPower 𝒪X n).obj M) y

private def pullbackExteriorPowerStalkTarget (y : Y) (n : ℕ) :
    letI := stalkAlgebra φ y
    ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) ⊗[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
      (⋀[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]^n ↑(TopCat.Presheaf.stalk M.val.presheaf (f y)))
      ≃ₗ[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)]
        ⋀[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)]^n
          ↑(TopCat.Presheaf.stalk ((pullback φ).obj M).val.presheaf y) :=
  letI := stalkAlgebra φ y
  (TauCeti.exteriorPower.equivBaseChange ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) n).symm.trans
    ((pullbackStalkEquiv φ M y).exteriorPower n)

private lemma pullbackExteriorPowerStalk_germ (y : Y) (n : ℕ)
    (U : Opens X) (hy : f y ∈ U)
    (s : Fin n → PresheafOfModulesOfCommRing.obj (R := 𝒪X.obj) M.val (op U)) :
    letI := stalkAlgebra φ y
    (((pullback φ).obj M).exteriorPowerStalkEquiv y n).toLinearMap
      (PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
        ((pullbackExteriorPowerComparison (pullbackPushforwardAdjunction.{u} φ) n).app M).val
        (pullbackExteriorPowerStalkSource φ M y n (1 ⊗ₜ
          exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)) n
            (fun i ↦ TopCat.Presheaf.germ M.val.presheaf U (f y) hy (s i))))) =
      pullbackExteriorPowerStalkTarget φ M y n (1 ⊗ₜ
        exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)) n
          (fun i ↦ TopCat.Presheaf.germ M.val.presheaf U (f y) hy (s i))) := by
  let := stalkAlgebra φ y
  let A := ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))
  let B := ↑(TopCat.Presheaf.stalk 𝒪Y.obj y)
  let c := PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
    ((pullbackExteriorPowerComparison (pullbackPushforwardAdjunction.{u} φ) n).app M).val
  -- First reduce the left-hand side via the exterior stalk inverse, the pullback stalk
  -- equivalence, the stalk map of the comparison, and its action on unit-wedge sections.
  have h1 : (M.exteriorPowerStalkEquiv (f y) n).symm
      (exteriorPower.ιMulti A n
        (fun i ↦ TopCat.Presheaf.germ M.val.presheaf U (f y) hy (s i))) =
      TopCat.Presheaf.germ ((exteriorPower 𝒪X n).obj M).val.presheaf U (f y) hy
        ((exteriorPowerIso n M).inv.val.app (op U)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf 𝒪X).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val)).app (op U)
              (ModuleCat.exteriorPower.mk
                (M := PresheafOfModulesOfCommRing.obj (R := 𝒪X.obj) M.val (op U)) s))) :=
    M.exteriorPowerStalkEquiv_symm_ιMulti_germ (f y) n U hy s
  have h2 : pullbackExteriorPowerStalkSource φ M y n
      (1 ⊗ₜ exteriorPower.ιMulti A n
        (fun i ↦ TopCat.Presheaf.germ M.val.presheaf U (f y) hy (s i))) =
      TopCat.Presheaf.germ ((pullback φ).obj ((exteriorPower 𝒪X n).obj M)).val.presheaf
        ((Opens.map f).obj U) y hy
        (pullbackUnitApp φ ((exteriorPower 𝒪X n).obj M) U
          ((exteriorPowerIso n M).inv.val.app (op U)
            (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf 𝒪X).obj)).unit.app
              ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val)).app (op U)
                (ModuleCat.exteriorPower.mk
                  (M := PresheafOfModulesOfCommRing.obj (R := 𝒪X.obj) M.val (op U)) s)))) := by
    change pullbackStalkEquiv φ ((exteriorPower 𝒪X n).obj M) y
      (1 ⊗ₜ (M.exteriorPowerStalkEquiv (f y) n).symm _) = _
    rw [h1]
    exact (pullbackStalkEquiv_tmul_germ φ ((exteriorPower 𝒪X n).obj M) y 1 U hy _).trans
      (one_smul B _)
  have h3 : c (pullbackExteriorPowerStalkSource φ M y n
      (1 ⊗ₜ exteriorPower.ιMulti A n
        (fun i ↦ TopCat.Presheaf.germ M.val.presheaf U (f y) hy (s i)))) =
      TopCat.Presheaf.germ ((exteriorPower 𝒪Y n).obj ((pullback φ).obj M)).val.presheaf
        ((Opens.map f).obj U) y hy
        ((exteriorPowerIso n ((pullback φ).obj M)).inv.val.app (op ((Opens.map f).obj U))
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf 𝒪Y).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower n).obj ((pullback φ).obj M).val)).app
              (op ((Opens.map f).obj U))
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := 𝒪Y.obj) ((pullback φ).obj M).val
                (op ((Opens.map f).obj U)))
              (fun i ↦ pullbackUnitApp φ M U (s i))))) := by
    rw [h2]
    refine (PresheafOfModules.stalkMapCommRing_germ (S := 𝒪Y.obj) y _
      ((Opens.map f).obj U) hy _).trans ?_
    exact congrArg (fun t ↦ TopCat.Presheaf.germ
        ((exteriorPower 𝒪Y n).obj ((pullback φ).obj M)).val.presheaf ((Opens.map f).obj U) y hy t)
      (pullbackExteriorPowerComparison_app_val_app_unit_mk (pullbackPushforwardAdjunction.{u} φ)
        n M (op U) s)
  have h4 : (((pullback φ).obj M).exteriorPowerStalkEquiv y n).toLinearMap
      (c (pullbackExteriorPowerStalkSource φ M y n
        (1 ⊗ₜ exteriorPower.ιMulti A n
          (fun i ↦ TopCat.Presheaf.germ M.val.presheaf U (f y) hy (s i))))) =
      exteriorPower.ιMulti B n
        (fun i ↦ TopCat.Presheaf.germ ((pullback φ).obj M).val.presheaf
          ((Opens.map f).obj U) y hy (pullbackUnitApp φ M U (s i))) := by
    dsimp only [LinearEquiv.coe_toLinearMap]
    rw [h3, exteriorPowerStalkEquiv_apply]
    exact ((pullback φ).obj M).exteriorPowerStalkComparison_germ_unit_mk y n
      ((Opens.map f).obj U) hy _
  -- On the right-hand side, compute the base-change equivalence and the induced equivalence on
  -- exterior powers at `1 ⊗ₜ ιMulti`.
  have h5 : pullbackExteriorPowerStalkTarget φ M y n
      (1 ⊗ₜ exteriorPower.ιMulti A n
        (fun i ↦ TopCat.Presheaf.germ M.val.presheaf U (f y) hy (s i))) =
      exteriorPower.ιMulti B n
        (fun i ↦ TopCat.Presheaf.germ ((pullback φ).obj M).val.presheaf
          ((Opens.map f).obj U) y hy (pullbackUnitApp φ M U (s i))) := by
    change ((pullbackStalkEquiv φ M y).exteriorPower n)
      ((TauCeti.exteriorPower.equivBaseChange ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) n).symm
        (1 ⊗ₜ[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
          exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)) n
            (fun i ↦ TopCat.Presheaf.germ M.val.presheaf U (f y) hy (s i)))) = _
    rw [TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul,
      LinearEquiv.exteriorPower_apply_ιMulti]
    congr 1
    funext i
    exact (pullbackStalkEquiv_tmul_germ φ M y 1 U hy (s i)).trans (one_smul B _)
  exact h4.trans h5.symm

/-- On stalks, the pullback exterior-power comparison acts by extending scalars on exterior
powers along `𝒪_{X,f(y)} → 𝒪_{Y,y}`, read through the canonical stalk equivalences. -/
theorem pullbackExteriorPowerComparison_stalk (y : Y) (n : ℕ) :
    letI := stalkAlgebra φ y
    (((pullback φ).obj M).exteriorPowerStalkEquiv y n).toLinearMap ∘ₗ
      PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
        ((pullbackExteriorPowerComparison (pullbackPushforwardAdjunction.{u} φ) n).app M).val ∘ₗ
      ((M.exteriorPowerStalkEquiv (f y) n).symm.baseChange _ _ ≪≫ₗ
        pullbackStalkEquiv φ ((exteriorPower 𝒪X n).obj M) y).toLinearMap =
      ((TauCeti.exteriorPower.equivBaseChange ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) n).symm.trans
        ((pullbackStalkEquiv φ M y).exteriorPower n)).toLinearMap := by
  let := stalkAlgebra φ y
  change (((pullback φ).obj M).exteriorPowerStalkEquiv y n).toLinearMap ∘ₗ
      PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
        ((pullbackExteriorPowerComparison (pullbackPushforwardAdjunction.{u} φ) n).app M).val ∘ₗ
      (pullbackExteriorPowerStalkSource φ M y n).toLinearMap =
    (pullbackExteriorPowerStalkTarget φ M y n).toLinearMap
  let A := ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))
  let B := ↑(TopCat.Presheaf.stalk 𝒪Y.obj y)
  let T := ⋀[B]^n ↑(TopCat.Presheaf.stalk ((pullback φ).obj M).val.presheaf y)
  let : Module A T := Module.compHom T (algebraMap A B)
  let : IsScalarTower A B T := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  apply (LinearMap.liftBaseChangeEquiv B).symm.injective
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  obtain ⟨U, _, hy, s, hs⟩ :=
    TopCat.Presheaf.exists_le_germ_eq_family M.val.presheaf v (V := ⊤) (by trivial)
  rw [← funext hs]
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.liftBaseChangeEquiv_symm_apply,
    LinearMap.comp_apply]
  exact pullbackExteriorPowerStalk_germ φ M y n U hy s

/-- Exterior powers commute with pullback of arbitrary sheaves of modules along any morphism of
ringed spaces: the canonical comparison
`SheafOfModules.pullbackExteriorPowerComparison (SheafOfModules.pullbackPushforwardAdjunction φ) n`
is an isomorphism. -/
instance isIso_pullbackExteriorPowerComparison (n : ℕ) :
    IsIso (pullbackExteriorPowerComparison (pullbackPushforwardAdjunction.{u} φ) n) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  suffices IsIso ((toSheaf (ringCatSheaf 𝒪Y)).map
      ((pullbackExteriorPowerComparison (pullbackPushforwardAdjunction.{u} φ) n).app M)) by
    exact isIso_of_reflects_iso _ (toSheaf (ringCatSheaf 𝒪Y))
  rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  intro y
  apply (PresheafOfModules.bijective_stalkMapCommRing_iff_isIso (S := 𝒪Y.obj) y
    ((pullbackExteriorPowerComparison (pullbackPushforwardAdjunction.{u} φ) n).app M).val).mp
  let eSource := pullbackExteriorPowerStalkSource φ M y n
  let eTarget := ((pullback φ).obj M).exteriorPowerStalkEquiv y n
  let eEquiv := pullbackExteriorPowerStalkTarget φ M y n
  have hfn : ⇑eTarget ∘
      (⇑(PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
        ((pullbackExteriorPowerComparison (pullbackPushforwardAdjunction.{u} φ) n).app M).val) ∘
        ⇑eSource) = ⇑eEquiv :=
    congrArg DFunLike.coe (pullbackExteriorPowerComparison_stalk φ M y n)
  exact (Function.Bijective.of_comp_iff _ eSource.bijective).mp
    ((eTarget.bijective.of_comp_iff' _).mp (hfn ▸ eEquiv.bijective))

end

end SheafOfModules
