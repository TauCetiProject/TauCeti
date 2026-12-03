/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Pullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Localization

/-!
# Pullback commutes with symmetric powers on ringed spaces

Let `(f, φ) : (Y, 𝒪_Y) → (X, 𝒪_X)` be a morphism of ringed spaces and `M` an `𝒪_X`-module. On
the stalk at `y ∈ Y`, the canonical comparison `f^* Symⁿ M ⟶ Symⁿ f^* M` is the scalar-extension
isomorphism `𝒪_{Y,y} ⊗ Symⁿ (M_{f(y)}) ≅ Symⁿ (𝒪_{Y,y} ⊗ M_{f(y)})` of
`IsBaseChange.symmetricPowerEquiv`, read through `SheafOfModules.symmetricPowerStalkEquiv` and
`TauCeti.SheafOfModules.pullbackStalkEquiv`. Since stalks detect isomorphisms, the comparison is
an isomorphism in every degree, for every sheaf of modules: no quasi-coherence or finiteness
hypothesis is needed.

## Main declaration

* `SheafOfModules.isIso_pullbackSymmetricPowerComparison`: the symmetric-power pullback
  comparison along a morphism of ringed spaces is a natural isomorphism.

## References

* [The Stacks Project, Lemma 17.21.3](https://stacks.math.columbia.edu/tag/01CI).
-/

public section

open CategoryTheory Opposite TopologicalSpace TopCat.Presheaf
open TauCeti.SheafOfModules (ringCatSheaf stalkAlgebra pullbackStalkEquiv
  pullbackStalkEquiv_tmul_germ)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct

universe u

noncomputable section

namespace SheafOfModules

variable {X Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf R ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf S))
  (M : SheafOfModules.{u} (ringCatSheaf R)) (n : ℕ)

-- Give the presheaf construction the opens functor explicitly: the sheaf pushforward
-- hides it behind the projection to the underlying presheaf.
local instance : (pushforward.{u} φ).IsRightAdjoint := by
  have := PresheafOfModules.instIsRightAdjointPushforward (F := Opens.map f) φ.hom
  infer_instance

/-- The map `M_{f(y)} → (f^* M)_y`, `m ↦ 1 ⊗ m`, semilinear along the stalk map of `(f, φ)`. -/
private def stalkSemilinear (y : Y) :
    ↑(stalk M.val.presheaf (f y)) →ₛₗ[(TauCeti.SheafOfModules.ringStalkMap φ y).hom]
      ↑(stalk ((pullback φ).obj M).val.presheaf y) :=
  letI := stalkAlgebra φ y
  { toFun m := pullbackStalkEquiv φ M y (1 ⊗ₜ m)
    map_add' m m' := by rw [TensorProduct.tmul_add, map_add]
    map_smul' a m := by
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ↑(stalk S.obj y) a, map_smul]
      rfl }

private theorem stalkSemilinear_germ (y : Y) (U : Opens X) (hy : f y ∈ U)
    (m : M.val.obj (op U)) :
    stalkSemilinear φ M y (germ M.val.presheaf U (f y) hy m) =
      germ ((pullback φ).obj M).val.presheaf ((Opens.map f).obj U) y hy
        (TauCeti.SheafOfModules.pullbackUnitApp φ M U m) :=
  letI := stalkAlgebra φ y
  (pullbackStalkEquiv_tmul_germ φ M y 1 U hy m).trans (one_smul _ _)

/-- The stalk map of the symmetric-power pullback comparison, on the pullback of the germ of a
sheafified symmetric tensor `t`, is the map of symmetric algebras induced by `m ↦ 1 ⊗ m` applied
to the image of `t` in the symmetric algebra of the stalk. -/
private theorem pullbackSymmetricPowerComparison_stalk_one_tmul (y : Y)
    (U : Opens X) (hy : f y ∈ U)
    (t : (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)).symmetricPower n) :
    letI := stalkAlgebra φ y
    (((pullback φ).obj M).symmetricPowerStalkEquiv y n
      (PresheafOfModules.stalkMapCommRing (S := S.obj) y
        ((pullbackSymmetricPowerComparison (pullbackPushforwardAdjunction φ) n).app M).val
        (pullbackStalkEquiv φ ((symmetricPower R n).obj M) y
          (1 ⊗ₜ (M.symmetricPowerStalkEquiv (f y) n).symm
            (homogeneousSubmoduleMapₛₗ (M.val.germSemilinear (f y) U hy) n t))))).val =
      SymmetricAlgebra.mapₛₗ (stalkSemilinear φ M y)
        (SymmetricAlgebra.mapₛₗ (M.val.germSemilinear (f y) U hy) t.val) := by
  let := stalkAlgebra φ y
  rw [symmetricPowerStalkEquiv_symm_homogeneousSubmoduleMapₛₗ]
  erw [pullbackStalkEquiv_tmul_germ, one_smul, PresheafOfModules.stalkMapCommRing_germ]
  have h := pullbackSymmetricPowerComparison_app_val_app_unit
    (pullbackPushforwardAdjunction φ) n M (op U) t
  refine (congrArg (fun z ↦ (((pullback φ).obj M).symmetricPowerStalkEquiv y n
    (germ ((symmetricPower S n).obj ((pullback φ).obj M)).val.presheaf
      ((Opens.map f).obj U) y hy z)).val) h).trans ?_
  refine (congrArg Subtype.val (((pullback φ).obj M).symmetricPowerStalkEquiv_germ y n
    ((Opens.map f).obj U) hy _)).trans ?_
  rw [TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply,
    TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply]
  refine SymmetricAlgebra.mapₛₗ_mapₛₗ_eq _ _ _ _ (fun r ↦ ?_) (fun m ↦ ?_) t.val
  · exact (TauCeti.SheafOfModules.ringStalkMap_germ φ y U hy r).symm
  · exact (PresheafOfModules.germSemilinear_apply _ _ _ _ _).trans
      ((stalkSemilinear_germ φ M y U hy m).symm.trans (congrArg (stalkSemilinear φ M y)
        (PresheafOfModules.germSemilinear_apply _ _ _ _ _).symm))

/-- The stalk computation of `pullbackSymmetricPowerComparison_stalk_one_tmul`, for a pure
tensor `a ⊗ v` with an arbitrary coefficient `a`. -/
private theorem pullbackSymmetricPowerComparison_stalk_tmul (y : Y) (a : ↑(stalk S.obj y))
    (U : Opens X) (hy : f y ∈ U)
    (t : (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)).symmetricPower n) :
    letI := stalkAlgebra φ y
    (((pullback φ).obj M).symmetricPowerStalkEquiv y n
      (PresheafOfModules.stalkMapCommRing (S := S.obj) y
        ((pullbackSymmetricPowerComparison (pullbackPushforwardAdjunction φ) n).app M).val
        (pullbackStalkEquiv φ ((symmetricPower R n).obj M) y
          ((M.symmetricPowerStalkEquiv (f y) n).symm.baseChange _ _ _ _
            (a ⊗ₜ homogeneousSubmoduleMapₛₗ (M.val.germSemilinear (f y) U hy) n t))))).val =
      a • SymmetricAlgebra.mapₛₗ (stalkSemilinear φ M y)
        (SymmetricAlgebra.mapₛₗ (M.val.germSemilinear (f y) U hy) t.val) := by
  let := stalkAlgebra φ y
  let e := pullbackStalkEquiv φ ((symmetricPower R n).obj M) y
  let e' := ((pullback φ).obj M).symmetricPowerStalkEquiv y n
  let d := PresheafOfModules.stalkMapCommRing (S := S.obj) y
    ((pullbackSymmetricPowerComparison (pullbackPushforwardAdjunction φ) n).app M).val
  let w := (M.symmetricPowerStalkEquiv (f y) n).symm
    (homogeneousSubmoduleMapₛₗ (M.val.germSemilinear (f y) U hy) n t)
  have ha : a ⊗ₜ[↑(stalk R.obj (f y))] w = a • (1 ⊗ₜ w) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  -- All three maps are linear over `𝒪_{Y,y}`, which reduces to the coefficient `1`.
  refine (congrArg (fun z ↦ (e' (d (e z))).val)
    ((LinearEquiv.baseChange_tmul ..).trans ha)).trans ?_
  refine (congrArg (fun z ↦ (e' (d z)).val) (e.map_smul a _)).trans ?_
  refine (congrArg (fun z ↦ (e' z).val) (d.map_smul a _)).trans ?_
  exact (congrArg Subtype.val (e'.map_smul a _)).trans
    (congrArg (a • ·) (pullbackSymmetricPowerComparison_stalk_one_tmul φ M n y U hy t))

/-- The stalk calculation gives invertibility at each module sheaf. -/
private theorem isIso_pullbackSymmetricPowerComparison_app :
    IsIso ((pullbackSymmetricPowerComparison (pullbackPushforwardAdjunction φ) n).app M) := by
  let c := (pullbackSymmetricPowerComparison (pullbackPushforwardAdjunction φ) n).app M
  apply (isIso_iff_forall_bijective_stalkMap (R := ringCatSheaf S) c).mpr
  intro y
  let := stalkAlgebra φ y
  let A : Type u := ↑(stalk R.obj (f y))
  let B : Type u := ↑(stalk S.obj y)
  let N : Type u := ↑(stalk ((pullback φ).obj M).val.presheaf y)
  let : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  -- The stalk of `f^* M` is the scalar extension of the stalk of `M`.
  let g : ↑(stalk M.val.presheaf (f y)) →ₗ[A] N :=
    { toFun := stalkSemilinear φ M y
      map_add' := map_add _
      map_smul' := (stalkSemilinear φ M y).map_smulₛₗ }
  have hg : IsBaseChange B g := IsBaseChange.of_equiv (pullbackStalkEquiv φ M y) fun _ ↦ rfl
  let e := (M.symmetricPowerStalkEquiv (f y) n).symm.baseChange A B _ _ ≪≫ₗ
    pullbackStalkEquiv φ ((symmetricPower R n).obj M) y
  let e' := ((pullback φ).obj M).symmetricPowerStalkEquiv y n
  let d := PresheafOfModules.stalkMapCommRing (S := S.obj) y c.val
  -- Under the stalk identifications, the comparison is the scalar extension of `Symⁿ`.
  have h (z : B ⊗[A] homogeneousSubmodule A ↑(stalk M.val.presheaf (f y)) n) :
      e' (d (e z)) = hg.symmetricPowerEquiv n z := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [map_add, map_add, map_add, map_add, hz, hz']
    | tmul a v =>
      obtain ⟨U, hy, t, rfl⟩ :=
        PresheafOfModules.exists_homogeneousSubmoduleMapₛₗ_germSemilinear_eq M.val (f y) n v
      refine Subtype.ext ((pullbackSymmetricPowerComparison_stalk_tmul φ M n y a U hy t).trans ?_)
      refine Eq.trans ?_ (IsBaseChange.coe_symmetricPowerEquiv_tmul hg n
        (stalkSemilinear φ M y) (fun _ ↦ rfl) a _).symm
      exact congrArg (a • SymmetricAlgebra.mapₛₗ (stalkSemilinear φ M y) ·)
        (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply _ n t).symm
  have hb : Function.Bijective (⇑e' ∘ ⇑d ∘ ⇑e) := by
    rw [show ⇑e' ∘ ⇑d ∘ ⇑e = ⇑(hg.symmetricPowerEquiv n) from funext h]
    exact (hg.symmetricPowerEquiv n).bijective
  have hd : Function.Bijective d :=
    (EquivLike.comp_bijective _ e').mp ((EquivLike.bijective_comp e _).mp hb)
  rw [PresheafOfModules.coe_stalkMapCommRing] at hd
  exact hd

/-- The canonical symmetric-power pullback comparison on a ringed space is a natural
isomorphism in every degree, for every sheaf of modules (Stacks Project, Tag 01CI). -/
instance isIso_pullbackSymmetricPowerComparison :
    IsIso (pullbackSymmetricPowerComparison (pullbackPushforwardAdjunction φ) n) := by
  have (M : SheafOfModules.{u} (ringCatSheaf R)) :
      IsIso ((pullbackSymmetricPowerComparison (pullbackPushforwardAdjunction φ) n).app M) :=
    isIso_pullbackSymmetricPowerComparison_app φ M n
  exact NatIso.isIso_of_isIso_app _

end SheafOfModules
