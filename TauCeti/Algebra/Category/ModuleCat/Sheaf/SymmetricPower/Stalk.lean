/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.SymmetricPower.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk

/-!
# Stalks of symmetric powers of sheaves of modules

The stalk of a sheaf symmetric power `Symⁿ M` at `x` is the symmetric power `Symⁿ (M_x)` over the
ring stalk. The equivalence sends the germ of a sheafified symmetric tensor to its image under the
germ map, and it is natural in the module sheaf. It combines
`PresheafOfModules.symmetricPowerStalkEquiv` with invariance of stalks under sheafification.

## References

* [The Stacks Project, Lemma 17.21.2](https://stacks.math.columbia.edu/tag/01CH).
-/

public section

open CategoryTheory Opposite TopologicalSpace TopCat.Presheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule homogeneousSubmoduleMapₛₗ)

universe u

noncomputable section

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  (M : SheafOfModules.{u} (ringCatSheaf R)) (x : X) (n : ℕ)

/-- The stalk of the `n`-th symmetric power of a sheaf of modules is canonically the `n`-th
symmetric power of its stalk. -/
def symmetricPowerStalkEquiv :
    ↑(stalk ((symmetricPower R n).obj M).val.presheaf x) ≃ₗ[↑(stalk R.obj x)]
      homogeneousSubmodule ↑(stalk R.obj x) ↑(stalk M.val.presheaf x) n :=
  let e := PresheafOfModules.stalkLinearEquivCommRing (S := R.obj) x
    ((forget (ringCatSheaf R)).mapIso (symmetricPowerIso n M))
  let P := (PresheafOfModulesOfCommRing.symmetricPower n).obj M.val
  e ≪≫ₗ (P.sheafificationStalkEquiv R x).symm ≪≫ₗ M.val.symmetricPowerStalkEquiv x n

/-- The stalk equivalence sends the germ of the sheafification of a sectionwise symmetric tensor
`t` over `U` to the image of `t` under the germ map of `M` on `U`. -/
@[simp]
theorem symmetricPowerStalkEquiv_germ (U : Opens X) (hx : x ∈ U)
    (t : (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)).symmetricPower n) :
    dsimp% only [sheafCompose_obj_obj, PresheafOfModules.presheaf_obj_coe, Functor.comp_obj,
      CommRingCat.forgetToRingCat_obj, ObjectProperty.ι_obj, Functor.id_obj]
    (M.symmetricPowerStalkEquiv x n (germ ((symmetricPower R n).obj M).val.presheaf U x hx
      ((symmetricPowerIso n M).inv.val.app (op U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          ((PresheafOfModulesOfCommRing.symmetricPower n).obj M.val)).app (op U) t))) =
      homogeneousSubmoduleMapₛₗ (M.val.germSemilinear x U hx) n t) := by
  let P := (PresheafOfModulesOfCommRing.symmetricPower n).obj M.val
  let e := (forget (ringCatSheaf R)).mapIso (symmetricPowerIso n M)
  let s := ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app P).app
    (op U) t
  have h₁ := PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x e.hom U hx
    ((symmetricPowerIso n M).inv.val.app (op U) s)
  have h₂ : e.hom.app (op U) ((symmetricPowerIso n M).inv.val.app (op U) s) = s :=
    congr($((symmetricPowerIso n M).inv_hom_id).val.app (op U) s)
  have h₃ := (P.sheafificationStalkEquiv R x).symm_apply_eq.mpr
    (P.sheafificationStalkEquiv_germ R x U hx t).symm
  -- The factors of the composite are stated for different presentations of the same stalks
  -- (of `M`, of its underlying presheaf and of the sheafification), which `rw` does not
  -- identify, so each factor is evaluated by unification.
  refine (congrArg (M.val.symmetricPowerStalkEquiv x n) ?_).trans
    ((M.val.symmetricPowerStalkEquiv_apply x n _).trans
      (M.val.symmetricPowerStalkComparison_germ x n U hx t))
  -- The isomorphism `e` sends the germ of the preimage of `s` to the germ of `s`, which the
  -- inverse sheafification equivalence sends back to the germ of `t`.
  refine (LinearEquiv.trans_apply ..).trans
    ((congrArg (P.sheafificationStalkEquiv R x).symm ?_).trans h₃)
  exact (PresheafOfModules.stalkLinearEquivCommRing_apply x e _).trans (h₁.trans (congrArg _ h₂))

/-- The inverse stalk equivalence sends the image of a sectionwise symmetric tensor `t` over `U`
under the germ map to the germ of the sheafification of `t`. -/
@[simp]
theorem symmetricPowerStalkEquiv_symm_homogeneousSubmoduleMapₛₗ (U : Opens X) (hx : x ∈ U)
    (t : (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)).symmetricPower n) :
    dsimp% only [sheafCompose_obj_obj, ObjectProperty.ι_obj, Functor.comp_obj,
      CommRingCat.forgetToRingCat_obj]
    ((M.symmetricPowerStalkEquiv x n).symm
        (homogeneousSubmoduleMapₛₗ (M.val.germSemilinear x U hx) n t) =
      germ ((symmetricPower R n).obj M).val.presheaf U x hx
        ((symmetricPowerIso n M).inv.val.app (op U)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            ((PresheafOfModulesOfCommRing.symmetricPower n).obj M.val)).app (op U) t))) :=
  (M.symmetricPowerStalkEquiv x n).symm_apply_eq.mpr
    (M.symmetricPowerStalkEquiv_germ x n U hx t).symm

/-- The presheaf naturality of `PresheafOfModules.symmetricPowerStalkEquiv`, on the germ of a
sectionwise symmetric tensor `t` over `U`. -/
private theorem homogeneousSubmoduleMapₛₗ_germSemilinear_map_app
    {N : SheafOfModules.{u} (ringCatSheaf R)} (g : M ⟶ N) (U : Opens X) (hx : x ∈ U)
    (t : (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)).symmetricPower n) :
    homogeneousSubmoduleMapₛₗ (N.val.germSemilinear x U hx) n
        (((PresheafOfModulesOfCommRing.symmetricPower n).map g.val).app (op U) t) =
      homogeneousSubmoduleMapₛₗ (PresheafOfModules.stalkMapCommRing (S := R.obj) x g.val) n
        (homogeneousSubmoduleMapₛₗ (M.val.germSemilinear x U hx) n t) := by
  let P := (PresheafOfModulesOfCommRing.symmetricPower n).obj M.val
  let gP := (PresheafOfModulesOfCommRing.symmetricPower n).map g.val
  have hP := LinearMap.congr_fun
    (PresheafOfModules.symmetricPowerStalkEquiv_naturality M.val x n g.val)
    (germ P.presheaf U x hx t)
  -- The germ lemmas are stated for the presheaf `P`, `hP` for its underlying presheaf of
  -- additive groups, whose carriers `rw` does not identify.
  calc _ = N.val.symmetricPowerStalkEquiv x n
        (germ ((PresheafOfModulesOfCommRing.symmetricPower n).obj N.val).presheaf U x hx
          (gP.app (op U) t)) :=
      ((N.val.symmetricPowerStalkEquiv_apply x n _).trans
        (N.val.symmetricPowerStalkComparison_germ x n U hx _)).symm
    _ = N.val.symmetricPowerStalkEquiv x n
        (PresheafOfModules.stalkMapCommRing x gP (germ P.presheaf U x hx t)) :=
      congrArg _ (PresheafOfModules.stalkMapCommRing_germ x gP U hx t).symm
    _ = homogeneousSubmoduleMapₛₗ (PresheafOfModules.stalkMapCommRing (S := R.obj) x g.val) n
        (M.val.symmetricPowerStalkEquiv x n (germ P.presheaf U x hx t)) := hP
    _ = _ := congrArg _ ((M.val.symmetricPowerStalkEquiv_apply x n _).trans
        (M.val.symmetricPowerStalkComparison_germ x n U hx t))

/-- The symmetric-power stalk equivalence is natural in the module sheaf. -/
theorem symmetricPowerStalkEquiv_naturality
    {N : SheafOfModules.{u} (ringCatSheaf R)} (g : M ⟶ N) :
    (N.symmetricPowerStalkEquiv x n).toLinearMap ∘ₗ
        PresheafOfModules.stalkMapCommRing (S := R.obj) x ((symmetricPower R n).map g).val =
      homogeneousSubmoduleMapₛₗ (PresheafOfModules.stalkMapCommRing (S := R.obj) x g.val) n ∘ₗ
        (M.symmetricPowerStalkEquiv x n).toLinearMap := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨v, rfl⟩ := (M.symmetricPowerStalkEquiv x n).symm.surjective z
  obtain ⟨U, hx, t, rfl⟩ :=
    PresheafOfModules.exists_homogeneousSubmoduleMapₛₗ_germSemilinear_eq M.val x n v
  -- The composite carries the sheaf stalk module structure, the factors the presheaf one.
  change N.symmetricPowerStalkEquiv x n (PresheafOfModules.stalkMapCommRing (S := R.obj) x
      ((symmetricPower R n).map g).val ((M.symmetricPowerStalkEquiv x n).symm
        (homogeneousSubmoduleMapₛₗ (M.val.germSemilinear x U hx) n t))) =
    homogeneousSubmoduleMapₛₗ (PresheafOfModules.stalkMapCommRing (S := R.obj) x g.val) n
      (M.symmetricPowerStalkEquiv x n ((M.symmetricPowerStalkEquiv x n).symm
        (homogeneousSubmoduleMapₛₗ (M.val.germSemilinear x U hx) n t)))
  -- `rw` does not identify the sections of `P` with the homogeneous elements they are, so the
  -- steps are applied by unification: cancel `e ∘ e.symm` on the right, then compute the left
  -- side on the germ of the sheafification of `t`.
  refine Eq.trans ?_ (congrArg (homogeneousSubmoduleMapₛₗ
    (PresheafOfModules.stalkMapCommRing (S := R.obj) x g.val) n)
      ((M.symmetricPowerStalkEquiv x n).apply_symm_apply _)).symm
  refine (congrArg (fun w ↦ N.symmetricPowerStalkEquiv x n (PresheafOfModules.stalkMapCommRing
    (S := R.obj) x ((symmetricPower R n).map g).val w))
      (M.symmetricPowerStalkEquiv_symm_homogeneousSubmoduleMapₛₗ x n U hx t)).trans ?_
  refine (congrArg (N.symmetricPowerStalkEquiv x n)
    (PresheafOfModules.stalkMapCommRing_germ x _ U hx _)).trans ?_
  refine (congrArg (fun w ↦ N.symmetricPowerStalkEquiv x n
    (germ ((symmetricPower R n).obj N).val.presheaf U x hx w))
      (symmetricPower_map_val_app_unit n g (op U) t)).trans ?_
  exact (N.symmetricPowerStalkEquiv_germ x n U hx _).trans
    (homogeneousSubmoduleMapₛₗ_germSemilinear_map_app M x n g U hx t)

end SheafOfModules
