/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk

/-!
# Exterior powers and stalks of sheaves of modules

For a sheaf of modules `M` over a sheaf of commutative rings `R` on a topological space `X`, the
stalk of the `n`-th exterior power `(⋀ⁿ M)_x` at `x : X` is canonically linearly equivalent over
the ring stalk `R_x` to the `n`-th exterior power `⋀[R_x]^n M_x` of the stalk `M_x`, without any
finite-generation or quasi-coherence hypothesis.

The comparison composes the sectionwise stalk comparison
`PresheafOfModules.exteriorPowerStalkComparison` with the inverse of
`PresheafOfModules.sheafificationStalkEquiv` and the stalk map of the defining identification
`SheafOfModules.exteriorPowerIso`.

## Main declarations

* `SheafOfModules.exteriorPowerStalkComparison`: the canonical `R_x`-linear map
  `(⋀ⁿ M)_x →ₗ[R_x] ⋀[R_x]^n M_x`;
* `SheafOfModules.exteriorPowerStalkComparison_apply`: its description as the composite above;
* `SheafOfModules.exteriorPowerStalkComparison_germ_unit_mk`: its value on the germ of a
  sheafified wedge;
* `SheafOfModules.exteriorPowerStalkEquiv`: the comparison as an `R_x`-linear equivalence;
* `SheafOfModules.exteriorPowerStalkEquiv_symm_ιMulti_germ`: its inverse on a wedge of germs;
* `SheafOfModules.exteriorPowerStalk_hom_ext`: maps out of `(⋀ⁿ M)_x` are determined on germs
  of sheafified wedges;
* `SheafOfModules.exteriorPowerStalkEquiv_naturality`: naturality in `M`.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

noncomputable section

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  (M : SheafOfModules.{u} (ringCatSheaf R)) (x : X) (n : ℕ)

/-- The canonical linear map from the stalk of the `n`-th exterior power of a sheaf of modules
to the `n`-th exterior power of its stalk, over the ring stalk. -/
def exteriorPowerStalkComparison :
    ↑(TopCat.Presheaf.stalk ((exteriorPower R n).obj M).val.presheaf x) →ₗ[
      ↑(TopCat.Presheaf.stalk R.obj x)]
      ⋀[↑(TopCat.Presheaf.stalk R.obj x)]^n ↑(TopCat.Presheaf.stalk M.val.presheaf x) :=
  (PresheafOfModules.exteriorPowerStalkComparison M.val x n).comp
    ((((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val).sheafificationStalkEquiv
      R x).symm.toLinearMap.comp
        (PresheafOfModules.stalkMapCommRing (S := R.obj) x (exteriorPowerIso n M).hom.val))

/-- The exterior stalk comparison is the sectionwise comparison, applied after transporting along
`exteriorPowerIso` and identifying the stalk of the sheafification with the original stalk. -/
theorem exteriorPowerStalkComparison_apply
    (s : ↑(TopCat.Presheaf.stalk ((exteriorPower R n).obj M).val.presheaf x)) :
    M.exteriorPowerStalkComparison x n s =
      PresheafOfModules.exteriorPowerStalkComparison M.val x n
        ((((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val).sheafificationStalkEquiv
          R x).symm
            (PresheafOfModules.stalkMapCommRing (S := R.obj) x
              (exteriorPowerIso n M).hom.val s)) :=
  (rfl)

/-- The exterior stalk comparison sends the germ of a sheafified wedge `m₁ ∧ ⋯ ∧ mₙ`,
transported along `exteriorPowerIso`, to the wedge of the germs of `m₁, …, mₙ`. -/
@[simp]
theorem exteriorPowerStalkComparison_germ_unit_mk (U : Opens X) (hx : x ∈ U)
    (m : Fin n → PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)) :
    dsimp% only [PresheafOfModules.presheaf_obj_coe, Functor.id_obj,
      sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (M.exteriorPowerStalkComparison x n
      (TopCat.Presheaf.germ ((exteriorPower R n).obj M).val.presheaf U x hx
        ((exteriorPowerIso n M).inv.val.app (op U)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val)).app (op U)
              (ModuleCat.exteriorPower.mk
                (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)) m)))) =
      exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk R.obj x) n
        (fun i ↦ TopCat.Presheaf.germ M.val.presheaf U x hx (m i))) := by
  rw [exteriorPowerStalkComparison_apply]
  -- `M.val` lives over `(ringCatSheaf R).obj`, while the presheaf germ lemmas use
  -- `R.obj ⋙ forget₂ CommRingCat RingCat`, which agrees after unfolding `ringCatSheaf`.
  erw [PresheafOfModules.stalkMapCommRing_germ,
    ((evaluation _ (op U)).mapIso (exteriorPowerIso n M)).inv_hom_id_apply,
    PresheafOfModules.sheafificationStalkEquiv_symm_germ_unit,
    PresheafOfModules.exteriorPowerStalkComparison_germ_mk]
  rfl

/-- The canonical exterior stalk comparison is bijective for arbitrary sheaves of modules. -/
theorem exteriorPowerStalkComparison_bijective :
    Function.Bijective (M.exteriorPowerStalkComparison x n) := by
  unfold exteriorPowerStalkComparison
  have hpres : Function.Bijective (PresheafOfModules.exteriorPowerStalkComparison M.val x n) := by
    have hfn : ⇑(PresheafOfModules.exteriorPowerStalkComparison M.val x n) =
        ⇑(PresheafOfModules.exteriorPowerStalkEquiv M.val x n) :=
      funext fun t ↦ (PresheafOfModules.exteriorPowerStalkEquiv_apply M.val x n t).symm
    exact hfn ▸ (PresheafOfModules.exteriorPowerStalkEquiv M.val x n).bijective
  apply hpres.comp
  apply (((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val).sheafificationStalkEquiv
    R x).symm.bijective.comp
  have : IsIso (exteriorPowerIso n M).hom.val :=
    inferInstanceAs (IsIso ((forget _).map (exteriorPowerIso n M).hom))
  exact (PresheafOfModules.bijective_stalkMapCommRing_iff_isIso
    (S := R.obj) x (exteriorPowerIso n M).hom.val).mpr inferInstance

/-- The stalk of the `n`-th exterior power of a sheaf of modules is canonically the `n`-th
exterior power of its stalk over the ring stalk. Its forward map is
`exteriorPowerStalkComparison`. -/
def exteriorPowerStalkEquiv :
    ↑(TopCat.Presheaf.stalk ((exteriorPower R n).obj M).val.presheaf x) ≃ₗ[
      ↑(TopCat.Presheaf.stalk R.obj x)]
      ⋀[↑(TopCat.Presheaf.stalk R.obj x)]^n ↑(TopCat.Presheaf.stalk M.val.presheaf x) :=
  LinearEquiv.ofBijective (M.exteriorPowerStalkComparison x n)
    (M.exteriorPowerStalkComparison_bijective x n)

/-- The exterior stalk equivalence is the canonical comparison. -/
@[simp]
theorem exteriorPowerStalkEquiv_apply
    (t : ↑(TopCat.Presheaf.stalk ((exteriorPower R n).obj M).val.presheaf x)) :
    M.exteriorPowerStalkEquiv x n t = M.exteriorPowerStalkComparison x n t :=
  (rfl)

/-- The inverse exterior stalk equivalence sends a wedge of germs to the germ of the
sheafified wedge of representatives on a common neighbourhood. -/
@[simp]
theorem exteriorPowerStalkEquiv_symm_ιMulti_germ (U : Opens X) (hx : x ∈ U)
    (m : Fin n → PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)) :
    dsimp% only [PresheafOfModules.presheaf_obj_coe, Functor.id_obj,
      sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((M.exteriorPowerStalkEquiv x n).symm
      (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk R.obj x) n
        (fun i ↦ TopCat.Presheaf.germ M.val.presheaf U x hx (m i))) =
      TopCat.Presheaf.germ ((exteriorPower R n).obj M).val.presheaf U x hx
        ((exteriorPowerIso n M).inv.val.app (op U)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val)).app (op U)
              (ModuleCat.exteriorPower.mk
                (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)) m)))) := by
  apply (M.exteriorPowerStalkEquiv x n).symm_apply_eq.mpr
  exact (M.exteriorPowerStalkComparison_germ_unit_mk x n U hx m).symm

/-- Linear maps out of the stalk of a sheaf exterior power are determined on germs of
sheafified wedges of local sections. -/
theorem exteriorPowerStalk_hom_ext {T : Type*} [AddCommGroup T]
    [Module ↑(TopCat.Presheaf.stalk R.obj x) T]
    {f g : ↑(TopCat.Presheaf.stalk ((exteriorPower R n).obj M).val.presheaf x) →ₗ[
      ↑(TopCat.Presheaf.stalk R.obj x)] T}
    (h : ∀ (U : Opens X) (hx : x ∈ U)
      (m : Fin n → PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)),
      f (TopCat.Presheaf.germ ((exteriorPower R n).obj M).val.presheaf U x hx
        ((exteriorPowerIso n M).inv.val.app (op U)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val)).app (op U)
              (ModuleCat.exteriorPower.mk
                (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)) m)))) =
      g (TopCat.Presheaf.germ ((exteriorPower R n).obj M).val.presheaf U x hx
        ((exteriorPowerIso n M).inv.val.app (op U)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val)).app (op U)
              (ModuleCat.exteriorPower.mk
                (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)) m))))) :
    f = g := by
  apply (LinearMap.cancel_right (M.exteriorPowerStalkEquiv x n).symm.surjective).mp
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  obtain ⟨U, _, hx, m, hs⟩ :=
    TopCat.Presheaf.exists_le_germ_eq_family M.val.presheaf v (V := ⊤) (by trivial)
  rw [← funext hs]
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [M.exteriorPowerStalkEquiv_symm_ιMulti_germ x n U hx m]
  exact h U hx m

/-- The exterior stalk equivalence is natural in the sheaf of modules. -/
theorem exteriorPowerStalkEquiv_naturality
    {N : SheafOfModules.{u} (ringCatSheaf R)} (f : M ⟶ N) :
    (N.exteriorPowerStalkEquiv x n).toLinearMap.comp
        (PresheafOfModules.stalkMapCommRing (S := R.obj) x ((exteriorPower R n).map f).val) =
      (exteriorPower.map n (PresheafOfModules.stalkMapCommRing (S := R.obj) x f.val)).comp
        (M.exteriorPowerStalkEquiv x n).toLinearMap := by
  apply M.exteriorPowerStalk_hom_ext x n
  intro U hx m
  refine (congrArg (N.exteriorPowerStalkEquiv x n)
    (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x ((exteriorPower R n).map f).val
      U hx _)).trans ?_
  refine (congrArg (fun t ↦ (N.exteriorPowerStalkEquiv x n)
    (TopCat.Presheaf.germ ((exteriorPower R n).obj N).val.presheaf U x hx t))
      (exteriorPower_map_val_app_mk n f (op U) m)).trans ?_
  refine (N.exteriorPowerStalkComparison_germ_unit_mk x n U hx _).trans ?_
  refine Eq.trans ?_ (congrArg (exteriorPower.map n
    (PresheafOfModules.stalkMapCommRing (S := R.obj) x f.val))
      (M.exteriorPowerStalkComparison_germ_unit_mk x n U hx m).symm)
  refine Eq.trans ?_ (exteriorPower.map_apply_ιMulti _ _).symm
  congr 1
  funext i
  exact (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x f.val U hx (m i)).symm

end SheafOfModules

end
