/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.Analysis.SpecialFunctions.Complex.UnitCircleLoop
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Singular.AddCircle
import TauCeti.Topology.Homotopy.Punctured.StarConvex

/-!
# The first homology of the punctured plane

The unit circle `t ↦ exp (2πit)`, the loop `TauCeti.unitCircleLoop` of `ℂ`, is a loop
`TauCeti.puncturedUnitCircleLoop` at `1` in the punctured plane `ℂ ∖ {0}`. Every singular `1`-cycle
of the punctured plane is homologous to an integer multiple of it
(`TauCeti.exists_sub_zsmul_pathChain_puncturedUnitCircleLoop_mem_boundaries₁`): the punctured plane
retracts onto the unit circle up to homotopy, and every class of the circle is a multiple of the
class of the loop once around it.

## Main results

* `TauCeti.exists_sub_zsmul_pathChain_puncturedUnitCircleLoop_mem_boundaries₁`: every singular
  `1`-cycle of the punctured plane is homologous to a multiple of the unit circle.
-/

public section

noncomputable section

open CategoryTheory Complex TauCeti.HurewiczOne unitInterval

namespace TauCeti

/-- The circle `ℝ / 2πℤ` is homotopy equivalent to the punctured plane, through the unit circle:
`AddCircle.homeomorphUnitSphere` followed by the inverse of
`TauCeti.complSingletonHomotopyEquivSphere`. -/
private def addCircleHomotopyEquivPuncturedPlane :
    ContinuousMap.HomotopyEquiv (AddCircle (2 * Real.pi)) ({0}ᶜ : Set ℂ) :=
  (AddCircle.homeomorphUnitSphere Real.two_pi_pos.ne').toHomotopyEquiv.trans
    (complSingletonHomotopyEquivSphere (0 : ℂ)).symm

/-- The loop once around `ℝ / 2πℤ` goes once around the unit circle. -/
private theorem toContinuousMap_zsmulLoop_map_addCircleHomotopyEquivPuncturedPlane :
    ((AddCircle.zsmulLoop (2 * Real.pi) 0 1).map
      addCircleHomotopyEquivPuncturedPlane.toFun.continuous).toContinuousMap =
        puncturedUnitCircleLoop.toContinuousMap := by
  refine ContinuousMap.ext fun t ↦ Subtype.ext ?_
  rw [Path.coe_toContinuousMap, Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply,
    AddCircle.zsmulLoop_zero_apply_eq_coe, coe_puncturedUnitCircleLoop_apply, unitCircleLoop_apply,
    unitCircle_def, circleMap]
  simp only [addCircleHomotopyEquivPuncturedPlane, ContinuousMap.HomotopyEquiv.trans_apply,
    Homeomorph.coe_toHomotopyEquiv, coe_complSingletonHomotopyEquivSphere_symm_apply,
    AddCircle.coe_homeomorphUnitSphere_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    add_zero, zero_add, ofReal_one, one_mul, div_self Real.two_pi_pos.ne']
  push_cast
  ring_nf

/-- **The first homology of the punctured plane.** Every singular `1`-cycle of `ℂ ∖ {0}` is
homologous to an integer multiple of the unit circle. -/
theorem exists_sub_zsmul_pathChain_puncturedUnitCircleLoop_mem_boundaries₁
    {a : ((singularChains ℤ).obj (TopCat.of ({0}ᶜ : Set ℂ))).X 1}
    (ha : ((singularChains ℤ).obj (TopCat.of ({0}ᶜ : Set ℂ))).d 1 0 a = 0) :
    ∃ m : ℤ, a - m • pathChain ℤ (X := TopCat.of ({0}ᶜ : Set ℂ))
      puncturedUnitCircleLoop.toContinuousMap ∈
      boundaries₁ ℤ (TopCat.of ({0}ᶜ : Set ℂ)) := by
  let e := addCircleHomotopyEquivPuncturedPlane
  let α := H₁AddEquivHomology ℤ _ (H₁.mk ⟨a, mem_cycles₁ ha⟩)
  have := Fact.mk Real.two_pi_pos
  obtain ⟨m, hm⟩ := e.toFun.singularHomologyMap_mem_zmultiples
    (ContinuousMap.singularHomologyMap ℤ 1 e.invFun α)
  rw [← ContinuousMap.singularHomologyMap_comp,
    ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1 e.right_inv,
    ContinuousMap.singularHomologyMap_id,
    AddCircle.fundamentalClass_def, ContinuousMap.singularHomologyMap_loopClass] at hm
  -- Read the equality of classes on the explicit homology `H₁`.
  replace hm := (H₁AddEquivHomology ℤ _).injective ((map_zsmul _ _ _).trans hm)
  rw [loopClass_def, ← map_zsmul] at hm
  have hm' := (H₁.mk_eq_mk_iff _ _).1 hm.symm
  simp only [Submodule.coe_smul_of_tower,
    toContinuousMap_zsmulLoop_map_addCircleHomotopyEquivPuncturedPlane] at hm'
  exact ⟨m, hm'⟩

end TauCeti
