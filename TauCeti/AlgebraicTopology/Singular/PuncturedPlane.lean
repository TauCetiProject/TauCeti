/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.Analysis.SpecialFunctions.Complex.UnitCircleLoop
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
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

## Main definitions

* `TauCeti.puncturedUnitCircleLoop`: the unit circle, as a loop in the punctured plane.

## Main results

* `TauCeti.exists_sub_zsmul_pathChain_puncturedUnitCircleLoop_mem_boundaries₁`: every singular
  `1`-cycle of the punctured plane is homologous to a multiple of the unit circle.
-/

public section

noncomputable section

open CategoryTheory Complex TauCeti.HurewiczOne unitInterval

namespace TauCeti

/-- The unit circle `t ↦ exp (2πit)`, the loop `TauCeti.unitCircleLoop` of `ℂ`, as a loop at `1`
in the punctured plane. -/
def puncturedUnitCircleLoop : Path (⟨1, one_ne_zero⟩ : ({0}ᶜ : Set ℂ)) ⟨1, one_ne_zero⟩ where
  toFun t := ⟨unitCircleLoop t, norm_ne_zero_iff.1 (by simp)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext unitCircleLoop.source
  target' := Subtype.ext unitCircleLoop.target

/-- The loop `TauCeti.puncturedUnitCircleLoop` runs along `TauCeti.unitCircleLoop`. -/
@[simp]
theorem coe_puncturedUnitCircleLoop_apply (t : I) :
    (puncturedUnitCircleLoop t : ℂ) = unitCircleLoop t :=
  (rfl)

/-- The circle `ℝ / 2πℤ` as the unit circle in the punctured plane. -/
private def addCircleToPuncturedPlane : C(AddCircle (2 * Real.pi), ({0}ᶜ : Set ℂ)) :=
  ⟨fun θ ↦ ⟨AddCircle.homeomorphCircle' θ, Circle.coe_ne_zero _⟩, by fun_prop⟩

/-- The loop once around `ℝ / 2πℤ` goes once around the unit circle. -/
private theorem toContinuousMap_zsmulLoop_map_addCircleToPuncturedPlane :
    ((AddCircle.zsmulLoop (2 * Real.pi) 0 1).map
      addCircleToPuncturedPlane.continuous).toContinuousMap =
        puncturedUnitCircleLoop.toContinuousMap := by
  refine ContinuousMap.ext fun t ↦ Subtype.ext ?_
  rw [Path.coe_toContinuousMap, Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply,
    AddCircle.zsmulLoop_zero_apply_eq_coe]
  simp only [addCircleToPuncturedPlane, ContinuousMap.coe_mk, coe_puncturedUnitCircleLoop_apply,
    unitCircleLoop_apply, unitCircle_def, circleMap, AddCircle.homeomorphCircle'_apply_mk,
    Circle.coe_exp]
  push_cast
  ring_nf

/-- The punctured plane retracts onto the unit circle up to homotopy. -/
private theorem exists_addCircleToPuncturedPlane_comp_homotopic_id :
    ∃ g : C(({0}ᶜ : Set ℂ), AddCircle (2 * Real.pi)),
      (addCircleToPuncturedPlane.comp g).Homotopic (ContinuousMap.id _) := by
  let h := complSingletonHomotopyEquivSphere (0 : ℂ)
  refine ⟨⟨fun z ↦ AddCircle.homeomorphCircle'.symm ⟨h z, (h z).property⟩,
    AddCircle.homeomorphCircle'.symm.continuous.comp (by fun_prop)⟩, ?_⟩
  convert h.left_inv using 1
  ext z
  have h₁ := congrArg (fun w : Circle ↦ (w : ℂ))
    (AddCircle.homeomorphCircle'.apply_symm_apply ⟨h z, (h z).property⟩)
  refine h₁.trans ?_
  have h₂ := coe_complSingletonHomotopyEquivSphere_symm_apply (0 : ℂ) (h z)
  rw [add_zero] at h₂
  exact h₂.symm

/-- **The first homology of the punctured plane.** Every singular `1`-cycle of `ℂ ∖ {0}` is
homologous to an integer multiple of the unit circle. -/
theorem exists_sub_zsmul_pathChain_puncturedUnitCircleLoop_mem_boundaries₁
    {a : ((singularChains ℤ).obj (TopCat.of ({0}ᶜ : Set ℂ))).X 1}
    (ha : ((singularChains ℤ).obj (TopCat.of ({0}ᶜ : Set ℂ))).d 1 0 a = 0) :
    ∃ m : ℤ, a - m • pathChain ℤ (X := TopCat.of ({0}ᶜ : Set ℂ))
      puncturedUnitCircleLoop.toContinuousMap ∈
      boundaries₁ ℤ (TopCat.of ({0}ᶜ : Set ℂ)) := by
  obtain ⟨g, hg⟩ := exists_addCircleToPuncturedPlane_comp_homotopic_id
  let α := H₁AddEquivHomology ℤ _ (H₁.mk ⟨a, mem_cycles₁ ha⟩)
  have := Fact.mk Real.two_pi_pos
  obtain ⟨m, hm⟩ := addCircleToPuncturedPlane.singularHomologyMap_mem_zmultiples
    (ContinuousMap.singularHomologyMap ℤ 1 g α)
  rw [← ContinuousMap.singularHomologyMap_comp,
    ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1 hg, ContinuousMap.singularHomologyMap_id,
    AddCircle.fundamentalClass_def, ContinuousMap.singularHomologyMap_loopClass] at hm
  -- Read the equality of classes on the explicit homology `H₁`.
  replace hm := (H₁AddEquivHomology ℤ _).injective ((map_zsmul _ _ _).trans hm)
  rw [loopClass_def, ← map_zsmul] at hm
  have hm' := (H₁.mk_eq_mk_iff _ _).1 hm.symm
  simp only [Submodule.coe_smul_of_tower,
    toContinuousMap_zsmulLoop_map_addCircleToPuncturedPlane] at hm'
  exact ⟨m, hm'⟩

end TauCeti
