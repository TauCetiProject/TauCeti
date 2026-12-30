/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.LowDimTopology.TorusSurgery.Linear

/-!
# Winding numbers and first homology of linear gluings

Transport the winding and homology coordinates of a product of additive circles
along `torus3EquivPi`. Both induced maps of `torus3Map A` multiply columns by `A`,
so the same surgery coefficients can be used in van Kampen and homology calculations.
-/

public section

namespace TauCeti

open Matrix _root_.FundamentalGroup
open ContinuousMap (singularHomologyMap)

noncomputable section

private theorem torus3EquivPi_comp_torus3Map (A : Matrix (Fin 3) (Fin 3) ℤ) :
    torus3EquivPi.toHomeomorph.toContinuousMap.comp (torus3Map A).toContinuousMap =
      (ContinuousMap.ofClass (A.smulVecHom UnitAddCircle)).comp
        torus3EquivPi.toHomeomorph.toContinuousMap := by
  exact ContinuousMap.ext (torus3EquivPi_torus3Map A)

/-- Winding numbers in the meridian and the two core directions. -/
def torus3FundamentalGroupMulEquiv :
    FundamentalGroup Torus3 0 ≃* (Fin 3 → Multiplicative ℤ) :=
  (homeomorphMulEquivOfEq torus3EquivPi.toHomeomorph (map_zero torus3EquivPi)).trans
    (AddCircle.piFundamentalGroupMulEquivZero (fun _ ↦ one_ne_zero))

theorem torus3FundamentalGroupMulEquiv_apply (g : FundamentalGroup Torus3 0) :
    torus3FundamentalGroupMulEquiv g =
      AddCircle.piFundamentalGroupMulEquivZero (fun _ : Fin 3 ↦ one_ne_zero)
        (mapOfEq torus3EquivPi.toHomeomorph.toContinuousMap (by simp; rfl) g) := by
  rw [torus3FundamentalGroupMulEquiv, MulEquiv.trans_apply, homeomorphMulEquivOfEq_apply]

/-- The action on based loop classes is left multiplication on winding vectors. -/
theorem torus3FundamentalGroupMulEquiv_mapOfEq_torus3Map (A : Matrix (Fin 3) (Fin 3) ℤ)
    (g : FundamentalGroup Torus3 0) :
    torus3FundamentalGroupMulEquiv
        (mapOfEq (torus3Map A).toContinuousMap (by simp) g) =
      fun i ↦ Multiplicative.ofAdd
        ((A *ᵥ fun j ↦ (torus3FundamentalGroupMulEquiv g j).toAdd) i) := by
  simp only [torus3FundamentalGroupMulEquiv_apply]
  rw [← AddCircle.piFundamentalGroupMulEquivZero_mapOfEq_smulVecHom,
    mapOfEq_comp, mapOfEq_comp]
  exact congrArg _ (mapOfEq_congr (torus3EquivPi_comp_torus3Map A) _ _ g)

/-- Integral first homology of the boundary torus in meridian and core coordinates. -/
def torus3FirstHomologyEquiv :
    ((singularChains ℤ).obj (TopCat.of Torus3)).homology 1 ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  let e := torus3EquivPi.toHomeomorph
  let f : ((singularChains ℤ).obj (TopCat.of Torus3)).homology 1 ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of (Fin 3 → UnitAddCircle))).homology 1 :=
    LinearEquiv.ofLinearMap (singularHomologyMap ℤ 1 e.toContinuousMap)
      (singularHomologyMap ℤ 1 e.symm.toContinuousMap)
      (by ext x : 1; exact e.singularHomologyMap_apply_symm_apply x)
      (by ext x : 1; exact e.singularHomologyMap_symm_apply_apply x)
  f.trans (torusFirstHomologyEquiv (fun _ ↦ 1) (fun _ ↦ one_ne_zero))

theorem torus3FirstHomologyEquiv_apply
    (x : ((singularChains ℤ).obj (TopCat.of Torus3)).homology 1) :
    torus3FirstHomologyEquiv x =
      torusFirstHomologyEquiv (fun _ : Fin 3 ↦ 1) (fun _ ↦ one_ne_zero)
        (singularHomologyMap ℤ 1 torus3EquivPi.toHomeomorph.toContinuousMap x) := (rfl)

/-- The matrix of a linear gluing on integral first homology is its defining matrix. -/
theorem torus3FirstHomologyEquiv_singularHomologyMap_torus3Map (A : Matrix (Fin 3) (Fin 3) ℤ)
    (x : ((singularChains ℤ).obj (TopCat.of Torus3)).homology 1) :
    torus3FirstHomologyEquiv (singularHomologyMap ℤ 1 (torus3Map A).toContinuousMap x) =
      A *ᵥ torus3FirstHomologyEquiv x := by
  simp only [torus3FirstHomologyEquiv_apply]
  rw [← ContinuousMap.singularHomologyMap_comp, torus3EquivPi_comp_torus3Map,
    ContinuousMap.singularHomologyMap_comp]
  exact torusFirstHomologyEquiv_homologyMap_smulVecHom A one_ne_zero _

end

end TauCeti
