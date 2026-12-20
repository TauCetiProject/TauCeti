/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Conjugators between two elements

Given one conjugator, the centralizer parametrizes all the others.
-/

public section

namespace ConjAct

variable {H : Type*} [Group H] {x y w : H}

private def centralizerEquivStabilizer (x : H) :
    Subgroup.centralizer {x} ≃ MulAction.stabilizer (ConjAct H) x :=
  toConjAct.toEquiv.subtypeEquiv fun u ↦ by
    simp only [Subgroup.centralizer_eq_comap_stabilizer]
    exact Iff.rfl

/-- An element conjugating `x` to `w` identifies the centralizer of `x` with all such elements. -/
def centralizerEquivConjugators (h : y * x * y⁻¹ = w) :
    Subgroup.centralizer {x} ≃ {z : H // z * x * z⁻¹ = w} :=
  (centralizerEquivStabilizer x).trans <|
    (MulAction.stabilizerEquivTransporter
      (show toConjAct y • x = w by rw [toConjAct_smul, h])).trans
      (toConjAct.toEquiv.subtypeEquiv fun z ↦ by simp [toConjAct_smul]).symm

@[simp]
theorem coe_centralizerEquivConjugators (h : y * x * y⁻¹ = w)
    (u : Subgroup.centralizer {x}) :
    (centralizerEquivConjugators h u : H) = y * u.val := by
  have he := congrArg ofConjAct (MulAction.coe_stabilizerEquivTransporter
    (show toConjAct y • x = w by rw [toConjAct_smul, h]) (centralizerEquivStabilizer x u))
  rw [map_mul] at he
  exact he

@[simp]
theorem coe_centralizerEquivConjugators_symm (h : y * x * y⁻¹ = w)
    (z : {z : H // z * x * z⁻¹ = w}) :
    ((centralizerEquivConjugators h).symm z).val = y⁻¹ * z.val := by
  have he := congrArg ofConjAct (MulAction.coe_stabilizerEquivTransporter_symm
    (show toConjAct y • x = w by rw [toConjAct_smul, h])
    ⟨toConjAct z.val, by rw [toConjAct_smul, z.property]⟩)
  rw [map_mul, map_inv] at he
  exact he

end ConjAct
