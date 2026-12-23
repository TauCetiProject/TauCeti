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

namespace TauCeti

open ConjAct

variable {H : Type*} [Group H] {x y w : H}

/-- The centralizer is the stabilizer of the element for the conjugation action. -/
def centralizerEquivStabilizer (x : H) :
    Subgroup.centralizer {x} ≃* MulAction.stabilizer (ConjAct H) x where
  toEquiv := toConjAct.toEquiv.subtypeEquiv fun u ↦ by
    rw [Subgroup.centralizer_eq_comap_stabilizer]
    -- Membership in the comap uses the same underlying function as the equivalence.
    exact Iff.rfl
  map_mul' u v := Subtype.ext (map_mul toConjAct u.val v.val)

@[simp]
theorem ofConjAct_centralizerEquivStabilizer_apply (x : H) (u : Subgroup.centralizer {x}) :
    ofConjAct (centralizerEquivStabilizer x u).val = u.val :=
  ofConjAct_toConjAct _

@[simp]
theorem coe_centralizerEquivStabilizer_symm_apply (x : H)
    (u : MulAction.stabilizer (ConjAct H) x) :
    ((centralizerEquivStabilizer x).symm u).val = ofConjAct u.val :=
  by
    rw [← ofConjAct_centralizerEquivStabilizer_apply x ((centralizerEquivStabilizer x).symm u),
      MulEquiv.apply_symm_apply]

/-- An element conjugating `x` to `w` identifies the centralizer of `x` with all such elements. -/
def centralizerEquivConjugators (h : y * x * y⁻¹ = w) :
    Subgroup.centralizer {x} ≃ {z : H // z * x * z⁻¹ = w} :=
  (centralizerEquivStabilizer x).toEquiv.trans <|
    (MulAction.stabilizerEquivTransporter
      (show toConjAct y • x = w by rw [toConjAct_smul, h])).trans
      (toConjAct.toEquiv.subtypeEquiv fun z ↦ by simp [toConjAct_smul]).symm

@[simp]
theorem coe_centralizerEquivConjugators_apply (h : y * x * y⁻¹ = w)
    (u : Subgroup.centralizer {x}) :
    (centralizerEquivConjugators h u : H) = y * u.val := by
  have he := congrArg ofConjAct (MulAction.coe_stabilizerEquivTransporter_apply
    (show toConjAct y • x = w by rw [toConjAct_smul, h]) (centralizerEquivStabilizer x u))
  rw [map_mul, ofConjAct_toConjAct, ofConjAct_centralizerEquivStabilizer_apply] at he
  -- The final subtype equivalence applies ofConjAct to the transporter.
  exact he

@[simp]
theorem coe_centralizerEquivConjugators_symm_apply (h : y * x * y⁻¹ = w)
    (z : {z : H // z * x * z⁻¹ = w}) :
    ((centralizerEquivConjugators h).symm z).val = y⁻¹ * z.val := by
  have he := coe_centralizerEquivConjugators_apply h ((centralizerEquivConjugators h).symm z)
  rw [Equiv.apply_symm_apply] at he
  exact (inv_mul_eq_iff_eq_mul.mpr he).symm

end TauCeti
