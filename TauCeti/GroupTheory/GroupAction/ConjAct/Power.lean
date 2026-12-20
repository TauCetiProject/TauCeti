/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Conjugators from an element to its power

Given one conjugator, the centralizer parametrizes all the others.
-/

public section

namespace ConjAct

variable {H : Type*} [Group H] {x y : H} {q : ℕ}

/-- An element conjugating `x` to `x ^ q` identifies the stabilizer of `x` under conjugation
with the set of all such elements. -/
def stabilizerEquivConjugatorsPow (h : y * x * y⁻¹ = x ^ q) :
    MulAction.stabilizer (ConjAct H) x ≃ {z : H // z * x * z⁻¹ = x ^ q} :=
  (MulAction.stabilizerEquivTransporter
    (show toConjAct y • x = x ^ q by rw [toConjAct_smul, h])).trans
    (toConjAct.toEquiv.subtypeEquiv fun z ↦ by simp [toConjAct_smul]).symm

@[simp]
theorem coe_stabilizerEquivConjugatorsPow (h : y * x * y⁻¹ = x ^ q)
    (u : MulAction.stabilizer (ConjAct H) x) :
    (stabilizerEquivConjugatorsPow h u : H) = y * ofConjAct u.val :=
  congrArg ofConjAct (MulAction.coe_stabilizerEquivTransporter
    (show toConjAct y • x = x ^ q by rw [toConjAct_smul, h]) u)

@[simp]
theorem coe_stabilizerEquivConjugatorsPow_symm (h : y * x * y⁻¹ = x ^ q)
    (z : {z : H // z * x * z⁻¹ = x ^ q}) :
    ((stabilizerEquivConjugatorsPow h).symm z).val = toConjAct (y⁻¹ * z.val) :=
  MulAction.coe_stabilizerEquivTransporter_symm
    (show toConjAct y • x = x ^ q by rw [toConjAct_smul, h])
    ⟨toConjAct z.val, by rw [toConjAct_smul, z.property]⟩

end ConjAct
