/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular.Count
import Mathlib.Tactic.NormNum.Prime

/-!
# Supersingular j-invariants in small characteristic

Over a separably closed field of characteristic `5`, `7`, `13` and `47` there are respectively
one, one, one and five supersingular `j`-invariants. These characteristics represent the four
classes modulo `12`: in characteristic `5` the only one is `0`, in characteristic `7` the only one
is `1728`, in characteristic `13` it is neither, and in characteristic `47` both `0` and `1728`
are supersingular.
-/

namespace TauCeti

variable {K : Type*} [Field K]

example [CharP K 5] [IsSepClosed K] :
    (supersingularJInvariants K 5).ncard = 1 ∧ (0 : K) ∈ supersingularJInvariants K 5 ∧
      (1728 : K) ∉ supersingularJInvariants K 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  simp [ncard_supersingularJInvariants, zero_mem_supersingularJInvariants_iff,
    ofNat_1728_mem_supersingularJInvariants_iff, -mem_supersingularJInvariants]

example [CharP K 7] [IsSepClosed K] :
    (supersingularJInvariants K 7).ncard = 1 ∧ (0 : K) ∉ supersingularJInvariants K 7 ∧
      (1728 : K) ∈ supersingularJInvariants K 7 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  simp [ncard_supersingularJInvariants, zero_mem_supersingularJInvariants_iff,
    ofNat_1728_mem_supersingularJInvariants_iff, -mem_supersingularJInvariants]

example [CharP K 13] [IsSepClosed K] :
    (supersingularJInvariants K 13).ncard = 1 ∧ (0 : K) ∉ supersingularJInvariants K 13 ∧
      (1728 : K) ∉ supersingularJInvariants K 13 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  simp [ncard_supersingularJInvariants, zero_mem_supersingularJInvariants_iff,
    ofNat_1728_mem_supersingularJInvariants_iff, -mem_supersingularJInvariants]

example [CharP K 47] [IsSepClosed K] :
    (supersingularJInvariants K 47).ncard = 5 ∧ (0 : K) ∈ supersingularJInvariants K 47 ∧
      (1728 : K) ∈ supersingularJInvariants K 47 := by
  have : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  simp [ncard_supersingularJInvariants, zero_mem_supersingularJInvariants_iff,
    ofNat_1728_mem_supersingularJInvariants_iff, -mem_supersingularJInvariants]

end TauCeti
