/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Diamond labels at prescribed trace

The diamond labels of matrices of trace `t` in `Γ₀(N)` are precisely the roots of
`X² - tX + 1` modulo `N`. Thus the labels at cusps and elliptic points can be tested
entirely in `ℤ/N`, including at nonsquarefree levels.
-/

public section

open Matrix
open scoped MatrixGroups

namespace CongruenceSubgroup

variable {N : ℕ}

/-- The lower-right entry of a matrix of `Γ₀(N)` is a root of its characteristic
polynomial modulo `N`, and every such root occurs at the given integral trace. -/
theorem exists_trace_eq_and_Gamma0Map_eq_iff (t : ℤ) (u : ZMod N) :
    (∃ g : Gamma0 N, g.val.val.trace = t ∧ Gamma0Map N g = u) ↔
      u ^ 2 - t * u + 1 = 0 := by
  constructor
  · rintro ⟨g, rfl, rfl⟩
    have h := SpecialLinearGroup.intCast_fin_two_mul_sub_mul_eq_one (R := ZMod N) g.val
    rw [Gamma0_mem.mp g.property, mul_zero, sub_zero] at h
    rw [Gamma0Map_apply, trace_fin_two, Int.cast_add]
    linear_combination -h
  · intro hu
    obtain ⟨d, hd⟩ := ZMod.intCast_surjective u
    let g : SL(2, ℤ) := .mk !![t - d, -1; d ^ 2 - t * d + 1, d] (by
      rw [det_fin_two_of]
      ring)
    have hg : g ∈ Gamma0 N := Gamma0_mem.mpr (by simp [g, hd, hu])
    exact ⟨⟨g, hg⟩, by simp [g, trace_fin_two], by simp [Gamma0Map_apply, g, hd]⟩

/-- At trace two the possible labels are exactly `1 + x` with `x² = 0` modulo `N`.
In particular a trace-two matrix need not have trivial diamond label. -/
theorem exists_trace_eq_two_and_Gamma0Map_eq_iff (u : ZMod N) :
    (∃ g : Gamma0 N, g.val.val.trace = 2 ∧ Gamma0Map N g = u) ↔ (u - 1) ^ 2 = 0 := by
  rw [exists_trace_eq_and_Gamma0Map_eq_iff, Int.cast_ofNat, sub_sq, mul_one, one_pow]

/-- A diamond character kills the matrices of trace `t` exactly when it kills every
root of `X² - tX + 1` modulo `N`. The traces `±2` test the cusp stabilizers, while
`0` and `±1` account for elliptic elements. -/
theorem forall_trace_eq_apply_Gamma0Map_eq_zero_iff
    {A : Type*} [AddMonoid A] (χ : Additive (ZMod N)ˣ →+ A) (t : ℤ) :
    (∀ g : Gamma0 N, g.val.val.trace = t →
      χ (Additive.ofMul ((Gamma0Map N).toHomUnits g)) = 0) ↔
    ∀ u : (ZMod N)ˣ, (u : ZMod N) ^ 2 - t * u + 1 = 0 → χ (Additive.ofMul u) = 0 := by
  constructor
  · intro h u hu
    obtain ⟨g, ht, hg⟩ := (exists_trace_eq_and_Gamma0Map_eq_iff t (u : ZMod N)).mpr hu
    have he : (Gamma0Map N).toHomUnits g = u := Units.ext hg
    rw [← he]
    exact h g ht
  · intro h g ht
    exact h _ ((exists_trace_eq_and_Gamma0Map_eq_iff t _).mp ⟨g, ht, rfl⟩)

end CongruenceSubgroup
