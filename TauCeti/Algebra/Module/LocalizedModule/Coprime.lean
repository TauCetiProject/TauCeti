/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Localization modulo a scalar coprime to the denominators

If every denominator is coprime to a scalar `t`, localization agrees with reduction modulo
`t` exactly when every element of `t M` is killed by some denominator.
-/

public section

open scoped Pointwise

namespace IsLocalizedModule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (S : Submonoid R) {t : R}

/-- If a scalar coprime to the denominators kills the target of a localization, its image
on the source is exactly the kernel. -/
theorem ker_eq_smul_top_of_isCoprime (g : M →ₗ[R] N) [IsLocalizedModule S g]
    (hc : ∀ s ∈ S, IsCoprime s t) (ht : ∀ y : N, t • y = 0) :
    LinearMap.ker g = t • (⊤ : Submodule R M) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, hs, he⟩ := (mem_ker_iff S).mp hx
    obtain ⟨a, b, hab⟩ := hc s hs
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨b • x, Submodule.mem_top, ?_⟩
    simpa only [add_smul, mul_smul, he, smul_zero, zero_add, one_smul,
      smul_comm t b x] using congrArg (fun r : R ↦ r • x) hab
  · intro x hx
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hx
    rw [LinearMap.mem_ker, map_smul, ht]

/-- Test whether the quotient by `t M` realizes localization. No uniform denominator
or finite generation of the source is needed. -/
theorem mkQ_smul_top_iff_of_isCoprime (hc : ∀ s ∈ S, IsCoprime s t) :
    IsLocalizedModule S (t • (⊤ : Submodule R M)).mkQ ↔
      ∀ x : M, ∃ s ∈ S, (s * t) • x = 0 := by
  let P := t • (⊤ : Submodule R M)
  have ht (x : M) : t • x ∈ P :=
    (Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨x, Submodule.mem_top, rfl⟩
  constructor
  · intro h x
    obtain ⟨s, hs, he⟩ := (mem_ker_iff S (g := P.mkQ) (m := t • x)).mp
      (by rw [Submodule.ker_mkQ]; exact ht x)
    exact ⟨s, hs, by rw [mul_smul, he]⟩
  · intro h
    change IsLocalizedModule S P.mkQ
    constructor
    · intro s
      obtain ⟨a, b, hab⟩ := hc s s.property
      have ha (y : M ⧸ P) : a • (s.val • y) = y := by
        obtain ⟨x, rfl⟩ := P.mkQ_surjective y
        have hz : t • P.mkQ x = 0 := by
          rw [← map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ]
          exact ht x
        simpa only [add_smul, mul_smul, hz, smul_zero, add_zero, one_smul] using
          congrArg (fun r : R ↦ r • P.mkQ x) hab
      apply (Module.End.isUnit_iff _).mpr
      exact Function.bijective_iff_has_inverse.mpr
        ⟨(a • ·), ha, fun y ↦ (smul_comm s.val a y).trans (ha y)⟩
    · intro y
      obtain ⟨x, rfl⟩ := P.mkQ_surjective y
      exact ⟨⟨x, 1⟩, one_smul _ _⟩
    · intro x y he
      have hxy : x - y ∈ LinearMap.ker P.mkQ := by rw [LinearMap.mem_ker, map_sub, he, sub_self]
      rw [Submodule.ker_mkQ] at hxy
      obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hxy
      obtain ⟨s, hs, he⟩ := h z
      rw [mul_smul, hz, smul_sub, sub_eq_zero] at he
      exact ⟨⟨s, hs⟩, he⟩

end IsLocalizedModule
