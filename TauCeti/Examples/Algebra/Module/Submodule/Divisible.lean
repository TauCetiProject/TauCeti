/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.ZMod.Defs
import TauCeti.Algebra.Module.Submodule.Divisible
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Examples of saturated preimages and divisible images

A subspace `L` of a `ℚ`-vector space propagates to a submodule of a `ℤ`-module mapping to it by
taking the preimage, which has torsion-free quotient, and to a module it maps to by taking the
image, which is divisible. These checks test the hypotheses.

* For the inclusion `ℤ → ℚ` and `L = 0` the preimage is `0`, with torsion-free quotient. The scalar
  `0` has to be excluded from the cancellation property: `0 • 1` lies in the preimage, but `1` does
  not.
* For `L = ℚ` the preimage of `L` under any map is everything, also when the source has torsion.
* `2ℤ ⊂ ℚ` is not a `ℚ`-subspace, and its preimage under `ℤ → ℚ` contains `2 • 1` but not `1`: the
  subspace hypothesis is needed.
* The image of `ℚ` in `ℚ/ℤ` is divisible by every nonzero integer. The whole of `ℤ` is closed under
  cancelling `2` but is not `2`-divisible: divisibility of the ambient module is needed.
-/

open Submodule TauCeti

namespace TauCeti.Examples.SubmoduleDivisible

-- The preimage of the zero subspace under `ℤ → ℚ` has torsion-free quotient.
example : Module.IsTorsionFree ℤ
    (ℤ ⧸ ((⊥ : Submodule ℚ ℚ).restrictScalars ℤ).comap (Algebra.linearMap ℤ ℚ)) :=
  inferInstance

-- The scalar `0` cannot be allowed: `0 • 1` lies in that preimage, but `1` does not.
example :
    (0 : ℤ) • (1 : ℤ) ∈ ((⊥ : Submodule ℚ ℚ).restrictScalars ℤ).comap (Algebra.linearMap ℤ ℚ) ∧
      (1 : ℤ) ∉ ((⊥ : Submodule ℚ ℚ).restrictScalars ℤ).comap (Algebra.linearMap ℤ ℚ) := by
  simp

-- For `L = ℚ` the preimage is everything, also for the torsion module `ZMod 2`.
example (f : ZMod 2 →ₗ[ℤ] ℚ) : ((⊤ : Submodule ℚ ℚ).restrictScalars ℤ).comap f = ⊤ := by
  simp

-- `2ℤ ⊂ ℚ` is not a `ℚ`-subspace: its preimage under `ℤ → ℚ` contains `2 • 1` but not `1`.
example : ¬ Module.IsTorsionFree ℤ (ℤ ⧸ (span ℤ {(2 : ℚ)}).comap (Algebra.linearMap ℤ ℚ)) := by
  rw [isTorsionFree_quotient_iff]
  intro h
  have h1 : (1 : ℤ) ∈ (span ℤ {(2 : ℚ)}).comap (Algebra.linearMap ℤ ℚ) :=
    h 2 1 (IsRegular.of_ne_zero two_ne_zero) (by simp [mem_span_singleton_self])
  obtain ⟨a, ha⟩ := mem_span_singleton.1 h1
  have ha' : ((a * 2 : ℤ) : ℚ) = 1 := by simpa [zsmul_eq_mul] using ha
  have : a * 2 = 1 := by exact_mod_cast ha'
  omega

-- The image of `ℚ` in `ℚ/ℤ` is divisible by every nonzero integer.
example {n : ℤ} (hn : n ≠ 0) :
    IsSMulDivisible n ((⊤ : Submodule ℤ ℚ).map (span ℤ {(1 : ℚ)}).mkQ) := by
  have hℚ : IsSMulDivisible n ℚ := (isSMulDivisible_iff n ℚ).2 fun y ↦ ⟨y / n, by
    simp only [zsmul_eq_mul]
    field_simp⟩
  exact isSMulDivisible_map _ (isSMulDivisible_of_smul_mem hℚ fun _ _ ↦ trivial)

-- Divisibility of the ambient module is needed: all of `ℤ` is closed under cancelling `2`, but it
-- is not `2`-divisible.
example : (∀ x : ℤ, (2 : ℤ) • x ∈ (⊤ : Submodule ℤ ℤ) → x ∈ (⊤ : Submodule ℤ ℤ)) ∧
    ¬ IsSMulDivisible (2 : ℤ) (⊤ : Submodule ℤ ℤ) := by
  refine ⟨fun _ _ ↦ trivial, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := (isSMulDivisible_iff _ _).1 h ⟨1, trivial⟩
  have hx' : 2 * (x : ℤ) = 1 := by simpa using congrArg Subtype.val hx
  omega

end TauCeti.Examples.SubmoduleDivisible
