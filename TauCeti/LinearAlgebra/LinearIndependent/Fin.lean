/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Pivot elimination in a finite independent family

Clearing the pivot denominator preserves polynomial dependence on the input vectors.
-/

public section

/-- Eliminate the first vector using a linear form that is nonzero on it. -/
theorem LinearIndependent.fin_succ_smul_sub_smul {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] {d : ℕ} {f : Fin (d + 1) → E} (hf : LinearIndependent K f)
    (l : E →ₗ[K] K) (h : l (f 0) ≠ 0) :
    LinearIndependent K (fun i : Fin d ↦ l (f 0) • f i.succ - l (f i.succ) • f 0) := by
  let e : Fin d → {i : Fin (d + 1) // i ≠ 0} := fun i ↦ ⟨i.succ, i.succ_ne_zero⟩
  have he : Function.Injective e := fun _ _ h ↦ Fin.succ_injective _ (congrArg Subtype.val h)
  have hi := (Module.Dual.linearIndependent_sub_div_smul l hf 0).comp e he
  have hs := hi.units_smul (fun _ ↦ Units.mk0 (l (f 0)) h)
  convert hs using 1
  funext i
  -- Pointwise multiplication by the constant unit acts by its value at each successor.
  change _ = l (f 0) • (f i.succ - (l (f i.succ) / l (f 0)) • f 0)
  rw [smul_sub, smul_smul, mul_div_cancel₀ _ h]
