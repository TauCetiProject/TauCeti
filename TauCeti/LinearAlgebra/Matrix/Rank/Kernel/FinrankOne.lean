/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import TauCeti.LinearAlgebra.Dimension.FinrankOne

/-!
# Columns in a one-dimensional matrix kernel

When two columns of invertible matrices belong to the same one-dimensional matrix kernel, they
are nonzero generators of that kernel and differ by multiplication by a unit scalar.
-/

public section

namespace Matrix

variable {K m n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Two columns of invertible matrices in the same one-dimensional kernel differ by a unit
scalar. -/
theorem exists_units_smul_col_eq_of_finrank_ker_eq_one {M : Matrix m n K}
    (hker : Module.finrank K (LinearMap.ker M.mulVecLin) = 1)
    {V₁ V₂ : GL n K} {j₁ j₂ : n}
    (hv₁ : M *ᵥ (fun r => V₁.val r j₁) = 0) (hv₂ : M *ᵥ (fun r => V₂.val r j₂) = 0) :
    ∃ c : Kˣ, (fun r => V₂.val r j₂) = (c : K) • (fun r => V₁.val r j₁) := by
  have hne (V : GL n K) (j : n) : (fun r => V.val r j) ≠ 0 :=
    (linearIndependent_cols_of_isUnit V.isUnit).ne_zero j
  let x₁ : LinearMap.ker M.mulVecLin :=
    ⟨_, LinearMap.mem_ker.mpr (by rw [Matrix.mulVecLin_apply]; exact hv₁)⟩
  let x₂ : LinearMap.ker M.mulVecLin :=
    ⟨_, LinearMap.mem_ker.mpr (by rw [Matrix.mulVecLin_apply]; exact hv₂)⟩
  have hx₁ : x₁ ≠ 0 := fun h => hne V₁ j₁ (congrArg Subtype.val h)
  have hx₂ : x₂ ≠ 0 := fun h => hne V₂ j₂ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := TauCeti.exists_units_smul_eq_of_finrank_eq_one hker hx₂ hx₁
  refine ⟨c, ?_⟩
  simpa [x₁, x₂, Submodule.coe_smul, Units.smul_def] using (congrArg Subtype.val hc).symm

end Matrix
