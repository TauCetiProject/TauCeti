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
import TauCeti.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Columns in a one-dimensional matrix kernel

When two columns of invertible matrices belong to the same one-dimensional matrix kernel, they
are nonzero generators of that kernel and differ by multiplication by a unit scalar.
A family of hyperplanes is given by the row kernels of a matrix. In the square case the
matrix is invertible precisely when the intersection is trivial.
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

/-- A family of hyperplanes is given by the row kernels of a single rectangular matrix. -/
theorem exists_matrix_mulVec_apply_eq_zero_iff_of_finrank_quotient_eq_one
    {K m n : Type*} [Field K] [Fintype n] (H : m → Submodule K (n → K))
    (hH : ∀ i, Module.finrank K ((n → K) ⧸ H i) = 1) :
    ∃ C : Matrix m n K, ∀ i x, x ∈ H i ↔ (C *ᵥ x) i = 0 := by
  classical
  choose ℓ _ hℓ using fun i ↦ (H i).exists_dual_ker_eq_of_finrank_quotient_eq_one (hH i)
  refine ⟨LinearMap.toMatrix' (LinearMap.pi ℓ), fun i x ↦ ?_⟩
  rw [← mulVecLin_apply, LinearMap.mulVecLin_toMatrix', LinearMap.pi_apply, ← hℓ i,
    LinearMap.mem_ker]

/-- A square matrix is invertible exactly when its row kernels intersect trivially. -/
theorem isUnit_iff_iInf_eq_bot_of_mulVec_apply_eq_zero
    (C : Matrix n n K) (H : n → Submodule K (n → K))
    (hH : ∀ i x, x ∈ H i ↔ (C *ᵥ x) i = 0) : IsUnit C ↔ ⨅ i, H i = ⊥ := by
  rw [← mulVec_injective_iff_isUnit]
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot]
  have he : LinearMap.ker C.mulVecLin = ⨅ i, H i := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_iInf, funext_iff]
    simp only [hH, Pi.zero_apply, mulVecLin_apply]
  rw [he]

end Matrix
