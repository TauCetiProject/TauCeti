/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.RCLike.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Unit rows in the left kernel of rectangular matrices

A rank-deficient matrix with at least as many rows as columns admits a nonzero left null
vector, which can be normalized for the standard Hermitian form over a real or complex field.
The same argument produces a common unit left null vector for two matrices if the total
column count fits and the first matrix has a nonzero right null vector.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

/-- A matrix with at least as many rows as columns and a nontrivial right kernel has a unit
row in its left kernel. The scalar field can be either `ℝ` or `ℂ`. -/
theorem exists_vecMul_eq_zero_of_not_injective {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (A : Matrix m n 𝕜) (hcard : Fintype.card n ≤ Fintype.card m)
    (hA : ¬ Function.Injective A.mulVec) :
    ∃ r : m → 𝕜, r ᵥ* A = 0 ∧ r ⬝ᵥ star r = 1 := by
  have hrank : A.rank < Fintype.card n :=
    lt_of_le_of_ne (rank_le_card_width A) (fun h ↦ hA ((rank_eq_card_iff_mulVec_injective A).mp h))
  have hleft : ¬ Function.Injective A.vecMul := fun h ↦
    (hrank.trans_le hcard).ne ((rank_eq_card_iff_vecMul_injective A).mpr h)
  have hleft' : ¬ Function.Injective A.vecMulLinear := by rwa [coe_vecMulLinear]
  rw [injective_iff_map_eq_zero] at hleft'
  push Not at hleft'
  obtain ⟨r, hzero, hr⟩ := hleft'
  obtain ⟨d, hd, hd₂⟩ :=
    RCLike.exists_ofReal_mul_self_eq_of_pos (dotProduct_self_star_pos_iff.mpr hr)
  have hd₀ : (d : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hd.ne'
  rw [vecMulLinear_apply] at hzero
  refine ⟨(d : 𝕜)⁻¹ • r, by rw [smul_vecMul, hzero, smul_zero], ?_⟩
  simp only [star_smul, star_inv₀, RCLike.star_def, RCLike.conj_ofReal, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, ← hd₂]
  field_simp

/-- Two matrices admit a common unit left null vector if the first has a nonzero right null
vector and their total column count is at most the row count. -/
theorem exists_vecMul_eq_zero_and_eq_zero_of_mulVec_eq_zero {𝕜 m b a : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype b] [Fintype a] (X : Matrix m b 𝕜) (Y : Matrix m a 𝕜)
    (hcard : Fintype.card b + Fintype.card a ≤ Fintype.card m)
    {v : b → 𝕜} (hv : v ≠ 0) (hX : X *ᵥ v = 0) :
    ∃ r : m → 𝕜, r ᵥ* X = 0 ∧ r ᵥ* Y = 0 ∧ r ⬝ᵥ star r = 1 := by
  let A := fromCols X Y
  have hker : A *ᵥ Sum.elim v 0 = 0 := by simp [A, fromCols_mulVec, hX]
  have hA : ¬ Function.Injective A.mulVec := by
    intro hi
    apply hv
    have he := hi (hker.trans (mulVec_zero A).symm)
    exact funext fun j ↦ congrFun he (Sum.inl j)
  obtain ⟨r, hr, hunit⟩ := A.exists_vecMul_eq_zero_of_not_injective
    (by simpa only [Fintype.card_sum] using hcard) hA
  simp only [A, vecMul_fromCols] at hr
  exact ⟨r, funext fun j ↦ congrFun hr (Sum.inl j), funext fun j ↦ congrFun hr (Sum.inr j), hunit⟩

end Matrix
