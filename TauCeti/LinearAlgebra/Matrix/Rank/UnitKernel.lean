/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Unit rows in the left kernel of rectangular matrices

A rank-deficient matrix with at least as many rows as columns admits a nonzero left null
vector, which can be normalized for the standard Hermitian form over a real or complex field.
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
  have hpos := dotProduct_self_star_pos_iff.mpr hr
  let d : 𝕜 := (Real.sqrt (RCLike.re (r ⬝ᵥ star r)) : ℝ)
  have hd : d ≠ 0 := RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (RCLike.pos_iff.mp hpos).1).ne'
  have hreal : (RCLike.re (r ⬝ᵥ star r) : 𝕜) = r ⬝ᵥ star r :=
    (RCLike.conj_eq_iff_re).mp (RCLike.conj_eq_iff_im.mpr (RCLike.pos_iff.mp hpos).2)
  have hd₂ : d * d = r ⬝ᵥ star r := by
    rw [← hreal, ← RCLike.ofReal_mul, Real.mul_self_sqrt (RCLike.pos_iff.mp hpos).1.le]
  rw [vecMulLinear_apply] at hzero
  refine ⟨d⁻¹ • r, by rw [smul_vecMul, hzero, smul_zero], ?_⟩
  have hstar : star d = d := RCLike.conj_ofReal _
  have hinv : star d⁻¹ = d⁻¹ := by rw [star_inv₀, hstar]
  simp only [star_smul, hinv, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hd₂]
  field_simp

end Matrix
