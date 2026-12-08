/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Quadratic functions of a symmetric or positive semidefinite matrix

For a symmetric matrix `M` over a field in which `2 ≠ 0` and a vector `b`, the quadratic function
`q v = v ⬝ᵥ M *ᵥ v / 2 - b ⬝ᵥ v` is completed to a square around every solution `w` of
`M *ᵥ w = b`: `q v - q w = (v - w) ⬝ᵥ M *ᵥ (v - w) / 2`. For a real positive semidefinite `M`
the function `q` is minimal at `u` exactly when `M *ᵥ u = b`. A sum of two quadratic forms
`(y - A v) ⬝ᵥ G *ᵥ (y - A v) / 2 + v ⬝ᵥ D *ᵥ v / 2`, the shape of a generalized Tikhonov
functional, is such a quadratic function with `M = D + Aᵀ G A` and `b = Aᵀ G y`, up to a constant.

## Main results

* `Matrix.IsSymm.dotProduct_mulVec_div_two_sub_sub`: completing the square.
* `Matrix.PosSemidef.forall_dotProduct_mulVec_div_two_sub_le_iff`: the minimizers of a positive
  semidefinite quadratic function are the solutions of `M *ᵥ u = b`.
* `Matrix.IsSymm.dotProduct_sub_mulVec_div_two_add`: the generalized Tikhonov functional as a
  quadratic function.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- **Completing the square.** For a symmetric matrix `M` over a field and `M *ᵥ w = b`, the
quadratic function `q v = v ⬝ᵥ M *ᵥ v / 2 - b ⬝ᵥ v` satisfies
`q v - q w = (v - w) ⬝ᵥ M *ᵥ (v - w) / 2`. -/
theorem IsSymm.dotProduct_mulVec_div_two_sub_sub {𝕜 : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    {M : Matrix ι ι 𝕜}
    (hM : M.IsSymm) {b w : ι → 𝕜} (hw : M *ᵥ w = b) (v : ι → 𝕜) :
    v ⬝ᵥ M *ᵥ v / 2 - b ⬝ᵥ v - (w ⬝ᵥ M *ᵥ w / 2 - b ⬝ᵥ w) =
      (v - w) ⬝ᵥ M *ᵥ (v - w) / 2 := by
  have hsymm : w ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  rw [← hw, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsymm,
    dotProduct_comm (M *ᵥ w) v, dotProduct_comm (M *ᵥ w) w]
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  field_simp
  ring

/-- **The minimizers of a positive semidefinite quadratic function.** For a real positive
semidefinite matrix `M`, the function `v ↦ v ⬝ᵥ M *ᵥ v / 2 - b ⬝ᵥ v` is minimal at `u` exactly
when `M *ᵥ u = b`. -/
theorem PosSemidef.forall_dotProduct_mulVec_div_two_sub_le_iff {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (b u : ι → ℝ) :
    (∀ v, u ⬝ᵥ M *ᵥ u / 2 - b ⬝ᵥ u ≤ v ⬝ᵥ M *ᵥ v / 2 - b ⬝ᵥ v) ↔ M *ᵥ u = b := by
  have hsymm : M.IsSymm := by simpa using hM.isHermitian
  refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · -- Along the residual `r = M u - b` the function is `t ↦ q u + t (r ⬝ r) + t² (r ⬝ M r) / 2`.
    have hm := hM.dotProduct_mulVec_nonneg (M *ᵥ u - b)
    simp only [star_trivial] at hm
    have hd : 0 < (M *ᵥ u - b) ⬝ᵥ M *ᵥ (M *ᵥ u - b) + 1 := by positivity
    have ht := h (u + (-((M *ᵥ u - b) ⬝ᵥ (M *ᵥ u - b) /
      ((M *ᵥ u - b) ⬝ᵥ M *ᵥ (M *ᵥ u - b) + 1))) • (M *ᵥ u - b))
    have hsymm' : u ⬝ᵥ M *ᵥ (M *ᵥ u - b) = (M *ᵥ u - b) ⬝ᵥ M *ᵥ u := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, dotProduct_add, dotProduct_smul,
      hsymm', dotProduct_comm u (M *ᵥ u), dotProduct_comm b u] at ht
    have hr : (M *ᵥ u - b) ⬝ᵥ (M *ᵥ u - b) =
        (M *ᵥ u - b) ⬝ᵥ M *ᵥ u - b ⬝ᵥ (M *ᵥ u - b) := by
      rw [dotProduct_sub, dotProduct_comm b]
    have hs : 0 ≤ (M *ᵥ u - b) ⬝ᵥ (M *ᵥ u - b) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    refine sub_eq_zero.1 (dotProduct_self_eq_zero.1 (le_antisymm ?_ hs))
    simp only [smul_eq_mul] at ht
    field_simp at ht
    nlinarith [mul_nonneg hs hm, mul_nonneg hs hs]
  · have h1 := hsymm.dotProduct_mulVec_div_two_sub_sub h v
    have hnn := hM.dotProduct_mulVec_nonneg (v - u)
    simp only [star_trivial] at hnn
    linarith

/-- **The generalized Tikhonov functional as a quadratic function.** For a symmetric matrix `G`,
`(y - A v) ⬝ G (y - A v) / 2 + v ⬝ D v / 2` is the quadratic function
`v ⬝ (D + Aᵀ G A) v / 2 - (Aᵀ G y) ⬝ v` plus the constant `y ⬝ G y / 2`. -/
theorem IsSymm.dotProduct_sub_mulVec_div_two_add {κ 𝕜 : Type*} [Fintype κ] [Field 𝕜]
    [NeZero (2 : 𝕜)] {G : Matrix κ κ 𝕜} (hG : G.IsSymm) (A : Matrix κ ι 𝕜) (D : Matrix ι ι 𝕜)
    (y : κ → 𝕜) (v : ι → 𝕜) :
    (y - A *ᵥ v) ⬝ᵥ G *ᵥ (y - A *ᵥ v) / 2 + v ⬝ᵥ D *ᵥ v / 2 =
      v ⬝ᵥ (D + Aᵀ * G * A) *ᵥ v / 2 - ((Aᵀ * G) *ᵥ y) ⬝ᵥ v + y ⬝ᵥ G *ᵥ y / 2 := by
  have h1 : (A *ᵥ v) ⬝ᵥ G *ᵥ y = ((Aᵀ * G) *ᵥ y) ⬝ᵥ v := by
    rw [← mulVec_mulVec, dotProduct_comm (Aᵀ *ᵥ _), dotProduct_mulVec v, vecMul_transpose]
  have h2 : y ⬝ᵥ G *ᵥ (A *ᵥ v) = (A *ᵥ v) ⬝ᵥ G *ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hG.eq, dotProduct_comm]
  have h3 : v ⬝ᵥ (Aᵀ * G * A) *ᵥ v = (A *ᵥ v) ⬝ᵥ G *ᵥ (A *ᵥ v) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
  rw [add_mulVec, dotProduct_add, h3, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    h2, h1]
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  field_simp
  ring

end Matrix
