/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# A weak pairing on `ℓ²`

On real `ℓ²`, the constant pairing `g(u, v) = Σ_{j ≥ 0} u_j v_j / (j + 1)²` is a continuous,
symmetric and positive-definite bilinear form, hence nondegenerate, but its flat map `u ↦ g(u, ·)`
into the continuous dual is not a continuous linear isomorphism: the images of the standard unit
vectors `e_j` have dual norms at most `1 / (j + 1)`, which tend to zero while `‖e_j‖ = 1`. A
constant metric with this value is therefore a weak metric, nondegenerate without being strong.

The pairing is `⟪D u, D v⟫` for the diagonal operator `D = ⊕_j (j + 1)⁻¹`, the operator
`lp.diagonalCLM (lp.ofAntitone ℝ TauCeti.antitone_one_div_add_one)`.

## Main results

* `TauCeti.Examples.WeakPairing.weakPairing_apply`: `g(u, v) = Σ' j, u_j v_j / (j + 1)²`.
* `TauCeti.Examples.WeakPairing.isSymm_weakPairing`, `posDef_weakPairing`,
  `nondegenerate_weakPairing`: `g` is symmetric, positive definite and nondegenerate.
* `TauCeti.Examples.WeakPairing.not_isInvertible_weakPairing`: the flat map of `g` is not a
  continuous linear isomorphism onto the continuous dual.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace TauCeti.Examples.WeakPairing

/-- Real `ℓ²` on the natural numbers. -/
abbrev Ell2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The diagonal operator `D u = (u_j / (j + 1))_j` on `ℓ²`. -/
def diag : Ell2 →L[ℝ] Ell2 :=
  lp.diagonalCLM (lp.ofAntitone ℝ antitone_one_div_add_one)

/-- The coordinates of `D u` are `u_j / (j + 1)`. -/
@[simp]
theorem diag_apply (u : Ell2) (j : ℕ) : diag u j = u j / ((j : ℝ) + 1) := by
  simp [diag, div_eq_inv_mul]

/-- The diagonal operator is injective. -/
theorem diag_injective : Function.Injective diag :=
  (lp.injective_diagonalCLM_ofAntitone_iff ℝ antitone_one_div_add_one).2 fun _ ↦ by positivity

/-- The weak pairing `g(u, v) = ⟪D u, D v⟫ = Σ u_j v_j / (j + 1)²` on `ℓ²`. -/
def weakPairing : Ell2 →L[ℝ] Ell2 →L[ℝ] ℝ :=
  (innerSL ℝ : Ell2 →L[ℝ] Ell2 →L[ℝ] ℝ).bilinearComp diag diag

/-- The weak pairing is the inner product of the images under `D`. -/
theorem weakPairing_apply_eq_inner (u v : Ell2) : weakPairing u v = ⟪diag u, diag v⟫_ℝ := by
  simp only [weakPairing, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]

/-- The weak pairing in coordinates: `g(u, v) = Σ' j, u_j v_j / (j + 1)²`. -/
theorem weakPairing_apply (u v : Ell2) :
    weakPairing u v = ∑' j : ℕ, u j * v j / ((j : ℝ) + 1) ^ 2 := by
  rw [weakPairing_apply_eq_inner, lp.inner_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  rw [diag_apply, diag_apply, real_inner_eq_re_inner, RCLike.inner_apply]
  simp only [conj_trivial, RCLike.re_to_real]
  field_simp

/-- The weak pairing is symmetric. -/
theorem isSymm_weakPairing : weakPairing.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp [weakPairing_apply_eq_inner, real_inner_comm]⟩

/-- The weak pairing is positive definite. -/
theorem posDef_weakPairing : weakPairing.toBilinForm.toQuadraticMap.PosDef := fun u hu ↦ by
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
    weakPairing_apply_eq_inner]
  exact real_inner_self_pos.2 fun h ↦ hu (diag_injective (h.trans (map_zero diag).symm))

/-- The weak pairing is nondegenerate. -/
theorem nondegenerate_weakPairing : weakPairing.toBilinForm.Nondegenerate :=
  isSymm_weakPairing.isRefl.nondegenerate_iff_separatingLeft.2
    (LinearMap.BilinForm.separatingLeft_of_anisotropic posDef_weakPairing.anisotropic)

/-- The diagonal operator sends `e_j` to `(j + 1)⁻¹ e_j`. -/
@[simp]
theorem diag_single (j : ℕ) :
    diag (lp.single 2 j 1) = lp.single (E := fun _ : ℕ ↦ ℝ) 2 j ((j : ℝ) + 1)⁻¹ := by
  simp [diag]

/-- The diagonal operator does not increase norms. -/
theorem norm_diag_le (v : Ell2) : ‖diag v‖ ≤ ‖v‖ := by
  have h : ‖diag‖ ≤ 1 := (lp.norm_diagonalCLM _).trans_le <|
    lp.norm_le_of_forall_le zero_le_one fun j ↦ by
      rw [lp.norm_ofAntitone_apply]
      simpa using inv_le_one_of_one_le₀ (by simp : (1 : ℝ) ≤ j + 1)
  simpa using diag.le_of_opNorm_le h v

/-- The flat map sends the unit vector `e_j` to a covector of norm at most `1 / (j + 1)`. -/
theorem norm_weakPairing_single_le (j : ℕ) :
    ‖weakPairing (lp.single 2 j 1)‖ ≤ ((j : ℝ) + 1)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [weakPairing_apply_eq_inner, diag_single]
  refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
  rw [lp.norm_single (by norm_num), Real.norm_of_nonneg (by positivity)]
  gcongr
  exact norm_diag_le v

/-- The flat map of the weak pairing on `ℓ²` is not a continuous linear isomorphism
onto the continuous dual, although the pairing is positive definite. -/
theorem not_isInvertible_weakPairing : ¬weakPairing.IsInvertible := by
  rintro ⟨e, he⟩
  let C := ‖(e.symm : (Ell2 →L[ℝ] ℝ) →L[ℝ] Ell2)‖
  obtain ⟨j, hj⟩ := exists_nat_gt C
  have hle : ‖(lp.single 2 j 1 : Ell2)‖ ≤ C * ‖weakPairing (lp.single 2 j 1)‖ := by
    have := (e.symm : (Ell2 →L[ℝ] ℝ) →L[ℝ] Ell2).le_opNorm (weakPairing (lp.single 2 j 1))
    rw [← he] at this ⊢
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using this
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have := hle.trans (mul_le_mul_of_nonneg_left (norm_weakPairing_single_le j)
    (norm_nonneg (e.symm : (Ell2 →L[ℝ] ℝ) →L[ℝ] Ell2)))
  rw [lp.norm_single (by norm_num), norm_one, le_mul_inv_iff₀ hpos] at this
  linarith

end TauCeti.Examples.WeakPairing
