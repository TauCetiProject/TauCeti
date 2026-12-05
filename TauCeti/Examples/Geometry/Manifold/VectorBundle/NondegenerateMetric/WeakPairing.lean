/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# A weak pairing on `ℓ²`

On real `ℓ²`, the constant pairing `g(u, v) = Σ_{j ≥ 0} u_j v_j / (j + 1)²` is a continuous,
symmetric and positive-definite bilinear form, hence nondegenerate, but its flat map `u ↦ g(u, ·)`
into the continuous dual is not a continuous linear isomorphism: the images of the standard unit
vectors `e_j` have dual norms at most `1 / (j + 1)`, which tend to zero while `‖e_j‖ = 1`. A
constant metric with this value is therefore a weak metric, nondegenerate without being strong.

The pairing is `⟪D u, D v⟫` for the diagonal operator `D = ⊕_j (j + 1)⁻¹`, built with Mathlib's
`lp.mapCLM`.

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

/-- The diagonal coefficient `(j + 1)⁻¹`. -/
private def coeff (j : ℕ) : ℝ →L[ℝ] ℝ :=
  ((j : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ

/-- The coefficient `(j + 1)⁻¹` divides by `j + 1`. -/
private theorem coeff_apply (j : ℕ) (t : ℝ) : coeff j t = t / ((j : ℝ) + 1) := by
  simp [coeff, div_eq_inv_mul]

/-- Every diagonal coefficient has norm at most one. -/
private theorem norm_coeff_le (j : ℕ) : ‖coeff j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
  rw [coeff_apply, norm_div, one_mul]
  exact div_le_self (norm_nonneg t) (by simp [abs_of_pos (by positivity : (0 : ℝ) < j + 1)])

/-- The diagonal operator `D u = (u_j / (j + 1))_j` on `ℓ²`. -/
def diag : Ell2 →L[ℝ] Ell2 :=
  lp.mapCLM 2 coeff zero_le_one norm_coeff_le

/-- The coordinates of `D u` are `u_j / (j + 1)`. -/
@[simp]
theorem diag_apply (u : Ell2) (j : ℕ) : diag u j = u j / ((j : ℝ) + 1) := by
  simp [diag, coeff_apply]

/-- The diagonal operator is injective. -/
theorem diag_injective : Function.Injective diag := by
  refine (injective_iff_map_eq_zero diag).2 fun u hu ↦ lp.ext (funext fun j ↦ ?_)
  have h := congrArg (fun v : Ell2 ↦ v j) hu
  simp only [diag_apply, lp.coeFn_zero, Pi.zero_apply, div_eq_zero_iff] at h
  rcases h with h | h
  · simpa using h
  · exact absurd h (by positivity)

/-- The weak pairing `g(u, v) = ⟪D u, D v⟫ = Σ u_j v_j / (j + 1)²` on `ℓ²`. -/
def weakPairing : Ell2 →L[ℝ] Ell2 →L[ℝ] ℝ :=
  (innerSL ℝ : Ell2 →L[ℝ] Ell2 →L[ℝ] ℝ).bilinearComp diag diag

/-- The weak pairing is the inner product of the images under `D`. -/
theorem weakPairing_apply_eq_inner (u v : Ell2) : weakPairing u v = ⟪diag u, diag v⟫_ℝ :=
  (rfl)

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

/-- The standard unit vector `e_j` of `ℓ²`. -/
def unitVec (j : ℕ) : Ell2 :=
  lp.single (E := fun _ : ℕ ↦ ℝ) 2 j 1

/-- The unit vectors have norm one. -/
theorem norm_unitVec (j : ℕ) : ‖unitVec j‖ = 1 := by
  rw [unitVec, lp.norm_single (by norm_num), norm_one]

/-- The diagonal operator sends `e_j` to `(j + 1)⁻¹ e_j`. -/
@[simp]
theorem diag_unitVec (j : ℕ) :
    diag (unitVec j) = lp.single (E := fun _ : ℕ ↦ ℝ) 2 j ((j : ℝ) + 1)⁻¹ := by
  rw [unitVec, diag, lp.mapCLM_single]
  simp [coeff]

/-- The diagonal operator does not increase norms. -/
theorem norm_diag_le (v : Ell2) : ‖diag v‖ ≤ ‖v‖ := by
  simpa using diag.le_of_opNorm_le (lp.norm_mapCLM_le 2 coeff zero_le_one norm_coeff_le) v

/-- The flat map sends the unit vector `e_j` to a covector of norm at most `1 / (j + 1)`. -/
theorem norm_weakPairing_unitVec_le (j : ℕ) :
    ‖weakPairing (unitVec j)‖ ≤ ((j : ℝ) + 1)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [weakPairing_apply_eq_inner, diag_unitVec]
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
  have hle : ‖unitVec j‖ ≤ C * ‖weakPairing (unitVec j)‖ := by
    have := (e.symm : (Ell2 →L[ℝ] ℝ) →L[ℝ] Ell2).le_opNorm (weakPairing (unitVec j))
    rw [← he] at this ⊢
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using this
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have := hle.trans (mul_le_mul_of_nonneg_left (norm_weakPairing_unitVec_le j)
    (norm_nonneg (e.symm : (Ell2 →L[ℝ] ℝ) →L[ℝ] Ell2)))
  rw [norm_unitVec, le_mul_inv_iff₀ hpos] at this
  linarith

end TauCeti.Examples.WeakPairing
