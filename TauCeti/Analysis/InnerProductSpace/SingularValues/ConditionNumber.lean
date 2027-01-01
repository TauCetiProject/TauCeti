/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
import TauCeti.Analysis.Normed.Group.RelativeApproximation

/-!
# Spectral condition number of a linear map

For an injective map on a nontrivial domain, `LinearMap.condTwo` is the ratio of the
greatest stretch to the least. A relative perturbation of size `ε` changes each image by
at most `condTwo A * ε` times its norm. In particular, injectivity persists when this
factor is less than one.
-/

public section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The operator norm divided by the minimal stretch. The quotient is zero for
noninjective maps and for maps with trivial domain. -/
noncomputable def condTwo (A : E →ₗ[𝕜] F) : ℝ :=
  ‖toContinuousLinearMap A‖ / A.minimalStretch

theorem condTwo_def (A : E →ₗ[𝕜] F) :
    A.condTwo = ‖toContinuousLinearMap A‖ / A.minimalStretch := (rfl)

theorem condTwo_nonneg (A : E →ₗ[𝕜] F) : 0 ≤ A.condTwo :=
  div_nonneg (norm_nonneg _) A.minimalStretch_nonneg

@[simp]
theorem condTwo_zero : (0 : E →ₗ[𝕜] F).condTwo = 0 := by
  rw [condTwo_def, minimalStretch_zero, div_zero]

@[simp]
theorem condTwo_of_subsingleton [Subsingleton E] (A : E →ₗ[𝕜] F) : A.condTwo = 0 := by
  rw [condTwo_def, A.minimalStretch_of_subsingleton, div_zero]

@[simp]
theorem condTwo_id [Nontrivial E] : (id : E →ₗ[𝕜] E).condTwo = 1 := by
  have hid : toContinuousLinearMap (id : E →ₗ[𝕜] E) = ContinuousLinearMap.id 𝕜 E :=
    ContinuousLinearMap.ext fun _ ↦ by simp
  rw [condTwo_def, minimalStretch_id, div_one, hid, ContinuousLinearMap.norm_id]

/-- A noninjective map has zero minimal stretch and hence zero condition number. -/
@[simp]
theorem condTwo_eq_zero_of_not_injective {A : E →ₗ[𝕜] F} (hA : ¬ Function.Injective A) :
    A.condTwo = 0 := by
  rw [condTwo_def, A.minimalStretch_eq_zero_of_not_injective hA, div_zero]

/-- For an injection with nontrivial domain, the greatest stretch is at least the least. -/
theorem one_le_condTwo [Nontrivial E] {A : E →ₗ[𝕜] F} (hA : Function.Injective A) :
    1 ≤ A.condTwo := by
  rw [condTwo_def, one_le_div (A.minimalStretch_pos_iff.mpr hA)]
  exact A.minimalStretch_le_norm

variable {A D : E →ₗ[𝕜] F} {ε : ℝ}

/-- For an injective map `A`, a perturbation `D` of relative size at most `ε` changes the image
of each vector `z` by at most `A.condTwo * ε * ‖A z‖`. -/
theorem norm_apply_le_condTwo_mul (hA : Function.Injective A)
    (hD : ‖toContinuousLinearMap D‖ ≤ ε * ‖toContinuousLinearMap A‖) (z : E) :
    ‖D z‖ ≤ A.condTwo * ε * ‖A z‖ := by
  rcases subsingleton_or_nontrivial E with h | h
  · simp [show z = 0 from Subsingleton.elim _ _]
  have hμ := A.minimalStretch_pos_iff.mpr hA
  calc
    _ ≤ ‖toContinuousLinearMap D‖ * ‖z‖ := (toContinuousLinearMap D).le_opNorm z
    _ = ‖toContinuousLinearMap D‖ / A.minimalStretch * (A.minimalStretch * ‖z‖) := by
      field_simp
    _ ≤ (ε * ‖toContinuousLinearMap A‖) / A.minimalStretch * ‖A z‖ := by
      apply mul_le_mul (div_le_div_of_nonneg_right hD hμ.le)
        (A.minimalStretch_mul_norm_le_norm_apply z) (by positivity)
      exact div_nonneg ((norm_nonneg _).trans hD) hμ.le
    _ = _ := by rw [condTwo_def]; ring

/-- Lower stretch bound under relative perturbation, with no smallness condition. -/
theorem le_norm_add_apply_of_norm_le
    (hD : ‖toContinuousLinearMap D‖ ≤ ε * ‖toContinuousLinearMap A‖) (z : E) :
    (1 - A.condTwo * ε) * A.minimalStretch * ‖z‖ ≤ ‖(A + D) z‖ := by
  rcases le_or_gt ((1 - A.condTwo * ε) * A.minimalStretch) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg z)).trans (norm_nonneg _)
  have hδ := pos_of_mul_pos_left h A.minimalStretch_nonneg
  have hμ := pos_of_mul_pos_right h hδ.le
  have hA : Function.Injective A := by
    by_contra hn
    exact hμ.ne' (A.minimalStretch_eq_zero_of_not_injective hn)
  rw [mul_assoc, LinearMap.add_apply]
  refine (mul_le_mul_of_nonneg_left (A.minimalStretch_mul_norm_le_norm_apply z) hδ.le).trans ?_
  have hrel : ‖A z + D z - A z‖ ≤ A.condTwo * ε * ‖A z‖ := by
    rw [add_sub_cancel_left]
    exact norm_apply_le_condTwo_mul hA hD z
  exact (TauCeti.one_sub_mul_norm_le_and_norm_le_one_add_mul_norm hrel).1

/-- A perturbation of relative size at most `ε` preserves injectivity of `A` if
`A.condTwo * ε < 1`. -/
theorem injective_add_of_condTwo_mul_lt_one (hA : Function.Injective A)
    (hD : ‖toContinuousLinearMap D‖ ≤ ε * ‖toContinuousLinearMap A‖)
    (hκ : A.condTwo * ε < 1) : Function.Injective (A + D) := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact Function.injective_of_subsingleton _
  exact (A + D).minimalStretch_pos_iff.mp
    ((mul_pos (sub_pos.mpr hκ) (A.minimalStretch_pos_iff.mpr hA)).trans_le
      ((A + D).le_minimalStretch_iff.mpr (le_norm_add_apply_of_norm_le hD)))

end LinearMap
