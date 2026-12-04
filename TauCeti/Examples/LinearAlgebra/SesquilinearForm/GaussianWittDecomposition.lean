/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Decomposition
import TauCeti.Algebra.QuadraticAlgebra.Discriminant

/-!
# Hermitian planes over `ℚ(i)`: Witt index and norms

Over `E = ℚ(i)`, modelled as `QuadraticAlgebra ℚ (-1) 0` with its conjugation, and `F = ℚ`:

* the norm of `x = a + bi` is `N(x) = a² + b²` (`QuadraticAlgebra.norm`), so `N(i) = 1` and,
  the norm being nonnegative (`QuadraticAlgebra.norm_nonneg_of_discr_nonpos`), `-1` is not a norm
  from `ℚ(i)`;
* the plane `⟨1, 1⟩` (form `star x₀ * y₀ + star x₁ * y₁`) is anisotropic, because
  `N(x₀) + N(x₁) = 0` forces `x₀ = x₁ = 0`, so its Witt index is `0`;
* the plane `⟨1, -1⟩` has Witt index `1`, since it is equivalent to the hyperbolic plane.
-/

public section

open TauCeti SignedHermitianSpace

/-- `ℚ(i)` is a field: `-1` is not a rational square. -/
local instance TauCeti.GaussianWittExamples.instFactNotIsSquareNegOne :
    Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

namespace TauCeti.GaussianWittExamples

/-- The Gaussian rationals `ℚ(i)`. -/
abbrev E : Type := QuadraticAlgebra ℚ (-1) 0

/-- `N(i) = 1`. -/
theorem norm_i : QuadraticAlgebra.norm (⟨0, 1⟩ : E) = 1 := by
  simp [QuadraticAlgebra.norm_def]

/-- `-1` is not a norm from `ℚ(i)`: norms are nonnegative, as the discriminant is `-4`. -/
theorem norm_ne_neg_one (x : E) : QuadraticAlgebra.norm x ≠ -1 := fun h ↦ by
  linarith [QuadraticAlgebra.norm_nonneg_of_discr_nonpos
    (by norm_num [QuadraticAlgebra.discr_def] : QuadraticAlgebra.discr (-1 : ℚ) 0 ≤ 0) x]

/-- The conjugation of `ℚ(i)` is nontrivial. -/
theorem exists_starRingEnd_ne : ∃ z : E, starRingEnd E z ≠ z :=
  ⟨⟨0, 1⟩, fun h ↦ by
    have h' := congrArg QuadraticAlgebra.im h
    simp only [starRingEnd_apply, QuadraticAlgebra.im_star] at h'
    norm_num at h'⟩

/-- The hermitian plane `⟨1, 1⟩` over `ℚ(i)`. -/
noncomputable abbrev planeOneOne : SignedHermitianSpace E (Fin 2 → E) (starRingEnd E) 1 :=
  diagonal (starRingEnd E) 1 ![1, 1] (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp)

/-- **`⟨1, 1⟩` is anisotropic over `ℚ(i)`.** -/
theorem anisotropic_planeOneOne : planeOneOne.Anisotropic := by
  rw [anisotropic_iff]
  rintro x hiso
  obtain ⟨hxx, hx⟩ := isIsotropic_def.1 hiso
  simp only [diagonal_form_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, starRingEnd_apply] at hxx
  -- `star z * z` is `N(z)`, and `N(x₀) + N(x₁) = 0` with both norms nonnegative
  rw [mul_comm (star (x 0)), mul_comm (star (x 1)),
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    ← map_add, map_eq_zero_iff _ (algebraMap ℚ E).injective] at hxx
  have hnn := QuadraticAlgebra.norm_nonneg_of_discr_nonpos
    (by norm_num [QuadraticAlgebra.discr_def] : QuadraticAlgebra.discr (-1 : ℚ) 0 ≤ 0)
  obtain ⟨h₀, h₁⟩ := (add_eq_zero_iff_of_nonneg (hnn _) (hnn _)).1 hxx
  exact one_ne_zero (hx 1 (by
    funext i
    fin_cases i <;>
      simp [QuadraticAlgebra.norm_eq_zero_iff_eq_zero.1 h₀,
        QuadraticAlgebra.norm_eq_zero_iff_eq_zero.1 h₁]))

/-- **`⟨1, 1⟩` has Witt index `0` over `ℚ(i)`.** -/
theorem wittIndex_planeOneOne : planeOneOne.wittIndex = 0 :=
  (wittIndex_eq_zero_iff exists_starRingEnd_ne).2 anisotropic_planeOneOne

/-- **`⟨1, -1⟩` has Witt index `1` over `ℚ(i)`**, being equivalent to the hyperbolic plane by
`equivalent_hyperbolic_diagonal`. -/
theorem wittIndex_planeOneNegOne :
    (diagonal (starRingEnd E) 1 ![1, -1] (fun i ↦ by fin_cases i <;> simp)
      (fun i ↦ by fin_cases i <;> simp)).wittIndex = 1 := by
  rw [← (equivalent_hyperbolic_diagonal exists_starRingEnd_ne (a := 1) (ε := 1) (by simp)
    one_ne_zero).wittIndex_eq, wittIndex_hyperbolic, Fintype.card_fin]

end TauCeti.GaussianWittExamples
