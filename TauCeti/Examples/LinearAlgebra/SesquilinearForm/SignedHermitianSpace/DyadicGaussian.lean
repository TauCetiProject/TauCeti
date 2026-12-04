/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Decomposition
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo

/-!
# Regression examples: `-1` is not a norm from `ℚ₂(i)`

A Check of HermitianFormsAndLattices §1.2 at the dyadic place. Over `E = ℚ₂(i)`, modelled as
`QuadraticAlgebra ℚ_[2] (-1) 0` with its conjugation, and `F = ℚ₂`:

* `-1` is not a square in `ℚ₂` (`TauCeti.Padic.not_isSquare_neg_one_of_mod_four_ne_one`), so `E`
  is a field;
* `-1` is not a norm from `E`, because the Hilbert symbol `(-1, -1)₂` is `-1`
  (`TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo`);
* hence the hermitian plane `⟨1, 1⟩` over `ℚ₂(i)` is anisotropic, of Witt index `0`: if
  `N(x) + N(y) = 0` with `y ≠ 0`, then `N(x / y) = -1`.

Over `ℚ(i)` the same holds because norms are sums of two rational squares; over `ℚ₂(i)` the
positivity argument is not available and the Hilbert symbol replaces it.
-/

public section

open TauCeti SignedHermitianSpace

namespace TauCeti.DyadicGaussianExamples

/-- The field `ℚ₂(i)`. -/
abbrev E : Type := QuadraticAlgebra ℚ_[2] (-1) 0

/-- **`-1` is not a norm from `ℚ₂(i)`**, since `(-1, -1)₂ = -1`. -/
theorem norm_ne_neg_one (x : E) : QuadraticAlgebra.norm x ≠ -1 := fun h ↦ by
  have h₁ := (hilbertSymbol_eq_one_iff_exists_norm_eq (-1 : ℚ_[2]ˣ) (-1)).2
    ⟨x, by simpa using h⟩
  rw [hilbertSymbol_neg_one_neg_one_padicTwo] at h₁
  exact absurd h₁ (by decide)

/-- If `N(x) + N(y) = 0` in `ℚ₂(i)` then `x = y = 0`. -/
theorem eq_zero_of_star_mul_self_add_eq_zero {x y : E} (h : star x * x + star y * y = 0) :
    x = 0 ∧ y = 0 := by
  rw [mul_comm (star x), mul_comm (star y), ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← map_add,
    map_eq_zero_iff _ (algebraMap ℚ_[2] E).injective] at h
  by_cases hy : y = 0
  · subst hy
    simpa [QuadraticAlgebra.norm_eq_zero_iff_eq_zero] using h
  · have hny : QuadraticAlgebra.norm y ≠ 0 := QuadraticAlgebra.norm_eq_zero_iff_eq_zero.not.2 hy
    refine absurd ?_ (norm_ne_neg_one (x / y))
    have hm := map_mul QuadraticAlgebra.norm (x / y) y
    rw [div_mul_cancel₀ x hy] at hm
    apply mul_right_cancel₀ hny
    linear_combination -hm + h

/-- The conjugation of `ℚ₂(i)` is nontrivial. -/
theorem exists_starRingEnd_ne : ∃ z : E, starRingEnd E z ≠ z :=
  ⟨⟨0, 1⟩, fun h ↦ by
    have h' := congrArg QuadraticAlgebra.im h
    simp only [starRingEnd_apply, QuadraticAlgebra.im_star] at h'
    norm_num at h'⟩

/-- The hermitian plane `⟨1, 1⟩` over `ℚ₂(i)`. -/
noncomputable abbrev planeOneOne : SignedHermitianSpace E (Fin 2 → E) (starRingEnd E) 1 :=
  diagonal (starRingEnd E) 1 ![1, 1] (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp)

/-- **`⟨1, 1⟩` is anisotropic over `ℚ₂(i)`.** -/
theorem anisotropic_planeOneOne : planeOneOne.Anisotropic := by
  rw [anisotropic_iff]
  rintro x hiso
  obtain ⟨hxx, hx⟩ := isIsotropic_def.1 hiso
  simp only [diagonal_form_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, starRingEnd_apply] at hxx
  obtain ⟨h₀, h₁⟩ := eq_zero_of_star_mul_self_add_eq_zero hxx
  exact one_ne_zero (hx 1 (by funext i; fin_cases i <;> simp [h₀, h₁]))

/-- **`⟨1, 1⟩` has Witt index `0` over `ℚ₂(i)`.** -/
theorem wittIndex_planeOneOne : planeOneOne.wittIndex = 0 :=
  (wittIndex_eq_zero_iff exists_starRingEnd_ne).2 anisotropic_planeOneOne

end TauCeti.DyadicGaussianExamples

end
