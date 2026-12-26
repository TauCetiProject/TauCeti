/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import TauCeti.Analysis.SpecialFunctions.Jacobi.Bounded
import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Jacobi.Function

/-!
# The boundedness range of the zonal functions `𝔓^τ_{00}(cosh t)`

The zonal matrix element `t ↦ 𝔓^τ_{00}(cosh t)` of `SU(1,1)`, the Legendre function
`P_τ(cosh t)`, is bounded on `[0, ∞)` exactly when `-1 ≤ Re τ ≤ 0`
(`TauCeti.SU11.isBounded_boostMatrixElement_zero_zero_iff`). This strip contains the principal
series `Re τ = -1/2`, the complementary series `-1 < τ < 0` and the trivial representation
`τ = 0`; the strip is symmetric under the reflection `τ ↦ -τ - 1`.

## The argument

The zonal matrix element is the Jacobi function of parameters `(0, 0)`:
`φ_λ^{(0,0)}(t) = 𝔓^{-1/2+iλ/2}_{00}(cosh 2t)`
(`Complex.jacobiFunction_zero_zero_eq_boostMatrixElement`). With `λ = -i(2τ + 1)`, the Jacobi
function `φ_λ^{(0,0)}` is bounded on `ℝ` exactly when `|Im λ| = |2 Re τ + 1| ≤ 1`
(`Complex.bddAbove_jacobiFunction_iff`), that is `-1 ≤ Re τ ≤ 0`. Since
`𝔓^τ_{00}(cosh t)` is even in `t` (`TauCeti.SU11.boostMatrixElement_neg`), its values on
`[0, ∞)` are its values on `ℝ`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.1 (8), p. 312.
-/

public section

open Bornology Complex Set

namespace TauCeti.SU11

/-- **Boundedness range of the zonal functions.** The function `t ↦ 𝔓^τ_{00}(cosh t)` is bounded
on `[0, ∞)` if and only if `-1 ≤ Re τ ≤ 0`. -/
theorem isBounded_boostMatrixElement_zero_zero_iff (τ : ℂ) :
    IsBounded ((fun t => boostMatrixElement τ 0 0 t) '' Ici 0) ↔ -1 ≤ τ.re ∧ τ.re ≤ 0 := by
  -- The values on `[0, ∞)` are the values on `ℝ`, by evenness in `t`.
  have himage : (fun t => boostMatrixElement τ 0 0 t) '' Ici 0 =
      range fun t => boostMatrixElement τ 0 0 t := by
    refine (image_subset_range _ _).antisymm ?_
    rintro _ ⟨t, rfl⟩
    rcases le_total 0 t with ht | ht
    · exact ⟨t, ht, rfl⟩
    · refine ⟨-t, neg_nonneg.2 ht, ?_⟩
      simpa using boostMatrixElement_neg τ 0 0 t
  -- The zonal function is the Jacobi function `φ_λ^{(0,0)}` at `λ = -i(2τ + 1)`, rescaled.
  set lam : ℂ := -I * (2 * τ + 1) with hlam
  have hτ : -1 / 2 + I * lam / 2 = τ := by
    rw [hlam]
    linear_combination (-(2 * τ + 1) / 2) * I_mul_I
  have hrange : (range fun t => ‖jacobiFunction 0 0 lam t‖) =
      range fun t => ‖boostMatrixElement τ 0 0 t‖ := by
    simp only [jacobiFunction_zero_zero_eq_boostMatrixElement, hτ]
    exact Function.Surjective.range_comp (fun s => ⟨s / 2, mul_div_cancel₀ s two_ne_zero⟩)
      fun t => ‖boostMatrixElement τ 0 0 t‖
  have him : lam.im = -(2 * τ.re + 1) := by simp [hlam]
  have hiff := bddAbove_jacobiFunction_iff (α := 0) (β := 0) (by norm_num) (by norm_num) lam
  simp only [ofReal_zero, add_zero, zero_add, hrange, him, abs_neg, abs_le] at hiff
  rw [himage, ← bddAbove_image_norm_iff, ← range_comp, Function.comp_def, hiff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

end TauCeti.SU11
