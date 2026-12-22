/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Parseval's identity for differences of translates on the torus

Translating a function `g` on the unit torus `UnitAddTorus d = (ℝ / ℤ)^d` by `τ` multiplies its
`n`-th Fourier coefficient by `e_n(τ)` (`UnitAddTorus.mFourierCoeff_comp_add`). Parseval's identity
(`TauCeti.UnitAddTorus.hasSum_sq_mFourierCoeff_of_memLp`) applied to `g(· + τ) - g` then gives
`∑ₙ ‖(e_n(τ) - 1) ĝ(n)‖² = ∫ ‖g(· + τ) - g‖² ≤ sup ‖g(· + τ) - g‖²`, which turns a modulus of
continuity of `g` into a bound on its Fourier coefficients.

## Main results

* `TauCeti.UnitAddTorus.sum_sq_norm_mFourier_sub_one_mul_mFourierCoeff_le`: the Fourier
  coefficients of the difference `g(· + τ) - g` of a continuous function are controlled by its
  supremum.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

/-- **Fourier coefficients of a difference of translates.** If a continuous function `g` on the
torus moves by at most `M` under the translation by `τ`, then the coefficients
`(e_n(τ) - 1) ĝ(n)` of `g(· + τ) - g` have square sum at most `M²`. -/
theorem sum_sq_norm_mFourier_sub_one_mul_mFourierCoeff_le {g : C(UnitAddTorus d, ℂ)}
    {τ : UnitAddTorus d} {M : ℝ} (hg : ∀ z, ‖g (z + τ) - g z‖ ≤ M) (s : Finset (d → ℤ)) :
    ∑ n ∈ s, ‖(mFourier n τ - 1) * mFourierCoeff g n‖ ^ 2 ≤ M ^ 2 := by
  let G : C(UnitAddTorus d, ℂ) := g.comp (ContinuousMap.addRight τ) - g
  have hG (z : UnitAddTorus d) : G z = g (z + τ) - g z := rfl
  have hcoeff (n : d → ℤ) :
      mFourierCoeff G n = (mFourier n τ - 1) * mFourierCoeff g n := by
    have hint : Integrable (fun z ↦ g (z + τ)) :=
      (g.comp (ContinuousMap.addRight τ)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [show (G : UnitAddTorus d → ℂ) = (fun z ↦ g (z + τ)) - g from funext hG,
      mFourierCoeff_sub hint (g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)), mFourierCoeff_comp_add, smul_eq_mul, sub_mul,
      one_mul]
  have hpars := hasSum_sq_mFourierCoeff_of_memLp
    (MemLp.of_bound G.continuous.aestronglyMeasurable ‖G‖ (.of_forall G.norm_coe_le_norm))
  simp only [hcoeff] at hpars
  refine (sum_le_hasSum s (fun _ _ ↦ by positivity) hpars).trans ?_
  calc ∫ z, ‖G z‖ ^ 2 ≤ ∫ _ : UnitAddTorus d, M ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
          (integrable_const _) (Filter.Eventually.of_forall fun z ↦ ?_)
        exact pow_le_pow_left₀ (norm_nonneg _) (hG z ▸ hg z) 2
    _ = M ^ 2 := by simp

end TauCeti.UnitAddTorus
