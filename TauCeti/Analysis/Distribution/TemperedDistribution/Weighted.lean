/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Pairing
public import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Weighted
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Functions of polynomial growth as tempered distributions

A function `g` with values in a complex Banach space need only be integrable after division
by some power of `1 + ‖x‖²` to act on Schwartz functions by integration. This includes functions
with locally integrable singularities, such as `log |x|` on the line.

`TemperedDistribution.ofIntegrableWeighted g k` multiplies the `L¹` distribution of the
weighted function by the polynomial weight. The pairing is the absolutely convergent integral
of `φ • g`. The exponent disappears from the pairing, and two admissible functions define
the same distribution exactly when they agree almost everywhere in finite dimension.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Example 2.3.10, p. 124.
-/

public noncomputable section

open MeasureTheory
open scoped SchwartzMap ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).HasTemperateGrowth]
  [NormedAddCommGroup F] {g f : E → F} {k l : ℕ}

namespace TemperedDistribution

variable [NormedSpace ℂ F] [CompleteSpace F]

open scoped Classical in
/-- The tempered distribution of `g` for the ambient measure when `(1 + ‖x‖²)⁻ᵏ • g` is
integrable, and zero otherwise. -/
def ofIntegrableWeighted (g : E → F) (k : ℕ) : 𝓢'(E, F) :=
  if hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) then
    smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ k : ℝ) : ℂ)) (hg.toL1 _)
  else 0

/-- Recover the distribution as a polynomial multiplier applied to the weighted `L¹` class. -/
theorem ofIntegrableWeighted_of_integrable
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x)) :
    ofIntegrableWeighted g k =
      smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ k : ℝ) : ℂ)) (hg.toL1 _) := by
  rw [ofIntegrableWeighted, dite_eq_left hg]

/-- If the specified weight does not give an integrable function the result is zero. -/
@[simp]
theorem ofIntegrableWeighted_of_not_integrable
    (hg : ¬ Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x)) :
    ofIntegrableWeighted g k = 0 := by
  rw [ofIntegrableWeighted, dite_eq_right hg]

/-- The action of a weighted integrable function on a Schwartz test is the unweighted pairing. -/
@[simp]
theorem ofIntegrableWeighted_apply
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x)) (φ : 𝓢(E, ℂ)) :
    ofIntegrableWeighted g k φ = ∫ x, φ x • g x := by
  have hw : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ k : ℝ) : ℂ)).HasTemperateGrowth := by
    simpa only [Real.rpow_natCast] using
      TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow (H := E) k
  rw [ofIntegrableWeighted_of_integrable hg, Lp.smulLeftCLM_toTemperedDistribution_apply hw]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toL1] with x hx
  rw [hx, Complex.coe_smul, smul_inv_smul₀ (by positivity)]

/-- The zero function defines the zero tempered distribution for every exponent. -/
@[simp]
theorem ofIntegrableWeighted_zero (k : ℕ) : ofIntegrableWeighted (0 : E → F) k = 0 := by
  ext φ
  rw [ofIntegrableWeighted_apply (by simp)]
  simp

/-- Any larger exponent defines the same tempered distribution. -/
theorem ofIntegrableWeighted_eq_of_le
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x)) (hkl : k ≤ l) :
    ofIntegrableWeighted g l = ofIntegrableWeighted g k := by
  ext φ
  rw [ofIntegrableWeighted_apply (hg.inv_one_add_norm_sq_pow_smul_of_le hkl),
    ofIntegrableWeighted_apply hg]

/-- For admissible exponents, equality of distributions is almost everywhere equality of the
underlying functions, even if the two exponents differ. -/
theorem ofIntegrableWeighted_eq_iff [FiniteDimensional ℝ E]
    (hf : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • f x))
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ l)⁻¹ • g x)) :
    ofIntegrableWeighted f k = ofIntegrableWeighted g l ↔ f =ᵐ[volume] g := by
  constructor
  · intro h
    have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts (volume : Measure E)
    refine ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable_of_inv_one_add_norm_sq_pow_smul
      hg.locallyIntegrable_of_inv_one_add_norm_sq_pow_smul fun ψ hψ hc ↦ ?_
    have hcomp : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hc.comp_left rfl
    have he := DFunLike.congr_fun h (hcomp.toSchwartzMap (by fun_prop))
    simpa [ofIntegrableWeighted_apply hf, ofIntegrableWeighted_apply hg] using he
  · intro h
    ext φ
    rw [ofIntegrableWeighted_apply hf, ofIntegrableWeighted_apply hg]
    exact integral_congr_ae (h.mono fun x hx ↦ congrArg (φ x • ·) hx)

end TemperedDistribution
