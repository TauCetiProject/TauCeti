/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Nontangential smooth maximal functions of Schwartz kernels are bounded by the maximal function

For a Schwartz function `φ` on a finite-dimensional real normed space `E`, any aperture `α` and
any order `k : ℕ`, the nontangential smooth maximal function `M^*_{α, φ} f` is at most
`K * ENNReal.ofReal (2 ^ k * (‖φ‖_{0,0} + ‖φ‖_{k,0})) * M f`, where `M f` is the centred
Hardy–Littlewood maximal function, `‖φ‖_{j,0}` is the Schwartz seminorm
`SchwartzMap.seminorm ℝ j 0 φ`, and `K = ∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-k))`
does not depend on `φ`. For `k > finrank ℝ E` the constant `K` is finite
(`TauCeti.lintegral_ofReal_one_add_max_sub_zero_rpow_neg_ne_top`), so one finite constant works
for all `φ` with bounded seminorms, as needed for the grand maximal function. The proof combines
the decay `SchwartzMap.eNorm_le_ofReal_mul_ofReal_one_add_norm_rpow_neg` with
`TauCeti.nontangentialSmoothMaximalFunction_le_lintegral_mul_maximalFunction`, the nontangential
bound for kernels with a radially decreasing majorant.

## Main statements

* `SchwartzMap.nontangentialSmoothMaximalFunction_le_mul_maximalFunction`:
  the bound with this constant.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.1 and Chapter III, §1.1.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal SchwartzMap

namespace SchwartzMap

open TauCeti

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- **Nontangential Hardy–Littlewood majorization for Schwartz kernels, explicit constant.** For
every Schwartz function `φ`, aperture `α`, order `k : ℕ`, and `f` with `‖f ·‖ₑ` almost everywhere
measurable,
`nontangentialSmoothMaximalFunction μ α φ f x ≤ K * ENNReal.ofReal (2 ^ k *
(SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ k 0 φ)) * maximalFunction μ f x`,
where `K = ∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-k)) ∂μ` does not depend on `φ`. -/
theorem nontangentialSmoothMaximalFunction_le_mul_maximalFunction (φ : 𝓢(E, 𝕜)) (α : ℝ) (k : ℕ)
    {f : E → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x ≤
      (∫⁻ z, ENNReal.ofReal ((1 + max (‖z‖ - α) 0) ^ (-(k : ℝ))) ∂μ) *
        ENNReal.ofReal (2 ^ k * (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ k 0 φ)) *
          maximalFunction μ f x := by
  have hanti : AntitoneOn (fun s : ℝ ↦ ENNReal.ofReal
      (2 ^ k * (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ k 0 φ)) *
        ENNReal.ofReal ((1 + s) ^ (-(k : ℝ)))) (Ici 0) := fun a ha b hb hab ↦
    mul_le_mul_right (antitoneOn_ofReal_one_add_rpow_neg (Nat.cast_nonneg k) ha hb hab) _
  refine (nontangentialSmoothMaximalFunction_le_lintegral_mul_maximalFunction hanti
    (.of_forall (φ.eNorm_le_ofReal_mul_ofReal_one_add_norm_rpow_neg k)) hf x).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ac_rfl

end SchwartzMap
