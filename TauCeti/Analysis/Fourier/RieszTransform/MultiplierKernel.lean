/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.MihlinHormander.Kernel
public import TauCeti.Analysis.Fourier.RieszTransform.Kernel
public import Mathlib.Basic.Real.Sign
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Uniqueness

/-!
# The Littlewood–Paley series of the Riesz symbol sums to the Riesz kernel

The Riesz transform in the direction `v` has the symbol `-i ⟪ξ, v⟫ / ‖ξ‖` (`TauCeti.rieszSymbol`),
which satisfies Mihlin's condition of every order. So it has two descriptions as a
Calderón–Zygmund operator: with the explicit kernel `c_n ⟪z, v⟫ / ‖z‖ ^ (n + 1)`
(`TauCeti.rieszKernel`, `TauCeti.hasStandardKernel_rieszTransform`), and with the kernel
`ContDiffBump.multiplierKernel` that the theory of Mihlin multipliers attaches to its symbol. An
operator determines its kernel off the diagonal, so the two agree
(`ContDiffBump.multiplierKernel_rieszSymbol`).

In dimension one the symbol is `-i sign ξ`, and the kernel is the kernel `1 / (π x)` of the Hilbert
transform (`ContDiffBump.multiplierKernel_neg_I_mul_sign`).

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 5.1.
-/

public section

noncomputable section

open MeasureTheory Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The kernel of the Riesz symbol is the Riesz kernel**: away from the origin, the
Littlewood–Paley series of `-i ⟪ξ, v⟫ / ‖ξ‖` sums to `c_n ⟪x, v⟫ / ‖x‖ ^ (n + 1)`. -/
theorem _root_.ContDiffBump.multiplierKernel_rieszSymbol [Nontrivial E] (φ : ContDiffBump (0 : E))
    (v : E) {x : E} (hx : x ≠ 0) :
    φ.multiplierKernel (rieszSymbol v) x = (rieszKernel v x : ℂ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((finrank ℝ E : ℝ) + 1)
  obtain ⟨C, hC⟩ := φ.exists_hasStandardKernel_fourierMultiplierCLM_of_smul_eq ℂ one_pos le_rfl hN
    ((contDiffOn_rieszSymbol v).of_le (by exact_mod_cast le_top))
    (fun t ht ξ ↦ rieszSymbol_smul_right ht v ξ) (coeFn_rieszSymbolLp v)
  rw [← rieszTransform_def] at hC
  simpa using hC.unique (hasStandardKernel_rieszTransform v) hx

/-- **The kernel of the Hilbert transform.** On the real line, the Littlewood–Paley series of the
symbol `-i sign ξ` sums to `1 / (π x)` at every `x ≠ 0`. -/
theorem _root_.ContDiffBump.multiplierKernel_neg_I_mul_sign (φ : ContDiffBump (0 : ℝ)) {x : ℝ}
    (hx : x ≠ 0) :
    φ.multiplierKernel (fun ξ : ℝ ↦ -Complex.I * (Real.sign ξ : ℂ)) x =
      ((1 / (Real.pi * x) : ℝ) : ℂ) := by
  have h : (fun ξ : ℝ ↦ -Complex.I * (Real.sign ξ : ℂ)) = rieszSymbol (1 : ℝ) := by
    ext ξ
    rw [rieszSymbol_real, one_mul]
  rw [h, φ.multiplierKernel_rieszSymbol 1 hx, rieszKernel_real]

end TauCeti
