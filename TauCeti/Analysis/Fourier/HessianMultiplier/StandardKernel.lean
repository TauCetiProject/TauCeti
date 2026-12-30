/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.HessianMultiplier.Basic
public import TauCeti.Analysis.Fourier.MihlinHormander.Kernel

/-!
# The Hessian multipliers are Calderón–Zygmund operators in every dimension

For `v, w` in a real inner product space `E` of dimension `n ≥ 1`, the operator `∂_v ∂_w Δ⁻¹` is
the Fourier multiplier with symbol `m_{v,w}(ξ) = ⟪ξ, v⟫ ⟪ξ, w⟫ / ‖ξ‖²` (`TauCeti.hessianSymbol`).
After a linear change of variables `e` the symbol is `m_{v,w} ∘ e`; the symbols
`⟪ξ, v⟫ ⟪ξ, w⟫ / ξᵀ A ξ` of the second derivatives of solutions of constant-coefficient elliptic
equations `A : D² u = f` have this form. These symbols satisfy Mihlin's condition with a constant
that depends on `e` only through its condition number, so the multipliers have standard kernels
(`ContDiffBump.exists_hasStandardKernel_fourierMultiplierCLM_hessianSymbol_comp`), uniformly over a
class of equations with given ellipticity constants. The method of freezing the coefficients needs
this uniformity for equations with coefficients of vanishing mean oscillation.

The kernel is `ContDiffBump.multiplierKernel` of the symbol, and no fundamental solution is used.
In dimension `n ≥ 3` the kernel of `∂_v ∂_w Δ⁻¹` is also given by the Hessian of the Newtonian
kernel (`TauCeti.hasStandardKernel_fourierMultiplierCLM_hessianSymbolLp`); the argument here covers
dimensions `1` and `2` as well.

## References

* F. Chiarenza, M. Frasca, P. Longo, *Interior `W^{2,p}` estimates for nondivergence elliptic
  equations with discontinuous coefficients*, Ricerche Mat. **40** (1991), 149–168.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III, §1.
-/

public section

noncomputable section

open scoped ENNReal NNReal ContDiff
open MeasureTheory Module

namespace TauCeti

variable {E : Type*} (F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The Hessian multipliers after a linear change of variables are Calderón–Zygmund operators,
uniformly.** Let `E` have dimension `n ≥ 1` and let `κ` be given. There is a constant `C` with the
following property. Let `e` be a linear automorphism of `E` with `c ‖ξ‖ ≤ ‖e ξ‖`, `c > 0`, and
`‖e‖ ≤ κ c`. Then for all `v, w` the Fourier multiplier on `L²(E, F)` with symbol
`ξ ↦ ⟪e ξ, v⟫ ⟪e ξ, w⟫ / ‖e ξ‖²` has a standard kernel with constant `C ‖v‖ ‖w‖` and
exponent `1`, the kernel `φ.multiplierKernel` of the symbol. -/
theorem _root_.ContDiffBump.exists_hasStandardKernel_fourierMultiplierCLM_hessianSymbol_comp
    (φ : ContDiffBump (0 : E)) (κ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (e : E ≃L[ℝ] E) (v w : E) {c : ℝ}, 0 < c → (∀ ξ, c * ‖ξ‖ ≤ ‖e ξ‖) →
      ‖(e : E →L[ℝ] E)‖ ≤ κ * c →
      ∀ m' : Lp ℂ ∞ (volume : Measure E), m' =ᵐ[volume] hessianSymbol v w ∘ e →
        HasStandardKernel (Lp.fourierMultiplierCLM F m')
          (fun x y ↦ φ.multiplierKernel (hessianSymbol v w ∘ e) (x - y)) (C * (‖v‖₊ * ‖w‖₊)) 1 := by
  set N := finrank ℝ E + 2
  obtain ⟨C, hC⟩ := φ.exists_hasStandardKernel_fourierMultiplierCLM F one_pos le_rfl (N := N)
    (by simp only [N]; push_cast; linarith)
  obtain ⟨A₀, hA₀⟩ := exists_norm_iteratedFDeriv_hessianSymbol_comp_le (E := E) N
  refine ⟨C * (A₀ * max 1 κ ^ N), fun e v w {c} hc he hκ m' hm' ↦ ?_⟩
  have hsmooth : ContDiffOn ℝ N (hessianSymbol v w ∘ e) {0}ᶜ :=
    ((contDiffOn_hessianSymbol v w).of_le (by exact_mod_cast le_top)).comp e.contDiff.contDiffOn
      fun ξ hξ ↦ by simpa using hξ
  have h := hC hsmooth (A := A₀ * max 1 κ ^ N * (‖v‖₊ * ‖w‖₊)) (fun k hk ξ hξ ↦ ?_) m' hm'
  · exact h.mono (mul_assoc _ _ _).ge
  · refine (hA₀ e v w hc he k hk ξ hξ).trans ?_
    have hq : (‖(e : E →L[ℝ] E)‖ / c) ^ k ≤ max 1 (κ : ℝ) ^ N :=
      (pow_le_pow_left₀ (by positivity) (((div_le_iff₀ hc).2 hκ).trans (le_max_right _ _)) k).trans
        (pow_le_pow_right₀ (le_max_left _ _) hk)
    push_cast
    gcongr ?_ / _
    calc A₀ * ‖v‖ * ‖w‖ * (‖(e : E →L[ℝ] E)‖ / c) ^ k
        ≤ A₀ * ‖v‖ * ‖w‖ * max 1 (κ : ℝ) ^ N := by gcongr
      _ = _ := by ring

/-- **The operators `∂_v ∂_w Δ⁻¹` are Calderón–Zygmund operators in every dimension `n ≥ 1`**: the
Fourier multiplier on `L²(E, F)` with symbol `⟪ξ, v⟫ ⟪ξ, w⟫ / ‖ξ‖²` has a standard kernel with
constant `C ‖v‖ ‖w‖` and exponent `1`, with `C` independent of `v` and `w`. -/
theorem _root_.ContDiffBump.exists_hasStandardKernel_fourierMultiplierCLM_hessianSymbolLp
    (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ≥0, ∀ v w : E, HasStandardKernel (Lp.fourierMultiplierCLM F (hessianSymbolLp v w))
      (fun x y ↦ φ.multiplierKernel (hessianSymbol v w) (x - y)) (C * (‖v‖₊ * ‖w‖₊)) 1 := by
  obtain ⟨C, hC⟩ := φ.exists_hasStandardKernel_fourierMultiplierCLM_hessianSymbol_comp F 1
  refine ⟨C, fun v w ↦ ?_⟩
  exact hC (.refl ℝ E) v w one_pos (fun ξ ↦ by simp)
    (by simp) _ (coeFn_hessianSymbolLp v w)

end TauCeti
