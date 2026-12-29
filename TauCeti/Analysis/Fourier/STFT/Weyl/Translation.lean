/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Weyl.Basic
public import TauCeti.MeasureTheory.Function.Lp.Translation
public import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Covariance of Weyl quantization

Translating a symbol by a phase point conjugates the operator by its time-frequency
shift. The library translation precomposes with addition, so the parameter for
translation by `z` is `-z`. Compare Luef–Skrettingland, *Convolutions for localization
operators*, Lemma 3.2, p. 9, for integrable symbols. Here the symbol is in L².

In weak form, the cross-Wigner distribution translated by `w` quantizes to the rank-one operator
of the windows shifted by `w`: paired with `W(f, k)` it gives the product of the short-time
Fourier coefficients of `f` and `k` at `w` (`integral_wigner_sub_mul_wigner`).
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate ENNReal

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

/-- Precomposing the symbol with addition of `z` conjugates its Weyl operator by `shift (-z)`. -/
theorem weyl_translateLp (z : E × E) (a : K) :
    weyl (Measure.translateLp volume 2 z a) =
      (shift (-z)).toContinuousLinearMap ∘L weyl a ∘L
        (shift (-z)).toContinuousLinearMap.adjoint := by
  ext f : 1
  obtain ⟨f, rfl⟩ := shift_surjective (-z) f
  refine ext_inner_left ℂ fun k ↦ ?_
  obtain ⟨k, rfl⟩ := shift_surjective (-z) k
  have he : (shift (-z)).toContinuousLinearMap.adjoint (shift (-z) f) = f :=
    DFunLike.congr_fun (shift (-z)).adjoint_comp_self f
  simp only [ContinuousLinearMap.comp_apply, he, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.inner_map_map, inner_weyl_eq_integral]
  simpa only [wigner_shift_shift, sub_neg_eq_add, sub_add_cancel] using
    Measure.integral_translateLp (fun w c ↦ c * wigner (shift (-z) f) (shift (-z) k) w) z a

/-- Precomposing a Wigner symbol with addition of `z` shifts both rank-one vectors by `-z`. -/
@[simp] theorem weyl_translateLp_wignerL2 (z : E × E) (u v : H) :
    weyl (Measure.translateLp volume 2 z (wignerL2 u v)) =
      InnerProductSpace.rankOne ℂ (shift (-z) u) (shift (-z) v) := by
  rw [weyl_translateLp, weyl_wignerL2, InnerProductSpace.rankOne_comp,
    ContinuousLinearMap.adjoint_adjoint, InnerProductSpace.comp_rankOne]
  simp only [LinearIsometry.coe_toContinuousLinearMap]

/-- Pairing the cross-Wigner distribution `W(h, g)` translated by `w` with `W(f, k)` gives the
product of the coefficients of `f` and `k` at `w`, with windows `g` and `h`. This is the weak
form of the rank-one operator with output vector `π(w) h` and test vector `π(w) g`. -/
theorem integral_wigner_sub_mul_wigner (g h f k : H) (w : E × E) :
    ∫ z, wigner h g (z - w) * wigner f k z = stft g f w * conj (stft h k w) :=
  calc ∫ z, wigner h g (z - w) * wigner f k z
      = ∫ z, wignerL2 (shift w h) (shift w g) z * wigner f k z :=
        integral_congr_ae ((coeFn_wignerL2 (shift w h) (shift w g)).mono fun z hz ↦ by
          dsimp only
          rw [hz, wigner_shift_shift])
    _ = ⟪k, weyl (wignerL2 (shift w h) (shift w g)) f⟫_ℂ := (inner_weyl_eq_integral _ k f).symm
    _ = stft g f w * conj (stft h k w) := by
        rw [weyl_wignerL2, InnerProductSpace.rankOne_apply, inner_smul_right, stft_apply,
          stft_apply, inner_conj_symm]

end TauCeti.TimeFrequencyAnalysis
