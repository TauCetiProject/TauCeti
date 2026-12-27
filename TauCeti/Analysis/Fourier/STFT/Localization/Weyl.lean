/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Localization.Trace
public import TauCeti.Analysis.Fourier.STFT.Weyl.Basic
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import TauCeti.Analysis.Convolution.Pairing
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.STFT.Weyl.Translation

/-!
# The Weyl symbol of a localization operator

Localization with analysis window `g`, synthesis window `h` and an integrable mask `m` is the
Weyl quantization of the convolution `m ⋆ W(h, g)` of the mask with the cross-Wigner
distribution of the two windows, taken in the order synthesis window first:

`L_m^{g,h} = Op(m ⋆ W(h, g))`.

The convolution of an integrable function with a square-integrable one is square integrable,
so the symbol is a class in `L²` of phase space for every pair of square-integrable windows.
Pairing the weak Weyl formula with test signals and exchanging the integrals reduces the
identity to the rank-one case: the Wigner distribution translated by `w` quantizes to the
rank-one operator of the windows shifted by `w`.

See Abreu–Gröchenig–Romero, *Harmonic analysis in phase space and finite Weyl–Heisenberg
ensembles*, (2.18), for equal windows, and Luef–Skrettingland, *Convolutions for localization
operators*, Corollary 6.4.1, p. 21, in transformed coordinates.

## Main declarations

* `TauCeti.TimeFrequencyAnalysis.localizationSymbol`: the symbol `m ⋆ W(h, g)`, as a bounded
  linear map from integrable masks into `L²` of phase space.
* `TauCeti.TimeFrequencyAnalysis.weyl_localizationSymbol`: its Weyl operator is the trace-class
  localization operator of the mask.
* `TauCeti.TimeFrequencyAnalysis.localization_eq_weyl_localizationSymbol`: the same identity for
  the compression by a mask that is both integrable and essentially bounded.
* `TauCeti.TimeFrequencyAnalysis.localization_weyl`: every integrable mask function gives a
  localization operator with an explicit square-integrable Weyl symbol.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped InnerProductSpace ComplexConjugate ENNReal Convolution

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

local notation "M" => Lp ℂ 1 (volume : Measure (E × E))

/-- The Weyl operator of any `L²` representative of `m ⋆ W(h, g)` satisfies the weak
localization formula with analysis window `g` and synthesis window `h`, for every integrable
mask `m`. -/
theorem isLocalization_weyl_of_ae_eq_convolution (g h : H) {m : E × E → ℂ} (hm : Integrable m)
    {a : K} (ha : ⇑a =ᵐ[volume] m ⋆[ContinuousLinearMap.mul ℂ ℂ] wigner h g) :
    IsLocalization g h m (weyl a) := by
  rw [isLocalization_iff]
  intro k f
  rw [inner_weyl_eq_integral]
  calc ∫ z, a z * wigner f k z
      = ∫ z, ContinuousLinearMap.mul ℂ ℂ (wigner f k z)
          ((m ⋆[ContinuousLinearMap.mul ℂ ℂ] wigner h g) z) :=
        integral_congr_ae (ha.mono fun z hz ↦ by
          dsimp only
          rw [hz, ContinuousLinearMap.mul_apply', mul_comm])
    _ = ∫ w, ∫ z, ContinuousLinearMap.mul ℂ ℂ (wigner f k z)
          (ContinuousLinearMap.mul ℂ ℂ (m w) (wigner h g (z - w))) :=
        hm.integral_bilin_convolution_eq_integral_integral_comp_sub (memLp_wigner h g)
          (memLp_wigner f k) _ _
    _ = ∫ w, m w * stft g f w * conj (stft h k w) := by
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        simp only [ContinuousLinearMap.mul_apply']
        simp_rw [mul_left_comm (wigner f k _), mul_comm (wigner f k _)]
        rw [integral_const_mul, integral_wigner_sub_mul_wigner, mul_assoc]

/-- An integrable mask convolved with the cross-Wigner distribution of the windows is square
integrable. -/
theorem memLp_convolution_wigner (g h : H) {m : E × E → ℂ} (hm : Integrable m) :
    MemLp (m ⋆[ContinuousLinearMap.mul ℂ ℂ] wigner h g) 2 :=
  hm.memLp_convolution _ (memLp_wigner h g) one_le_two

/-- The Weyl symbol `m ⋆ W(h, g)` of localization with analysis window `g`, synthesis window `h`
and an integrable mask `m`, as a bounded linear map into `L²` of phase space. -/
def localizationSymbol (g h : H) : M →L[ℂ] K :=
  (Lp.addConvolutionL volume 2).flip (wignerL2 h g)

theorem localizationSymbol_apply (g h : H) (m : M) :
    localizationSymbol g h m = Lp.addConvolutionL volume 2 m (wignerL2 h g) :=
  (rfl)

/-- Almost everywhere the symbol is the convolution of the mask with `W(h, g)`. -/
theorem coeFn_localizationSymbol (g h : H) (m : M) :
    ⇑(localizationSymbol g h m) =ᵐ[volume] ⇑m ⋆[ContinuousLinearMap.mul ℂ ℂ] wigner h g := by
  have hL : ContinuousLinearMap.lsmul ℂ ℂ = ContinuousLinearMap.mul ℂ ℂ := by
    ext
    simp
  rw [localizationSymbol_apply, ← hL, ← convolution_congr _ .rfl (coeFn_wignerL2 h g)]
  exact Lp.coeFn_addConvolutionL _ _

/-- Young's inequality bounds the symbol by both window norms. -/
theorem norm_localizationSymbol_le (g h : H) : ‖localizationSymbol g h‖ ≤ ‖g‖ * ‖h‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun m ↦ by
    simpa only [localizationSymbol_apply, norm_wignerL2, mul_comm ‖m‖] using
      Lp.norm_addConvolutionL_apply_le m (wignerL2 h g)

/-- **The Weyl symbol of localization.** The trace-class localization operator with analysis
window `g`, synthesis window `h` and integrable mask `m` is the Weyl quantization of
`m ⋆ W(h, g)`. -/
@[simp] theorem weyl_localizationSymbol (g h : H) (m : M) :
    weyl (localizationSymbol g h m) = (localizationL1 g h m).toContinuousLinearMap :=
  (isLocalization_weyl_of_ae_eq_convolution g h (L1.integrable_coeFn m)
    (coeFn_localizationSymbol g h m)).unique (isLocalization_localizationL1 g h m)

/-- For a mask that is both integrable and essentially bounded, the compression of the
multiplication operator by the analysis maps is the Weyl quantization of `m ⋆ W(h, g)`. -/
theorem localization_eq_weyl_localizationSymbol (g h : H) (m : M)
    (n : Lp ℂ ∞ (volume : Measure (E × E))) (hmn : ⇑m =ᵐ[volume] ⇑n) :
    localization g h n = weyl (localizationSymbol g h m) := by
  rw [weyl_localizationSymbol, localizationL1_eq_localization g h m n hmn]

/-- For every integrable mask function `m` there is an operator satisfying the weak
localization formula with analysis window `g` and synthesis window `h`, and it is the Weyl
operator of a square-integrable symbol equal almost everywhere to
`z ↦ ∫ w, m w * W(h, g)(z - w)`. -/
theorem localization_weyl (g h : H) {m : E × E → ℂ} (hm : Integrable m) :
    ∃ (a : K) (T : H →L[ℂ] H), IsLocalization g h m T ∧ IsWeyl a T ∧
      ⇑a =ᵐ[volume] fun z ↦ ∫ w, m w * wigner h g (z - w) :=
  ⟨_, _, isLocalization_weyl_of_ae_eq_convolution g h hm
    (memLp_convolution_wigner g h hm).coeFn_toLp, isWeyl_weyl _,
    (memLp_convolution_wigner g h hm).coeFn_toLp⟩

end TauCeti.TimeFrequencyAnalysis
