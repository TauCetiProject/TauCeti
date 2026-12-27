/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Localization.Trace
public import TauCeti.Analysis.Fourier.STFT.Weyl.Basic
import TauCeti.Analysis.Convolution.Pairing
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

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

/-- Young's inequality for the symbol: `‖m ⋆ W(h, g)‖₂ ≤ ‖m‖₁ ‖g‖₂ ‖h‖₂`. -/
private theorem norm_toLp_convolution_wigner_le (g h : H) (m : M) :
    ‖(memLp_convolution_wigner g h (L1.integrable_coeFn m)).toLp _‖ ≤ ‖g‖ * ‖h‖ * ‖m‖ := by
  have hb : eLpNorm (wigner h g) 2 volume = ENNReal.ofReal (‖g‖ * ‖h‖) := by
    rw [← eLpNorm_congr_ae (coeFn_wignerL2 h g), ← norm_wignerL2, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hY := eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
    (Lp.aestronglyMeasurable m) (memLp_wigner h g).aestronglyMeasurable one_le_two
  have hfin : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm m 1 volume *
      eLpNorm (wigner h g) 2 volume ≠ ∞ := by
    rw [hb]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top (Lp.eLpNorm_ne_top m))
      ENNReal.ofReal_ne_top
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono hfin hY).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, hb,
    ENNReal.toReal_ofReal (by positivity), ← Lp.norm_def]
  calc ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖m‖ * (‖g‖ * ‖h‖) ≤ 1 * ‖m‖ * (‖g‖ * ‖h‖) := by
        gcongr
        exact ContinuousLinearMap.opNorm_mul_le ℂ ℂ
    _ = ‖g‖ * ‖h‖ * ‖m‖ := by ring

private theorem weyl_toLp_convolution_wigner (g h : H) (m : M) :
    weyl ((memLp_convolution_wigner g h (L1.integrable_coeFn m)).toLp _) =
      (localizationL1 g h m).toContinuousLinearMap :=
  (isLocalization_weyl_of_ae_eq_convolution g h (L1.integrable_coeFn m)
    (MemLp.coeFn_toLp _)).unique
    (isLocalization_localizationL1 g h m)

/-- The Weyl symbol `m ⋆ W(h, g)` of localization with analysis window `g`, synthesis window `h`
and an integrable mask `m`, as a bounded linear map into `L²` of phase space. -/
def localizationSymbol (g h : H) : M →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun m := (memLp_convolution_wigner g h (L1.integrable_coeFn m)).toLp _
      map_add' m n := weyl_injective <| by
        rw [map_add, weyl_toLp_convolution_wigner, weyl_toLp_convolution_wigner,
          weyl_toLp_convolution_wigner, map_add, OperatorGauge.Carrier.toContinuousLinearMap_add]
      map_smul' c m := weyl_injective <| by
        rw [RingHom.id_apply, map_smul, weyl_toLp_convolution_wigner,
          weyl_toLp_convolution_wigner, map_smul,
          OperatorGauge.Carrier.toContinuousLinearMap_smul] }
    (‖g‖ * ‖h‖) (norm_toLp_convolution_wigner_le g h)

theorem localizationSymbol_apply (g h : H) (m : M) :
    localizationSymbol g h m = (memLp_convolution_wigner g h (L1.integrable_coeFn m)).toLp _ :=
  (rfl)

/-- Almost everywhere the symbol is the convolution of the mask with `W(h, g)`. -/
theorem coeFn_localizationSymbol (g h : H) (m : M) :
    ⇑(localizationSymbol g h m) =ᵐ[volume] ⇑m ⋆[ContinuousLinearMap.mul ℂ ℂ] wigner h g := by
  rw [localizationSymbol_apply]
  exact MemLp.coeFn_toLp _

/-- Young's inequality bounds the symbol by both window norms. -/
theorem norm_localizationSymbol_le (g h : H) : ‖localizationSymbol g h‖ ≤ ‖g‖ * ‖h‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **The Weyl symbol of localization.** The trace-class localization operator with analysis
window `g`, synthesis window `h` and integrable mask `m` is the Weyl quantization of
`m ⋆ W(h, g)`. -/
theorem weyl_localizationSymbol (g h : H) (m : M) :
    weyl (localizationSymbol g h m) = (localizationL1 g h m).toContinuousLinearMap :=
  weyl_toLp_convolution_wigner g h m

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
