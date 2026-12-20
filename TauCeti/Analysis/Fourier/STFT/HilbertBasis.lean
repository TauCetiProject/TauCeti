/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Fourier.STFT.Moyal
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Hilbert bases of phase space from the short-time Fourier transform

Let `E` be a finite-dimensional real inner product space. The short-time Fourier transforms
`V_g f` of all windows `g` and signals `f` in `L²(E)` span a dense subspace of `L²(E × E)`: only
`F = 0` is orthogonal to all of them
(`TauCeti.TimeFrequencyAnalysis.eq_zero_of_forall_inner_analysis_eq_zero`). With Moyal's
orthogonality relations it follows that, for Hilbert bases `b` and `c` of `L²(E)`, the functions
`V_{b i} (c j)` form a Hilbert basis of `L²(E × E)`
(`TauCeti.TimeFrequencyAnalysis.analysisHilbertBasis`).

Shifting window and signal together multiplies the transform by a character of `E × E`
(`TauCeti.TimeFrequencyAnalysis.stft_shift_shift`). So if `F` is orthogonal to all transforms, the
integrable function `conj (V_g f) F` has vanishing Fourier transform, and `F` vanishes almost
everywhere off the common zeros of the functions `V_g f`, of which there are none.

## Main definitions

* `TauCeti.TimeFrequencyAnalysis.analysisHilbertBasis b c`: the Hilbert basis `V_{b i} (c j)` of
  `L²(E × E)`.

## Main results

* `TauCeti.TimeFrequencyAnalysis.stft_shift_shift`: the transform of a common shift of window and
  signal.
* `TauCeti.TimeFrequencyAnalysis.eq_zero_of_forall_inner_analysis_eq_zero`: completeness of the
  short-time Fourier transforms.
* `TauCeti.TimeFrequencyAnalysis.analysisHilbertBasis_apply`,
  `TauCeti.TimeFrequencyAnalysis.coeFn_analysisHilbertBasis`: the vectors of the basis.

## References

* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory Complex TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

/-- Shifting the window and the signal by the same `z` multiplies the short-time Fourier transform
by the character `w ↦ e^{2πi (⟪w.1, z.2⟫ - ⟪z.1, w.2⟫)}`. -/
theorem stft_shift_shift (g f : H) (z w : E × E) :
    stft (shift z g) (shift z f) w =
      (Real.fourierChar (⟪w.1, z.2⟫_ℝ - ⟪z.1, w.2⟫_ℝ) : ℂ) * stft g f w := by
  have h : stft (shift z g) (shift z f) w =
      conj (Real.fourierChar (-⟪w.1, z.2⟫_ℝ) : ℂ) * stft g (shift z f) (w + z) := by
    rw [stft_apply, shift_shift, inner_smul_left, stft_apply]
  rw [h, stft_shift, add_sub_cancel_right, ← mul_assoc, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, neg_neg, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

/-- If `F` is orthogonal to the transforms of all common shifts of `g` and `f`, then
`conj (V_g f) F` vanishes almost everywhere. -/
private theorem conj_stft_mul_ae_eq_zero {F : K} (g f : H)
    (hF : ∀ z, ⟪analysis (shift z g) (shift z f), F⟫_ℂ = 0) :
    ∀ᵐ w, conj (stft g f w) * F w = 0 := by
  set G : E × E → ℂ := fun w ↦ conj (stft g f w) * F w
  have hG : Integrable G := (memLp_stft g f).star.integrable_mul (Lp.memLp F)
  -- transport to the Hilbert space `WithLp 2 (E × E)`, where the Fourier transform is defined
  have hp := WithLp.volume_preserving_ofLp E E
  have hG' : Integrable (G ∘ WithLp.ofLp : WithLp 2 (E × E) → ℂ) :=
    hp.integrable_comp_of_integrable hG
  have h0 : 𝓕 (G ∘ WithLp.ofLp : WithLp 2 (E × E) → ℂ) = 0 := by
    funext ξ
    let φ : E × E → ℂ := fun w ↦
      (Real.fourierChar (-(⟪w.1, ξ.ofLp.1⟫_ℝ + ⟪w.2, ξ.ofLp.2⟫_ℝ)) : ℂ) * G w
    calc 𝓕 (G ∘ WithLp.ofLp : WithLp 2 (E × E) → ℂ) ξ
        = ∫ v : WithLp 2 (E × E), φ (WithLp.ofLp v) := by
          simp only [Real.fourier_eq, WithLp.prod_inner_apply, Circle.smul_def, smul_eq_mul, φ,
            Function.comp_apply]
      _ = ∫ w, φ w := hp.integral_comp (MeasurableEquiv.toLp 2 (E × E)).symm.measurableEmbedding φ
      _ = ⟪analysis (shift (-ξ.ofLp.2, ξ.ofLp.1) g) (shift (-ξ.ofLp.2, ξ.ofLp.1) f), F⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_analysis (shift (-ξ.ofLp.2, ξ.ofLp.1) g)
            (shift (-ξ.ofLp.2, ξ.ofLp.1) f)] with w hw
          simp only [hw, stft_shift_shift, RCLike.inner_apply', map_mul, φ, G]
          rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, inner_neg_left, sub_neg_eq_add,
            real_inner_comm ξ.ofLp.2, mul_assoc]
      _ = 0 := hF _
  have hae := hG'.ae_eq_zero_of_fourier_eq_zero h0
  exact (WithLp.volume_preserving_toLp E E).quasiMeasurePreserving.ae hae

/-- **Completeness of the short-time Fourier transforms.** Only `F = 0` in `L²(E × E)` is
orthogonal to the transforms `V_g f` of all windows `g` and all signals `f`. -/
theorem eq_zero_of_forall_inner_analysis_eq_zero {F : K}
    (hF : ∀ g f : H, ⟪analysis g f, F⟫_ℂ = 0) : F = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : H, g ≠ 0 :=
    ⟨indicatorConstLp 2 measurableSet_ball (measure_ball_lt_top (x := 0) (r := 1)).ne 1, by
      simp [indicatorConstLp_eq_zero_iff, (Metric.measure_ball_pos volume (0 : E) one_pos).ne']⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have h : ∀ᵐ w, ∀ n, conj (stft g (TopologicalSpace.denseSeq H n) w) * F w = 0 :=
    ae_all_iff.2 fun n ↦ conj_stft_mul_ae_eq_zero g _ fun z ↦ hF _ _
  refine (Lp.eq_zero_iff_ae_eq_zero).2 (h.mono fun w hw ↦ ?_)
  by_contra hFw
  rw [Pi.zero_apply] at hFw
  -- otherwise the shifted window is orthogonal to a dense sequence
  have hgw : shift w g = 0 :=
    (TopologicalSpace.denseRange_denseSeq H).eq_zero_of_inner_right ℂ <| by
      simpa [stft_apply, hFw] using hw
  exact hg ((map_eq_zero_iff _ (shift w).injective).1 hgw)

variable {ι κ : Type*}

private theorem orthonormal_analysis (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) :
    Orthonormal ℂ fun i : ι × κ ↦ analysis (b i.1) (c i.2) := by
  classical
  refine orthonormal_iff_ite.2 fun i j ↦ ?_
  rw [inner_analysis, orthonormal_iff_ite.1 c.orthonormal, orthonormal_iff_ite.1 b.orthonormal]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
    simp [Prod.ext_iff, h₁, h₂, eq_comm (a := j.1)]

private theorem eq_zero_of_forall_inner_analysis_basis_eq_zero (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ H) {F : K}
    (hF : ∀ i j, ⟪analysis (b i) (c j), F⟫_ℂ = 0) : F = 0 := by
  refine eq_zero_of_forall_inner_analysis_eq_zero fun g f ↦ ?_
  -- `g ↦ ⟪V_g f, F⟫` is linear and continuous, and vanishes on the basis `b`
  let L : H →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun g ↦ ⟪analysis g f, F⟫_ℂ
      map_add' := fun g h ↦ by simp [analysis_add, inner_add_left]
      map_smul' := fun a g ↦ by simp [inner_smul_left] }
    (‖f‖ * ‖F‖) fun g : H ↦ (norm_inner_le_norm (analysis g f) F).trans_eq (by
      rw [norm_analysis]
      ring)
  have hL : L = 0 := b.ext_continuousLinearMap fun i ↦ by
    have h : (analysis (b i)).adjoint F = 0 := c.eq_zero_of_forall_inner_eq_zero fun j ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, hF, map_zero]
    have : ⟪analysis (b i) f, F⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_zero_right]
    simpa [L] using this
  simpa [L] using congr($hL g)

/-- For Hilbert bases `b` and `c` of `L²(E)`, the Hilbert basis of `L²(E × E)` whose vector at
`(i, j)` is the short-time Fourier transform of `c j` with window `b i`. -/
def analysisHilbertBasis (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) :
    HilbertBasis (ι × κ) ℂ K :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_analysis b c) <|
    (Submodule.eq_bot_iff _).2 fun _ hF ↦
      eq_zero_of_forall_inner_analysis_basis_eq_zero b c fun i j ↦
        (Submodule.mem_orthogonal _ _).1 hF _ (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- The vector of `analysisHilbertBasis b c` at `(i, j)` is the transform of `c j` with window
`b i`. -/
@[simp]
theorem analysisHilbertBasis_apply (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (i : ι × κ) :
    analysisHilbertBasis b c i = analysis (b i.1) (c i.2) := by
  rw [analysisHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- The vector of `analysisHilbertBasis b c` at `(i, j)` is represented by the continuous function
`stft (b i) (c j)`. -/
theorem coeFn_analysisHilbertBasis (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (i : ι × κ) :
    ⇑(analysisHilbertBasis b c i) =ᵐ[volume] stft (b i.1) (c i.2) := by
  rw [analysisHilbertBasis_apply]
  exact coeFn_analysis _ _

end TauCeti.TimeFrequencyAnalysis
