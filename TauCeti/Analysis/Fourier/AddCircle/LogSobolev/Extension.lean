/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import TauCeti.Analysis.Fourier.AddCircle.RealPart

/-!
# Extending circle logarithmic Sobolev inequalities from trigonometric polynomials

Let `c` be real and `w n ≥ 0` be weights on the frequencies. Suppose that the logarithmic Sobolev
inequality

`c * Ent(f²) ≤ ∑ w n * ‖f̂ n‖²`

for normalized Haar measure on `AddCircle T` holds for all strictly positive real trigonometric
polynomials `f`. Then it holds for every strictly positive continuous function whose Fourier series
converges absolutely and whose energy, the right side, is finite
(`TauCeti.mul_entropy_sq_le_of_pos_re_sum_fourier`). The weights `w n = 2 * |n|` give twice the
energy of the generator of Poisson dilation. At period `2π`, the weights `w n = 2 * n²` give twice
the energy of the generator of the heat semigroup.

The partial sums of the Fourier series converge uniformly to the function. They can be complex,
since the frequency sets need not be symmetric, but their real parts are eventually strictly
positive and the entropies of the squares of these real parts converge. The real part of a partial
sum has Fourier coefficients of modulus at most those of the function
(`TauCeti.norm_fourierCoeff_re_sum_fourierCoeff_le`), which bounds its energy.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)]

/-- A logarithmic Sobolev inequality for strictly positive trigonometric polynomials, with
nonnegative weights `w` on the frequencies, passes to strictly positive continuous functions whose
Fourier series converges absolutely and whose Fourier energy with weights `w` is finite. -/
theorem mul_entropy_sq_le_of_pos_re_sum_fourier {c : ℝ} {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (h : ∀ (s : Finset ℤ) (a : ℤ → ℂ),
      (∀ x : AddCircle T, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re) →
      c * AddCircle.haarAddCircle.entropy
          (fun x : AddCircle T ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re ^ 2) ≤
        ∑' n : ℤ, w n * ‖AddCircle.fourierCoeff (fun x : AddCircle T ↦
          Complex.ofReal (∑ m ∈ s, a m * AddCircle.fourier m x).re) n‖ ^ 2)
    (v : C(AddCircle T, ℝ)) (hv : ∀ x, 0 < v x)
    (hF : Summable fun n ↦ ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖)
    (hE : Summable fun n ↦ w n * ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ ^ 2) :
    c * AddCircle.haarAddCircle.entropy (fun x ↦ v x ^ 2) ≤
      ∑' n, w n * ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ ^ 2 := by
  let V : C(AddCircle T, ℂ) := ⟨fun x ↦ (v x : ℂ), v.continuous.ofReal⟩
  set b := AddCircle.fourierCoeff (fun x ↦ (v x : ℂ))
  let S (s : Finset ℤ) (x : AddCircle T) : ℝ := (∑ n ∈ s, b n * AddCircle.fourier n x).re
  have hV : HasSum (fun n ↦ b n • AddCircle.fourier n) V :=
    AddCircle.hasSum_fourier_series_of_summable (f := V) hF.of_norm
  -- The partial sums converge uniformly, so their real parts are eventually strictly positive.
  have hpos : ∀ᶠ s in atTop, ∀ x, 0 < S s x := by
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hV.eventually (ContinuousMap.eventually_mapsTo isCompact_univ hU
      fun x _ ↦ by simpa [V] using hv x)] with s hs x
    simpa [S] using hs (Set.mem_univ x)
  have hlim (x : AddCircle T) : Tendsto (fun s ↦ S s x ^ 2) atTop (𝓝 (v x ^ 2)) := by
    have hx := AddCircle.hasSum_fourier_series_apply_of_summable (f := V) hF.of_norm x
    exact ((Complex.continuous_re.tendsto _).comp hx).pow 2
  have hbound (s : Finset ℤ) (x : AddCircle T) : S s x ^ 2 ≤ (∑' n, ‖b n‖) ^ 2 := by
    refine sq_le_sq' (neg_le_of_abs_le ?_) (le_of_abs_le ?_) <;>
    · refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      simpa only [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one] using
        hF.sum_le_tsum s fun _ _ ↦ norm_nonneg _
  have hent : Tendsto (fun s ↦ AddCircle.haarAddCircle.entropy fun x ↦ S s x ^ 2) atTop
      (𝓝 (AddCircle.haarAddCircle.entropy fun x ↦ v x ^ 2)) :=
    Measure.tendsto_entropy_of_dominated (fun _ ↦ (∑' n, ‖b n‖) ^ 2)
      (.of_forall fun s ↦ (by fun_prop : Continuous fun x ↦ S s x ^ 2).aestronglyMeasurable)
      (.of_forall fun s ↦ .of_forall fun x ↦ sq_nonneg _)
      (.of_forall fun s ↦ .of_forall fun x ↦ hbound s x)
      (integrable_const _) (integrable_const _) (.of_forall hlim)
  refine le_of_tendsto (hent.const_mul c) ?_
  filter_upwards [hpos] with s hs
  refine (h s b hs).trans ?_
  have hle (n : ℤ) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_fourierCoeff_re_sum_fourierCoeff_le v s n) 2) (hw n)
  exact (hE.of_nonneg_of_le (fun n ↦ mul_nonneg (hw n) (sq_nonneg _)) hle).tsum_le_tsum hle hE

end TauCeti
