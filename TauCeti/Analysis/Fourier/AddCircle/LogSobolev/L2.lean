/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle.LogSobolev.Extension
import TauCeti.Analysis.Complex.Poisson.Lp
import TauCeti.Analysis.Complex.Poisson.Smoothing
import TauCeti.Analysis.Fourier.AddCircle.RealPart
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.Entropy.Convergence

/-!
# Testing a circle logarithmic Sobolev inequality on positive polynomials

For any nonnegative frequency weights on the probability circle, the inequality
`c Ent(v²) ≤ ∑ w n ‖v̂ n‖²` with `c > 0` holds on all nonnegative functions in the
finite-energy domain in `L²` exactly when it holds on strictly positive trigonometric
polynomials. The full inequality includes integrability of `v² log(v²)`. For the Poisson
generator one takes `w n = 2 |n|`.

Poisson averages of nonzero nonnegative data meet the strict positivity and absolute
summability requirements of `TauCeti.mul_entropy_sq_le_of_pos_re_sum_fourier`.
The multipliers are bounded by one, so even weights with no growth restriction give
a uniform bound on the energies. Lower semicontinuity of entropy then passes the
bound to the boundary data without any pointwise regularity assumption.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace TauCeti

variable {c : ℝ} {w : ℤ → ℝ} {v : UnitAddCircle → ℝ}

-- Use a common energy bound for the whole family of interior averages.
private theorem mul_entropy_sq_poissonDilation_le (hw : ∀ n, 0 ≤ w n)
    (h : ∀ (s : Finset ℤ) (a : ℤ → ℂ),
      (∀ x : UnitAddCircle, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re) →
      c * AddCircle.haarAddCircle.entropy
          (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re ^ 2) ≤
        ∑' n : ℤ, w n * ‖AddCircle.fourierCoeff (fun x : UnitAddCircle ↦
          Complex.ofReal (∑ m ∈ s, a m * AddCircle.fourier m x).re) n‖ ^ 2)
    (hv : Integrable v AddCircle.haarAddCircle) (hv₀ : 0 ≤ᵐ[AddCircle.haarAddCircle] v)
    (hE : Summable fun n ↦ w n * ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ ^ 2)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    c * AddCircle.haarAddCircle.entropy (fun x ↦ poissonDilation ρ v x ^ 2) ≤
      ∑' n, w n * ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ ^ 2 := by
  by_cases hz : v =ᵐ[AddCircle.haarAddCircle] 0
  · have he : (fun x ↦ poissonDilation ρ v x ^ 2) =ᵐ[AddCircle.haarAddCircle] fun _ ↦ 0 := by
      filter_upwards [poissonDilation_congr_ae ρ hz] with x hx
      simp [hx]
    rw [AddCircle.haarAddCircle.entropy_congr_ae he, Measure.entropy_zero, mul_zero]
    exact tsum_nonneg fun n ↦ mul_nonneg (hw n) (sq_nonneg _)
  let u : C(UnitAddCircle, ℝ) :=
    ⟨poissonDilation ρ v, continuous_poissonDilation hρ₀ hρ₁ hv⟩
  have hu : (fun x ↦ (u x : ℂ)) = poissonDilation ρ (fun x ↦ (v x : ℂ)) :=
    (Complex.ofRealCLM.poissonDilation_comp hρ₀ hρ₁.le hv).symm
  have hF : Summable fun n ↦ ‖AddCircle.fourierCoeff (fun x ↦ (u x : ℂ)) n‖ := by
    rw [hu]
    exact summable_norm_fourierCoeff_poissonDilation hρ₀ hρ₁ hv.ofReal
  have hle (n : ℤ) : w n * ‖AddCircle.fourierCoeff (fun x ↦ (u x : ℂ)) n‖ ^ 2 ≤
      w n * ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ ^ 2 := by
    rw [hu, fourierCoeff_poissonDilation hρ₀ hρ₁.le hv.ofReal, norm_smul, norm_pow,
      Complex.norm_of_nonneg hρ₀]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ₀ hρ₁.le)) 2) (hw n)
  have he := hE.of_nonneg_of_le (fun n ↦ mul_nonneg (hw n) (sq_nonneg _)) hle
  exact (mul_entropy_sq_le_of_pos_re_sum_fourier hw h u
    (fun x ↦ (poissonDilation_pos_iff hρ₀ hρ₁ hv hv₀ x).mpr hz) hF he).trans
      (he.tsum_le_tsum hle hE)

/-- **Polynomial testing for logarithmic Sobolev inequalities on the circle.**
For any nonnegative weights, a bound with positive entropy coefficient on strictly
positive real trigonometric polynomials is equivalent to the same bound, including
integrability of the entropy integrand, on all almost everywhere nonnegative `L²` functions
of finite weighted Fourier energy. No symmetry of the weights is required. -/
theorem forall_integrable_sq_mul_log_sq_and_mul_entropy_sq_le_iff_pos_re_sum_fourier
    (hc : 0 < c) (hw : ∀ n, 0 ≤ w n) :
    (∀ v : UnitAddCircle → ℝ, MemLp v 2 AddCircle.haarAddCircle →
      0 ≤ᵐ[AddCircle.haarAddCircle] v →
      Summable (fun n ↦ w n * ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ ^ 2) →
      Integrable (fun x ↦ v x ^ 2 * Real.log (v x ^ 2)) AddCircle.haarAddCircle ∧
        c * AddCircle.haarAddCircle.entropy (fun x ↦ v x ^ 2) ≤
          ∑' n, w n * ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ ^ 2) ↔
    ∀ (s : Finset ℤ) (a : ℤ → ℂ),
      (∀ x : UnitAddCircle, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re) →
      c * AddCircle.haarAddCircle.entropy
          (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re ^ 2) ≤
        ∑' n : ℤ, w n * ‖AddCircle.fourierCoeff (fun x : UnitAddCircle ↦
          Complex.ofReal (∑ m ∈ s, a m * AddCircle.fourier m x).re) n‖ ^ 2 := by
  constructor
  · intro h s a hpos
    let P (x : UnitAddCircle) := ∑ m ∈ s, a m * AddCircle.fourier m x
    have hP : Continuous P := by fun_prop
    refine (h (fun x ↦ (P x).re) (hP.re.memLp_of_hasCompactSupport (.of_compactSpace _))
      (.of_forall fun x ↦ (hpos x).le) ?_).2
    have hcoeff : AddCircle.fourierCoeff P = (s : Set ℤ).indicator a := by
      simpa only [P, smul_eq_mul, mul_comm] using fourierCoeff_sum_fourier_smul (T := 1) s a
    refine summable_of_ne_finset_zero (s := s ∪ s.image Neg.neg) fun n hn ↦ ?_
    have hn' : n ∉ s ∧ -n ∉ s := by simpa [neg_eq_iff_eq_neg] using hn
    rw [hP.integrable_of_compactSpace.fourierCoeff_ofReal_re, hcoeff]
    simp [hn'.1, hn'.2]
  · intro h v hv hv₀ hE
    let F (r : Set.Icc (0 : ℝ) 1) := poissonDilation r v
    let B := ∑' n, w n * ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ ^ 2
    have hi := hv.integrable one_le_two
    have hcont : ∀ᶠ r in 𝓝[<] (1 : Set.Icc (0 : ℝ) 1), Continuous (F r) :=
      eventually_mem_nhdsWithin.mono fun r hr ↦ continuous_poissonDilation r.property.1 hr hi
    have : (𝓝[<] (1 : Set.Icc (0 : ℝ) 1)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    have hbound : ∀ᶠ r in 𝓝[<] (1 : Set.Icc (0 : ℝ) 1),
        AddCircle.haarAddCircle.entropy (fun x ↦ ‖F r x‖ ^ 2) ≤ B / c := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp only [Real.norm_eq_abs, sq_abs, le_div_iff₀' hc]
      exact mul_entropy_sq_poissonDilation_le hw h hi hv₀ hE r.property.1 hr
    have hlim := (hv.tendsto_eLpNorm_poissonDilation_sub (by simp)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa only [Real.norm_eq_abs, sq_abs, le_div_iff₀' hc] using
      AddCircle.haarAddCircle.integrable_norm_sq_mul_log_norm_sq_and_entropy_le_of_tendsto_eLpNorm
        (F := F) (hcont.mono fun _ hr ↦ hr.memLp_of_hasCompactSupport (.of_compactSpace _))
        (hcont.mono fun _ hr ↦ by
          simpa only [Real.norm_eq_abs, sq_abs] using
            (hr.memLp_of_hasCompactSupport (.of_compactSpace _)).integrable_sq_mul_log_sq)
        hlim hbound.frequently tendsto_const_nhds

end TauCeti
