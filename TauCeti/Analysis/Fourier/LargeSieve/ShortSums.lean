/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.Mollifier

/-!
# Gallagher's short-sum mean-square inequality

The mean square of an exponential sum on a bounded frequency band is controlled by the
mean square of its short coefficient sums. For logarithmic frequencies the latter are sums
on short multiplicative intervals. The identity before restriction to the band is Plancherel
applied to a sum of translates of an interval indicator.

## References

* P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970),
  329–339, Lemma 1.
-/

public section

open MeasureTheory Set
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace Finset

/-- Gallagher's mean-square inequality for exponential sums with arbitrary real frequencies.
The window radius `r` is nonnegative, the band satisfies `2π T r ≤ 1/2`, and the short sum at
`x` uses precisely the frequencies in `[x - r, x + r)`. -/
theorem mul_integral_norm_sum_fourierChar_sq_le_integral_norm_sum_Ico_sq {ι : Type*}
    (s : Finset ι) (a : ι → ℂ) (freq : ι → ℝ) {r T : ℝ} (hr : 0 ≤ r)
    (hT : 2 * Real.pi * T * r ≤ 1 / 2) :
    r ^ 2 * (∫ t in Set.Icc (-T) T,
      ‖∑ j ∈ s, a j * (Real.fourierChar (-(freq j * t)) : ℂ)‖ ^ 2) ≤
      ∫ x : ℝ, ‖∑ j ∈ s with freq j ∈ Set.Ico (x - r) (x + r), a j‖ ^ 2 := by
  classical
  let g : ℝ → ℂ := (Set.Ioc (-r) r).indicator (fun _ ↦ 1)
  let F : ι → ℝ → ℂ := fun j ↦ (Set.Ioc (freq j - r) (freq j + r)).indicator (fun _ ↦ a j)
  let f : ℝ → ℂ := ∑ j ∈ s, F j
  have hmem (p : ℝ≥0∞) (j : ι) : MemLp (F j) p volume :=
    memLp_indicator_const p measurableSet_Ioc.nullMeasurableSet _
      (Or.inr (measure_Ioc_lt_top.ne))
  have h₁ (j : ι) : Integrable (F j) := memLp_one_iff_integrable.mp (hmem 1 j)
  have h₂ : MemLp f 2 := memLp_finsetSum' s fun j _ ↦ hmem 2 j
  have hi : Integrable f := integrable_finsetSum' s fun j _ ↦ h₁ j
  have htransform (t : ℝ) : 𝓕 f t = (𝓕 g t) *
      ∑ j ∈ s, a j * (Real.fourierChar (-(freq j * t)) : ℂ) := by
    have heq (j : ι) : F j = fun x ↦ a j • g (x - freq j) := by
      ext x
      simp [F, g, Set.indicator_apply, Set.mem_Ioc, sub_lt_iff_lt_add', lt_sub_iff_add_lt',
        add_comm]
    have hg : Integrable g := memLp_one_iff_integrable.mp (memLp_indicator_const 1
      measurableSet_Ioc.nullMeasurableSet _ (Or.inr measure_Ioc_lt_top.ne))
    simpa only [f, heq, smul_eq_mul, Real.inner_apply, mul_comm (𝓕 g t)] using
      s.fourier_sum_smul_comp_sub_const a freq hg t
  have henergy : ∫ t, ‖𝓕 f t‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    have h := hi.integral_inner_fourier_fourier h₂ hi h₂
    simp_rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
    simp_rw [Complex.ofReal_pow]
    convert h using 2
  have hshort (x : ℝ) : f x = ∑ j ∈ s with freq j ∈ Set.Ico (x - r) (x + r), a j := by
    dsimp only [f]
    rw [Finset.sum_apply x s F, sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    have hm : x ∈ Set.Ioc (freq j - r) (freq j + r) ↔ freq j ∈ Set.Ico (x - r) (x + r) := by
      simp only [Set.mem_Ioc, Set.mem_Ico]
      constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [F, hm, indicator_apply]
  have hint := (hi.memLp_fourier_two h₂).integrable_norm_pow two_ne_zero
  simp_rw [← hshort]
  rw [← integral_const_mul, ← henergy]
  refine (setIntegral_mono_on ?_ hint.integrableOn measurableSet_Icc ?_).trans
    (setIntegral_le_integral hint (.of_forall fun _ ↦ sq_nonneg _))
  · refine Continuous.continuousOn (f := fun t : ℝ ↦ r ^ 2 *
      ‖∑ j ∈ s, a j * (Real.fourierChar (-(freq j * t)) : ℂ)‖ ^ 2) ?_ |>.integrableOn_Icc
    simp_rw [Real.fourierChar_apply]
    fun_prop
  · intro t ht
    rw [htransform, norm_mul, mul_pow]
    gcongr
    have hband := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity : 0 ≤ 2 * Real.pi)) hr
    exact Real.le_norm_fourier_indicator_Ioc (hband.trans hT)

/-- Gallagher's inequality for a Dirichlet polynomial. The short sums range over integers in
multiplicative intervals with endpoint ratio `exp (4πr)`. An index `0` in the input contributes
nothing to either integral, since its complex power vanishes away from `t = 0`. -/
theorem mul_integral_norm_sum_cpow_sq_le_integral_norm_sum_Ico_sq
    (s : Finset ℕ) (a : ℕ → ℂ) {r T : ℝ} (hr : 0 ≤ r)
    (hT : 2 * Real.pi * T * r ≤ 1 / 2) :
    r ^ 2 * (∫ t in Set.Icc (-T) T, ‖∑ n ∈ s, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
      ∫ x : ℝ, ‖∑ n ∈ s with ((n : ℕ) : ℝ) ∈
        Set.Ico (Real.exp (2 * Real.pi * (x - r))) (Real.exp (2 * Real.pi * (x + r))),
          a n‖ ^ 2 := by
  have hphase (t : ℝ) (ht : t ≠ 0) :
      (∑ n ∈ s.erase 0, a n * (Real.fourierChar (-(Real.log n / (2 * Real.pi) * t)) : ℂ)) =
        ∑ n ∈ s, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    calc
      _ = ∑ n ∈ s.erase 0, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [Real.fourierChar_apply,
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (ne_of_mem_erase hn)),
          ← Complex.natCast_log]
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        have hscale : 2 * Real.pi * -(Real.log n / (2 * Real.pi) * t) = -(Real.log n * t) := by
          field_simp [hpi]
        rw [hscale]
        push_cast
        ring_nf
      _ = _ := by
        refine sum_subset (erase_subset _ _) fun n hn hn' ↦ ?_
        have he : n = 0 := not_ne_iff.mp fun hn₀ ↦ hn' (mem_erase_of_ne_of_mem hn₀ hn)
        simp [he, ht]
  have hwindow (x : ℝ) :
      (∑ n ∈ s.erase 0 with Real.log ((n : ℕ) : ℝ) / (2 * Real.pi) ∈ Set.Ico (x - r) (x + r),
        a n) =
        ∑ n ∈ s with ((n : ℕ) : ℝ) ∈
          Set.Ico (Real.exp (2 * Real.pi * (x - r))) (Real.exp (2 * Real.pi * (x + r))), a n := by
    classical
    simp only [sum_filter]
    refine (sum_congr rfl fun n hn ↦ ?_).trans (sum_subset (erase_subset _ _) fun n hn hn' ↦ ?_)
    swap
    · have he : n = 0 := not_ne_iff.mp fun hn₀ ↦ hn' (mem_erase_of_ne_of_mem hn₀ hn)
      simp [he, Set.mem_Ico, not_le.mpr (Real.exp_pos _)]
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (ne_of_mem_erase hn))
    have hpi : 0 < 2 * Real.pi := by positivity
    have heq : Real.log (n : ℝ) / (2 * Real.pi) ∈ Set.Ico (x - r) (x + r) ↔
        (n : ℝ) ∈ Set.Ico (Real.exp (2 * Real.pi * (x - r)))
          (Real.exp (2 * Real.pi * (x + r))) := by
      rw [Set.mem_Ico, Set.mem_Ico, le_div_iff₀ hpi, div_lt_iff₀ hpi,
        Real.le_log_iff_exp_le hn₀, Real.log_lt_iff_lt_exp hn₀, mul_comm (x - r), mul_comm (x + r)]
    exact ite_congr (propext heq) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hbound := (s.erase 0).mul_integral_norm_sum_fourierChar_sq_le_integral_norm_sum_Ico_sq a
    (fun n ↦ Real.log n / (2 * Real.pi)) hr hT
  simp only [hwindow] at hbound
  refine le_trans (le_of_eq ?_) hbound
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(volume.restrict (Set.Icc (-T) T)).ae_ne 0] with t ht
  rw [hphase t ht]

end Finset
