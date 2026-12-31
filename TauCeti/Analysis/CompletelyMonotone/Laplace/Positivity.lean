/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.LaplaceTransform.Improper.PostWidder
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Positivity of a function with a completely monotone Laplace transform

If the Laplace transform `s ↦ ∫ u in (0, ∞), exp (-(s u)) f u` of a real function `f` is completely
monotone on `(0, ∞)`, then `f ≥ 0` at every point of continuity. The Post-Widder formula writes
`f t` as a limit of positive multiples of the alternating derivatives of the transform. The converse
is the easy direction of Bernstein's theorem.

## Main results

* `TauCeti.nonneg_of_isCompletelyMonotoneOnIoi_integral_exp_neg_mul`: positivity at the points of
  continuity.

## References

* D. V. Widder, *The Laplace Transform*, Princeton University Press (1941), Chapter VII.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Nat

namespace TauCeti

/-- **Positivity from the Laplace transform.** If the Laplace integral of `f` converges absolutely
at some `s₀` and its values `∫ u in (0, ∞), exp (-(s u)) f u` form a completely monotone function of
`s ∈ (0, ∞)`, then `0 ≤ f t` at every `t > 0` where `f` is continuous. -/
theorem nonneg_of_isCompletelyMonotoneOnIoi_integral_exp_neg_mul {f : ℝ → ℝ} {s₀ t : ℝ}
    (hint : IntegrableOn (fun u ↦ Real.exp (-(s₀ * u)) * f u) (Ioi 0))
    (hcm : IsCompletelyMonotoneOnIoi fun s ↦ ∫ u in Ioi 0, Real.exp (-(s * u)) * f u)
    (ht : 0 < t) (hft : ContinuousAt f t) : 0 ≤ f t := by
  set F : ℝ → ℝ := fun s ↦ ∫ u in Ioi 0, Real.exp (-(s * u)) * f u
  have hint_eq (s : ℝ) : ∫ u : ℝ in Ioi 0, Complex.exp (-s * u) • (f u : ℂ) = F s := by
    refine .trans (integral_congr_ae (.of_forall fun u ↦ ?_))
      (integral_complex_ofReal (f := fun u ↦ Real.exp (-(s * u)) * f u))
    simp
  have hlap : HasLaplace (fun u ↦ (f u : ℂ)) s₀ (F s₀) :=
    .intro (hint.ofReal.congr (.of_forall fun u ↦ by simp)) (hint_eq s₀)
  have hF {s : ℝ} (hs : s₀ ≤ s) : improperLaplace (fun u ↦ (f u : ℂ)) s = F s :=
    ((hlap.integrableOn_of_re_le (s := s) (by simpa)).hasLaplace.hasImproperLaplace
      |>.improperLaplace_eq).trans (hint_eq s)
  have hlim := (hlap.hasImproperLaplace.improperLaplaceConvergent.tendsto_postWidder_of_continuousAt
    ht (Complex.continuous_ofReal.continuousAt.comp hft))
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  rw [Complex.ofReal_re] at hre
  refine ge_of_tendsto hre ?_
  have hk : Tendsto (fun k : ℕ ↦ (k : ℝ) / t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const ht
  filter_upwards [hk.eventually_gt_atTop (max s₀ 0)] with k hks
  have hk₀ := (le_max_right s₀ 0).trans_lt hks
  have hev : (fun x : ℝ ↦ improperLaplace (fun u ↦ (f u : ℂ)) (x : ℂ)) =ᶠ[𝓝 (k / t)]
      fun x ↦ (F x : ℂ) := by
    filter_upwards [Ioi_mem_nhds ((le_max_left s₀ 0).trans_lt hks)] with s hs using hF (le_of_lt hs)
  have hsign := hcm.neg_one_pow_mul_iteratedDeriv_nonneg k hk₀
  have hof : iteratedDeriv k (fun x ↦ (F x : ℂ)) (k / t) = iteratedDeriv k F (k / t) := by
    simpa only [iteratedDerivWithin_univ] using
      iteratedDerivWithin_ofReal_comp (s := univ) (f := F) (x := k / t) (n := k)
  simp only [Function.comp_apply, hev.iteratedDeriv_eq, hof, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.ofReal_re]
  have : (-1) ^ k / (k ! : ℝ) * (k / t) ^ (k + 1) * iteratedDeriv k F (k / t) =
      (k / t) ^ (k + 1) / (k ! : ℝ) * ((-1) ^ k * iteratedDeriv k F (k / t)) := by ring
  rw [this]
  positivity

end TauCeti
