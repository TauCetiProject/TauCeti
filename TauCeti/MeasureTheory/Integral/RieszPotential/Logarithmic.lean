/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Riesz potential at the critical exponent, with a logarithm

Let `E` be a real normed space of finite dimension `n`, let `μ` be an additive Haar measure and
`ω = μ(B(0, 1))`. On a bounded set `A` the Riesz potential of order `α` of `f ∈ Lᵖ(A)` is bounded
for `p > n / α` (`TauCeti.rieszPotential_restrict_le_of_subset_closedBall`), and at the critical
exponent `p = n / α > 1` it need not be, because the kernel misses the dual space of `Lᵖ` by a
logarithm. This file quantifies the failure. Over a set `A` in the annulus `ε < ‖x - y‖ ≤ D`,

`I_α f (x) ≤ (n ω log (D / ε)) ^ (1 - 1/p) ‖f‖_{Lᵖ(A)}`, `p = n / α`,

and if `A` lies in the closed ball of radius `D` around `x` and `f` also lies in `Lʳ` for some
`r > n / α`, then for every `ε > 0`

`I_α f (x) ≤ K ε ^ (α - n/r) ‖f‖_{Lʳ(A)} + (n ω log (D / ε)) ^ (1 - 1/p) ‖f‖_{Lᵖ(A)}`,

where `K = TauCeti.rieszDiamConst μ α r ∞`. The higher norm enters with a factor that can be made
small at the cost of a logarithm in the critical norm. This is the estimate behind the inequalities
of Brezis–Gallouet type for functions with gradient in `Lⁿ`, which is the case `α = 1`.

## Main declarations

* `TauCeti.rieszPotential_restrict_le_log_of_subset_annulus`: the bound on an annulus.
* `TauCeti.rieszPotential_restrict_le_add_log_of_subset_closedBall`: the bound on a ball, with a
  higher norm of `f`.

## References

* H. Brezis and T. Gallouet, *Nonlinear Schrödinger evolution equations*, Nonlinear Anal. 4
  (1980), 677–681.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 7.8.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [TopologicalSpace F] [ContinuousENorm F] {A : Set E} {x : E} {D ε α : ℝ} {p : ℝ≥0∞}

/-- The integral of the critical kernel `‖x - y‖ ^ (-n)` over a subset of the annulus
`ε < ‖x - y‖ ≤ D` is at most `n μ(B(0, 1)) log (D / ε)`. -/
private theorem setLIntegral_enorm_sub_rpow_neg_finrank_le [Nontrivial E] (hε : 0 < ε)
    (hεD : ε ≤ D) (hA : A ⊆ closedBall x D \ closedBall x ε) :
    ∫⁻ y in A, ‖x - y‖ₑ ^ (-(finrank ℝ E : ℝ)) ∂μ ≤
      ENNReal.ofReal (finrank ℝ E * μ.real (ball 0 1) * Real.log (D / ε)) := by
  calc
    _ ≤ ∫⁻ y in closedBall x D \ closedBall x ε, ‖x - y‖ₑ ^ (-(finrank ℝ E : ℝ)) ∂μ :=
        lintegral_mono_set hA
    _ = ∫⁻ y in ball x D \ closedBall x ε, ‖x - y‖ₑ ^ (-(finrank ℝ E : ℝ)) ∂μ := by
        rw [Measure.restrict_congr_set
          ((μ.addHaar_closedBall_ae_eq_ball x D).diff Filter.EventuallyEqSet.rfl)]
    _ = ∫⁻ y in ball x D \ closedBall x ε,
          ENNReal.ofReal (‖x - y‖ ^ (-(finrank ℝ E : ℝ))) ∂μ := by
        refine setLIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall)
          fun y hy => ?_
        have hy' : 0 < ‖x - y‖ := hε.trans (by simpa [dist_eq_norm, norm_sub_rev] using hy.2)
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy']
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_annulus_norm_sub_rpow _ x hε D)
          (ae_of_all _ fun y => by positivity),
          integral_annulus_norm_sub_rpow_neg_finrank x hε hεD]

/-- **The Riesz potential at the critical exponent on an annulus.** Let `n` be the dimension, let
`1 ≤ p ≤ ∞` and `α = n / p`, and let `A` lie in the annulus `ε < ‖x - y‖ ≤ D`, `ε > 0`. The
potential of order `α` of `f` over `A` is at most
`(n μ(B(0, 1)) log (D / ε)) ^ (1 - 1/p) ‖f‖_{Lᵖ(A)}` at `x`. Neither `A` nor `f` needs to be
measurable. -/
theorem rieszPotential_restrict_le_log_of_subset_annulus (hε : 0 < ε)
    (hA : A ⊆ closedBall x D \ closedBall x ε) (hp : 1 ≤ p) (hα : finrank ℝ E * p.toReal⁻¹ = α)
    (f : E → F) :
    rieszPotential (μ.restrict A) α f x ≤
      ENNReal.ofReal ((finrank ℝ E * μ.real (ball 0 1) * Real.log (D / ε)) ^ (1 - p.toReal⁻¹)) *
        eLpNorm f p (μ.restrict A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp [rieszPotential_def]
  have hy₀' := hA hy₀
  simp only [mem_sdiff, mem_closedBall, not_le] at hy₀'
  have hεD : ε ≤ D := hy₀'.2.le.trans hy₀'.1
  have : Nontrivial E := ⟨y₀, x, dist_pos.1 (hε.trans hy₀'.2)⟩
  rcases hp.eq_or_lt with rfl | hp1
  · -- For `p = 1` the kernel is constant.
    have hα' : α - finrank ℝ E = 0 := by simp [← hα]
    simpa [rieszPotential_def, hα'] using lintegral_eNorm_le_eLpNorm_one (f := f)
  have ht : 0 < 1 - p.toReal⁻¹ := by
    rcases eq_or_ne p ∞ with rfl | hp'
    · simp
    · refine sub_pos.2 (inv_lt_one_of_one_lt₀ ?_)
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp1
  have hexp : (α - finrank ℝ E) * (1 - p.toReal⁻¹)⁻¹ = -finrank ℝ E := by
    rw [← hα, ← div_eq_mul_inv, div_eq_iff ht.ne']
    ring
  have hk : ∫⁻ y in A, (‖x - y‖ₑ ^ (α - finrank ℝ E)) ^ (1 - p.toReal⁻¹)⁻¹ ∂μ ≤
      ENNReal.ofReal (finrank ℝ E * μ.real (ball 0 1) * Real.log (D / ε)) := by
    simp_rw [← ENNReal.rpow_mul, hexp]
    exact setLIntegral_enorm_sub_rpow_neg_finrank_le hε hεD hA
  have hkm : AEMeasurable (fun y => ‖x - y‖ₑ ^ (α - finrank ℝ E)) (μ.restrict A) := by fun_prop
  have hlog : 0 ≤ Real.log (D / ε) := Real.log_nonneg ((one_le_div hε).2 hεD)
  rw [rieszPotential_def, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) ht.le]
  by_cases hf : AEStronglyMeasurable f (μ.restrict A)
  · rw [← eLpNorm_eNorm _ hf]
    exact (lintegral_mul_le_rpow_mul_eLpNorm hkm hp1).trans (by gcongr)
  · -- The norm of a function that is not almost everywhere strongly measurable is infinite.
    rw [eLpNorm_of_not_aestronglyMeasurable hf]
    calc _ ≤ ∫⁻ y in A, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ∞ ∂μ :=
          lintegral_mono fun y => by gcongr; exact le_top
      _ ≤ _ := (lintegral_mul_le_rpow_mul_eLpNorm hkm hp1).trans (by gcongr; exact le_top)

/-- **The logarithmic bound for the Riesz potential at the critical exponent.** Let `n` be the
dimension, let `1 ≤ p ≤ ∞` and `α = n / p`, let `r ≥ 1` satisfy `n / r < α`, and let `A` lie in the
closed ball of radius `D` around `x`. For every `ε > 0`, the potential of order `α` of `f` over `A`
is at most `K ε ^ (α - n/r) ‖f‖_{Lʳ(A)} + (n μ(B(0, 1)) log (D / ε)) ^ (1 - 1/p) ‖f‖_{Lᵖ(A)}` at
`x`, where `K = TauCeti.rieszDiamConst μ α r ∞`. -/
theorem rieszPotential_restrict_le_add_log_of_subset_closedBall {r : ℝ≥0∞} (hε : 0 < ε)
    (hA : A ⊆ closedBall x D) (hp : 1 ≤ p) (hα : finrank ℝ E * p.toReal⁻¹ = α) (hr : 1 ≤ r)
    (hαr : finrank ℝ E * r.toReal⁻¹ < α) (f : E → F) :
    rieszPotential (μ.restrict A) α f x ≤
      ENNReal.ofReal (rieszDiamConst μ α r ∞ * ε ^ (α - finrank ℝ E * r.toReal⁻¹)) *
          eLpNorm f r (μ.restrict A) +
        ENNReal.ofReal ((finrank ℝ E * μ.real (ball 0 1) * Real.log (D / ε)) ^
          (1 - p.toReal⁻¹)) * eLpNorm f p (μ.restrict A) := by
  have hnear := rieszPotential_restrict_le_of_subset_closedBall (μ := μ)
    (inter_subset_right (s := A) (t := closedBall x ε)) hr (Or.inl hαr) f
  have hfar := rieszPotential_restrict_le_log_of_subset_annulus (μ := μ) hε
    (sdiff_subset_sdiff_left hA) hp hα f
  rw [rieszPotential_def] at hnear hfar ⊢
  rw [← lintegral_inter_add_sdiff _ A (measurableSet_closedBall (x := x) (ε := ε))]
  exact add_le_add (hnear.trans (by gcongr; exact inter_subset_left))
    (hfar.trans (by gcongr; exact sdiff_subset))

end TauCeti
