/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Uniformizes
public import TauCeti.RingTheory.PowerSeries.Radius
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate

/-!
# Common Cauchy estimates for series uniformized along a map

Let `φ` be holomorphic near `0` with `φ 0 = 0` and `φ'(0) ≠ 0`, and let `U` be a neighbourhood
of `0`. A series `f` uniformized along `φ` by a function `g` holomorphic on `U` need not converge
on the image of `φ`, but it converges on a disc whose radius depends only on `φ` and `U`. Indeed,
for a local inverse `ψ` of `φ` defined on a ball and with values in `U`, the composite `g ∘ ψ` is
holomorphic on that ball and realizes `f` there
(`TauCeti.exists_forall_uniformizes_iff_uniformizes_id_comp`). Cauchy's estimate for `g ∘ ψ` then
bounds the coefficients of `f` by the supremum of `|g|` on `U`, with the same radius for every
such `f`.

These uniform bounds are the analytic input to the construction of auxiliary functions in the
arithmetic algebraicity criterion of Calegari, Dimitrov and Tang: there, finitely many series
uniformized along a common `φ` are evaluated on one small circle `|x| = r`, with `r` independent of
the auxiliary parameters.

## Main results

* `TauCeti.Uniformizes.norm_coeff_le`: Cauchy's estimate for a series realized by a function
  holomorphic and bounded on a ball.
* `TauCeti.exists_forall_norm_coeff_le_of_uniformizes`: a radius `r > 0`, depending only on `φ`
  and `U`, such that `‖aₙ‖ ≤ M / r ^ n` whenever `g` is holomorphic on `U`, bounded by `M` there,
  and uniformizes `∑ aₙ xⁿ` along `φ`.
* `TauCeti.exists_forall_le_radius_of_uniformizes`: all series uniformized along `φ` by functions
  holomorphic on `U` have radius of convergence at least a common `r > 0`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), §2.1, proof of Lemma 2.1.2.
-/

public section

open Metric Set
open scoped NNReal ENNReal Topology

namespace TauCeti

variable {K : Type*} [CommSemiring K] [Algebra K ℂ] {φ : ℂ → ℂ}

/-- **Cauchy's estimate for a realization.** If `G` uniformizes `f` along the identity and is
holomorphic and bounded by `M` on `ball 0 R`, then the `n`-th coefficient of `f` has norm at most
`M / R ^ n`. -/
theorem Uniformizes.norm_coeff_le {f : PowerSeries K} {G : ℂ → ℂ} {R M : ℝ}
    (h : Uniformizes id f G) (hG : DifferentiableOn ℂ G (ball 0 R)) (hR : 0 < R)
    (hM : ∀ z ∈ ball 0 R, ‖G z‖ ≤ M) (n : ℕ) :
    ‖algebraMap K ℂ (PowerSeries.coeff n f)‖ ≤ M / R ^ n := by
  have hG0 : AnalyticAt ℂ G 0 := hG.analyticAt (ball_mem_nhds 0 hR)
  rw [← PowerSeries.coeff_map, ← h.taylorSeries_eq_of_id,
    hG0.coeff_taylorSeries_eq_iteratedDeriv_div, norm_div, Complex.norm_natCast,
    div_le_iff₀ (by positivity)]
  calc ‖iteratedDeriv n G 0‖ ≤ n.factorial * M / R ^ n :=
        hG.norm_iteratedDeriv_le_of_forall_mem_ball_norm_le hR hM n
    _ = M / R ^ n * n.factorial := by ring

/-- **Common Cauchy estimate for uniformized series.** Let `φ` be analytic at `0` with `φ 0 = 0`
and `deriv φ 0 ≠ 0`, and let `U` be a neighbourhood of `0`. There is `r > 0` such that whenever
`g` is holomorphic on `U`, bounded by `M` there, and uniformizes `f = ∑ aₙ xⁿ` along `φ`, every
coefficient satisfies `‖aₙ‖ ≤ M / r ^ n`. The radius `r` depends only on `φ` and `U`. -/
theorem exists_forall_norm_coeff_le_of_uniformizes (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0)
    (hφ' : deriv φ 0 ≠ 0) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∃ r > 0, ∀ {f : PowerSeries K} {g : ℂ → ℂ} {M : ℝ}, Uniformizes φ f g →
      DifferentiableOn ℂ g U → (∀ z ∈ U, ‖g z‖ ≤ M) →
      ∀ n, ‖algebraMap K ℂ (PowerSeries.coeff n f)‖ ≤ M / r ^ n := by
  obtain ⟨ρ, hρ, ψ, -, hψ, hψU, -, hiff⟩ :=
    exists_forall_uniformizes_iff_uniformizes_id_comp (K := K) hφ hφ0 hφ'
      (interior_mem_nhds.mpr hU)
  refine ⟨ρ, hρ, fun {f g M} h hg hM n ↦ ((hiff f g).mp h).norm_coeff_le ?_ hρ
    (fun z hz ↦ hM _ (interior_subset (hψU hz))) n⟩
  intro z hz
  exact ((hg.differentiableAt (mem_interior_iff_mem_nhds.mp (hψU hz))).comp z
    (hψ z hz).differentiableAt).differentiableWithinAt

/-- **Common radius of convergence.** Let `φ` be analytic at `0` with `φ 0 = 0` and
`deriv φ 0 ≠ 0`, and let `U` be a neighbourhood of `0`. There is `r > 0` such that every series
uniformized along `φ` by a function holomorphic on `U` has radius of convergence at least `r`. -/
theorem exists_forall_le_radius_of_uniformizes (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0)
    (hφ' : deriv φ 0 ≠ 0) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ {f : PowerSeries K} {g : ℂ → ℂ}, Uniformizes φ f g →
      DifferentiableOn ℂ g U → (r : ℝ≥0∞) ≤ (f.map (algebraMap K ℂ)).radius := by
  -- `g` is bounded on a closed ball inside `U`, to which the common estimate applies
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  have hVU : closedBall (0 : ℂ) (ε / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεU
  obtain ⟨r, hr, hbound⟩ := exists_forall_norm_coeff_le_of_uniformizes (K := K) hφ hφ0 hφ'
    (closedBall_mem_nhds 0 (half_pos hε))
  refine ⟨r.toNNReal, Real.toNNReal_pos.mpr hr, fun {f g} h hg ↦ ?_⟩
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) (ε / 2)).exists_bound_of_continuousOn (hg.mono hVU).continuousOn
  refine PowerSeries.le_radius_of_bound M fun n ↦ ?_
  rw [PowerSeries.coeff_map, Real.coe_toNNReal _ hr.le, ← le_div_iff₀ (by positivity)]
  exact hbound h (hg.mono hVU) hM n

end TauCeti
