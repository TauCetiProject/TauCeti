/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.Distribution.TemperedDistribution.Polynomial
import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.HomogeneousPartition
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Seminorm
import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Analysis.SpecificLimits.ZPow

/-!
# The homogeneous Littlewood–Paley decomposition modulo polynomials

Let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic partition
(`TauCeti.IsHomogeneousDyadicPartition`) of a finite-dimensional real inner product space `E`, and
let `F` be a normed space. Every tempered distribution `u ∈ 𝓢'(E, F)` is the sum of its frequency
blocks `ψⱼ(D) u = 𝓕⁻ (ψⱼ 𝓕 u)` modulo polynomials:

`∑_{j ∈ ℤ} ψⱼ(D) u = u` in `𝓢'(E, F) ⧸ {polynomials}`.

The series converges unconditionally in the quotient topology, which is Hausdorff because the
polynomials are closed in `𝓢'(E, F)`. In `𝓢'(E, F)` itself the series of the blocks may diverge, but
there are polynomials `Qⱼ` with `∑ⱼ (ψⱼ(D) u + Qⱼ) = u`. The corrections are needed only at low
frequencies: `Qⱼ = 0` for all large `j`. The polynomials cannot be avoided, since they are exactly
the distributions all of whose blocks vanish.

## The argument

Tested against `φ`, the partial sums are `𝓕 u (∑_{j ∈ t} ψⱼ 𝓕⁻ φ)`. The distribution `𝓕 u` is
bounded by Schwartz seminorms of some finite order `N`, and in these seminorms `∑ⱼ ψⱼ g = g` holds
for every Schwartz function `g` flat to order `N` at the origin
(`TauCeti.IsHomogeneousDyadicPartition.tendsto_seminorm_sum_smulLeftCLM_sub`). If the spectrum of
`u` avoids a neighbourhood of the origin, then `𝓕⁻ φ` may be replaced by a function vanishing near
the origin, so `∑ⱼ ψⱼ(D) u = u` without corrections. In general, split off the jet of order `N`:
there is an operator `R` on distributions, with values in the polynomials, such that `(u - R u) φ`
is `𝓕 u` at a function flat to order `N`
(`TemperedDistribution.exists_isVanishingOn_fourier_compl_singleton_and_sub_apply_eq`). This gives
`∑ⱼ (ψⱼ(D) u - R (ψⱼ(D) u)) = u - R u`. Applying the second statement to the low frequencies
`θ(D) u` only, for a cutoff `θ` equal to `1` near the origin, and the first to `u - θ(D) u`, makes
the corrections vanish for large `j`.

## Main declarations

* `TauCeti.IsHomogeneousDyadicPartition.hasSum_fourierMultiplierCLM_of_isVanishingOn_ball`:
  `∑ⱼ ψⱼ(D) u = u` if `𝓕 u` vanishes near the origin.
* `TauCeti.IsHomogeneousDyadicPartition.exists_hasSum_fourierMultiplierCLM_add`: the decomposition
  in `𝓢'(E, F)`, with polynomial corrections.
* `TauCeti.IsHomogeneousDyadicPartition.hasSum_mkQL_fourierMultiplierCLM`: the decomposition in the
  quotient by the polynomials.
* `TauCeti.IsHomogeneousDyadicPartition.forall_fourierMultiplierCLM_eq_zero_iff`: all the blocks of
  `u` vanish exactly when `u` is a polynomial.

## References

* J. Peetre, *New thoughts on Besov spaces*, Duke University Mathematics Series 1, 1976, Chapter 3.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.2.
-/

public section

open Filter Topology
open FourierTransform TemperedDistribution Distribution
open scoped SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] {ψ : ℤ → E → ℝ}

/-- The blocks of a homogeneous dyadic family do not see polynomials. -/
theorem IsHomogeneousDyadicFamily.fourierMultiplierCLM_eq_zero_of_mem_polynomialFunctions
    (hψ : IsHomogeneousDyadicFamily ψ) {u : 𝓢'(E, F)} (hu : u ∈ polynomialFunctions E F) (j : ℤ) :
    fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u = 0 := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  refine fourierMultiplierCLM_eq_zero_of_isVanishingOn
    (isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions.2 hu) fun ξ hξ h0 ↦ ?_
  have hsub : tsupport (fun ξ ↦ (ψ j ξ : ℂ)) ⊆ {ξ : E | 2 ^ j * a ≤ ‖ξ‖} :=
    closure_minimal (fun ξ hξ ↦ (hab j ξ (Complex.ofReal_ne_zero.1 hξ)).2)
      (isClosed_le continuous_const continuous_norm)
  have h : 2 ^ j * a ≤ ‖ξ‖ := hsub hξ
  rw [Set.mem_singleton_iff.1 h0, norm_zero] at h
  exact h.not_gt (by positivity)

namespace IsHomogeneousDyadicPartition

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A tempered distribution `v` satisfies `∑ⱼ v (ψⱼ f) = v f` for every Schwartz function `f` that
is flat at the origin to an order `N` depending only on `v`. -/
private theorem exists_hasSum_apply_smulLeftCLM (hψ : IsHomogeneousDyadicPartition ψ)
    (v : 𝓢'(E, F)) : ∃ N : ℕ, ∀ f : 𝓢(E, ℂ), (∀ i ≤ N, iteratedFDeriv ℝ i f 0 = 0) →
      HasSum (fun j ↦ v (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ψ j ξ : ℂ)) f)) (v f) := by
  obtain ⟨N, hN⟩ := v.exists_tendsto_zero_of_tendsto_seminorm
  refine ⟨N, fun f hf ↦ tendsto_sub_nhds_zero_iff.1 ?_⟩
  refine (hN fun k n hn ↦ hψ.tendsto_seminorm_sum_smulLeftCLM_sub hf k hn).congr fun t ↦ ?_
  simp only [map_sub, map_sum, ← SchwartzMap.smulLeftCLM_ofReal ℂ (hψ.hasTemperateGrowth _) f,
    RCLike.ofReal_eq_complex_ofReal]

/-- **Distributions with no spectrum near the origin are the sums of their blocks.** If `𝓕 u`
vanishes on a ball around the origin, then `∑ⱼ ψⱼ(D) u = u` unconditionally in `𝓢'(E, F)`. -/
theorem hasSum_fourierMultiplierCLM_of_isVanishingOn_ball (hψ : IsHomogeneousDyadicPartition ψ)
    {u : 𝓢'(E, F)} {r : ℝ} (hr : 0 < r)
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.ball 0 r)) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) u := by
  obtain ⟨N, hN⟩ := hψ.exists_hasSum_apply_smulLeftCLM (𝓕 u : 𝓢'(E, F))
  let θ : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hθ : (fun ξ ↦ (θ ξ : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (θ.hasCompactSupport.hasTemperateGrowth θ.contDiff)
  -- `𝓕 u` does not see the part `θ g` of a test function `g` near the origin.
  have hzero (g : 𝓢(E, ℂ)) :
      (𝓕 u : 𝓢'(E, F)) (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (θ ξ : ℂ)) g) = 0 := by
    refine hu _ ((SchwartzMap.tsupport_smulLeftCLM_subset _ g).trans
      (Set.inter_subset_right.trans ((tsupport_comp_subset Complex.ofReal_zero θ).trans ?_)))
    rw [θ.tsupport_eq]
    exact Metric.closedBall_subset_ball (half_lt_self hr)
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun φ ↦ ?_
  set f := 𝓕⁻ φ
  have hflat (i : ℕ) :
      iteratedFDeriv ℝ i (f - SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (θ ξ : ℂ)) f) 0 = 0 := by
    have h : ⇑(f - SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (θ ξ : ℂ)) f) =ᶠ[𝓝 0] 0 := by
      filter_upwards [θ.eventuallyEq_one] with ξ hξ
      simp [SchwartzMap.smulLeftCLM_apply_apply hθ, hξ]
    rw [(h.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
  have hsum := hN _ fun i _ ↦ hflat i
  have hcomm (j : ℤ) : SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ψ j ξ : ℂ))
      (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (θ ξ : ℂ)) f) = SchwartzMap.smulLeftCLM ℂ
        (fun ξ ↦ (θ ξ : ℂ)) (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ψ j ξ : ℂ)) f) := by
    rw [SchwartzMap.smulLeftCLM_smulLeftCLM_apply (hψ.hasTemperateGrowth_ofReal j) hθ,
      SchwartzMap.smulLeftCLM_smulLeftCLM_apply hθ (hψ.hasTemperateGrowth_ofReal j), mul_comm]
  simp only [map_sub, hcomm, hzero, sub_zero] at hsum
  simpa [HasSum, f, TemperedDistribution.fourier_apply, fourier_fourierInv_eq] using hsum

/-- The blocks of a low-pass truncation `θ(D) u` of large index vanish. -/
private theorem eventually_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero
    (hψ : IsHomogeneousDyadicPartition ψ) (θ : ContDiffBump (0 : E))
    (hθ : (fun ξ ↦ (θ ξ : ℂ)).HasTemperateGrowth) (u : 𝓢'(E, F)) :
    ∀ᶠ j in atTop, fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ))
      (fourierMultiplierCLM F (fun ξ ↦ (θ ξ : ℂ)) u) = 0 := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  filter_upwards [(tendsto_zpow_atTop_atTop_of_one_lt
    (one_lt_two (α := ℝ))).eventually_gt_atTop (θ.rOut / a)] with j hj
  rw [div_lt_iff₀ ha] at hj
  have h : (fun ξ ↦ (θ ξ : ℂ)) * (fun ξ ↦ (ψ j ξ : ℂ)) = fun _ ↦ 0 := by
    ext ξ
    by_cases hξ : ψ j ξ = 0
    · simp [hξ]
    · have : θ ξ = 0 := θ.zero_of_le_dist (by
        rw [dist_zero_right]; exact hj.le.trans (hab j ξ hξ).2)
      simp [this]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply hθ (hψ.hasTemperateGrowth_ofReal j), h]
  simp

/-- Splitting off the part of the test functions seen by their jet at the origin gives an operator
`R` with values in the polynomials such that `∑ⱼ (ψⱼ(D) u - R (ψⱼ(D) u)) = u - R u`. -/
private theorem exists_hasSum_fourierMultiplierCLM_sub (hψ : IsHomogeneousDyadicPartition ψ)
    (u : 𝓢'(E, F)) :
    ∃ R : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F), (∀ v, R v ∈ polynomialFunctions E F) ∧
      HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u -
        R (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u)) (u - R u) := by
  obtain ⟨N, hN⟩ := hψ.exists_hasSum_apply_smulLeftCLM (𝓕 u : 𝓢'(E, F))
  obtain ⟨P, R, hPflat, hR, hsub⟩ :=
    exists_isVanishingOn_fourier_compl_singleton_and_sub_apply_eq (F := F) (0 : E) N
  refine ⟨R, fun v ↦ isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions.1 (hR v),
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun φ ↦ ?_⟩
  rw [hsub, ← TemperedDistribution.fourier_apply]
  refine (hN _ (hPflat (𝓕⁻ φ))).congr fun t ↦ ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hsub, fourierMultiplierCLM_apply_apply, fourierInv_fourier_eq,
    TemperedDistribution.fourier_apply]

/-- **Homogeneous Littlewood–Paley decomposition modulo polynomials.** For every tempered
distribution `u` there are polynomials `Qⱼ`, zero for all large `j`, such that
`∑ⱼ (ψⱼ(D) u + Qⱼ) = u` unconditionally in `𝓢'(E, F)`. -/
theorem exists_hasSum_fourierMultiplierCLM_add (hψ : IsHomogeneousDyadicPartition ψ)
    (u : 𝓢'(E, F)) :
    ∃ Q : ℤ → 𝓢'(E, F), (∀ j, Q j ∈ polynomialFunctions E F) ∧ (∀ᶠ j in atTop, Q j = 0) ∧
      HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u + Q j) u := by
  let θ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hθ : (fun ξ ↦ (θ ξ : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (θ.hasCompactSupport.hasTemperateGrowth θ.contDiff)
  -- Split `u = v + w` into its low frequencies `v = θ(D) u` and its high frequencies `w`.
  set v := fourierMultiplierCLM F (fun ξ ↦ (θ ξ : ℂ)) u with hv
  set w := fourierMultiplierCLM F (fun ξ ↦ 1 - (θ ξ : ℂ)) u
  have huvw : v + w = u := by
    rw [← _root_.add_apply, ← fourierMultiplierCLM_add hθ (by fun_prop)]
    simp [Pi.add_def]
  -- The blocks of `w` sum to `w`, and those of `v` need corrections, zero for large `j`.
  have hw : HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) w) w :=
    hψ.hasSum_fourierMultiplierCLM_of_isVanishingOn_ball one_pos <|
      isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ by
        simp [θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hξ)]) u
  obtain ⟨R, hR, hsum⟩ := hψ.exists_hasSum_fourierMultiplierCLM_sub v
  refine ⟨fun j ↦ (if j = 0 then R v else 0) -
    R (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) v), fun j ↦ sub_mem ?_ (hR _), ?_, ?_⟩
  · split_ifs
    exacts [hR v, zero_mem _]
  · filter_upwards [hψ.eventually_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero θ hθ u,
      eventually_gt_atTop 0] with j hj hj0
    rw [hv, hj, map_zero, ite_eq_right hj0.ne', sub_zero]
  · convert (hw.add hsum).add (hasSum_ite_eq (0 : ℤ) (R v)) using 1
    · funext j
      conv_lhs => rw [← huvw, map_add]
      dsimp only
      abel
    · rw [← huvw]
      abel

/-- **Homogeneous Littlewood–Paley decomposition in the quotient by the polynomials.** For every
tempered distribution `u`, the classes of the blocks `ψⱼ(D) u` sum unconditionally to the class of
`u` in `𝓢'(E, F) ⧸ polynomialFunctions E F`. -/
theorem hasSum_mkQL_fourierMultiplierCLM (hψ : IsHomogeneousDyadicPartition ψ) (u : 𝓢'(E, F)) :
    HasSum (fun j ↦ (polynomialFunctions E F).mkQL
      (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u)) ((polynomialFunctions E F).mkQL u) := by
  obtain ⟨Q, hQ, -, hsum⟩ := hψ.exists_hasSum_fourierMultiplierCLM_add u
  refine ((polynomialFunctions E F).mkQL.hasSum hsum).congr_fun fun j ↦ ?_
  rw [map_add, left_eq_add]
  exact (Submodule.Quotient.mk_eq_zero _).2 (hQ j)

/-- **The polynomials are the distributions without homogeneous blocks:** `ψⱼ(D) u = 0` for every
`j ∈ ℤ` if and only if `u` is a polynomial. -/
theorem forall_fourierMultiplierCLM_eq_zero_iff (hψ : IsHomogeneousDyadicPartition ψ)
    {u : 𝓢'(E, F)} : (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u = 0) ↔
      u ∈ polynomialFunctions E F := by
  refine ⟨fun h ↦ ?_, hψ.fourierMultiplierCLM_eq_zero_of_mem_polynomialFunctions⟩
  have hsum := hψ.hasSum_mkQL_fourierMultiplierCLM u
  simp only [h, map_zero] at hsum
  exact (Submodule.Quotient.mk_eq_zero _).1 (hsum.unique hasSum_zero)

end IsHomogeneousDyadicPartition

end TauCeti
