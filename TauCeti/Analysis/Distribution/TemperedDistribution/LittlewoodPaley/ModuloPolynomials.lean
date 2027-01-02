/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.Distribution.TemperedDistribution.Polynomial
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.HomogeneousPartition
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley.HomogeneousDyadicPartition
import TauCeti.Analysis.Distribution.TemperedDistribution.Seminorm
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TemperedDistribution.Support

/-!
# Homogeneous Littlewood–Paley reconstruction modulo polynomials

Let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic partition
(`TauCeti.IsHomogeneousDyadicPartition`) of a finite-dimensional real inner product space `E`, for
instance the dilates of `χ (2⁻¹ ·) - χ` for a smooth compactly supported `χ` equal to `1` near the
origin. This file proves that

`u = ∑_{j ∈ ℤ} ψⱼ(D) u` modulo polynomials

for **every** tempered distribution `u`, with values in any normed space.

Without a correction the series need not converge: nothing controls the blocks `ψⱼ(D) u` as
`j → -∞`. What is true is that there are polynomials `Qⱼ`, zero for `j > 0`, such that
`∑_{j ∈ ℤ} (ψⱼ(D) u + Qⱼ)` converges to `u`, unconditionally in `𝓢'(E, F)`
(`TauCeti.IsHomogeneousDyadicPartition.exists_hasSum_fourierMultiplierCLM_add`). In the quotient of
`𝓢'(E, F)` by the closed subspace of polynomials the corrections disappear, and the class of `u` is
the sum of the classes of its blocks
(`TauCeti.IsHomogeneousDyadicPartition.hasSum_mkQ_fourierMultiplierCLM`). In particular, all the
blocks of `u` vanish if and only if `u` is a polynomial. If `𝓕 u` vanishes near the origin, then no
correction is needed.

## The argument

Tested against `𝓕 g`, the block `ψⱼ(D) u` is `𝓕 u (ψⱼ g)`, and `𝓕 u` has some finite order `N`. If
the derivatives of `g` of order at most `N` vanish at the origin, then `∑ⱼ ψⱼ g` converges to `g` in
the Schwartz seminorms of order at most `N`
(`TauCeti.IsHomogeneousDyadicPartition.tendsto_seminorm_sum_smulLeftCLM_sub`), so the series
`∑ⱼ ψⱼ(D) u` converges to `u` on `𝓕 g`. For a general test function `𝓕 h`, subtract from `h` a
function `P h` that carries its jet at the origin. This amounts to subtracting from each
distribution `v` a polynomial `R v`, where `R` is linear and continuous
(`TemperedDistribution.exists_isVanishingOn_fourier_compl_singleton_and_sub_apply_eq`), so that
`∑ⱼ (ψⱼ(D) u - R (ψⱼ(D) u)) = u - R u`. To have corrections only for `j ≤ 0`, this is applied to a
low-frequency part of `u`, and the rest of `u` needs no correction.

## Main declarations

* `TauCeti.IsHomogeneousDyadicPartition.exists_forall_hasSum_fourierMultiplierCLM_apply_fourier`:
  `∑ⱼ ψⱼ(D) u` converges to `u` on the Fourier transforms of functions flat at the origin.
* `TauCeti.IsHomogeneousDyadicPartition.hasSum_fourierMultiplierCLM_of_isVanishingOn_ball`: a
  distribution with no spectrum near the origin is the sum of its blocks.
* `TauCeti.IsHomogeneousDyadicPartition.exists_hasSum_fourierMultiplierCLM_add` and
  `TauCeti.IsHomogeneousDyadicPartition.exists_tendsto_sum_Ioc_fourierMultiplierCLM_add`: the
  reconstruction modulo polynomials of every tempered distribution, as an unconditional sum and for
  the partial sums over `a < j ≤ b`.
* `TauCeti.IsHomogeneousDyadicPartition.hasSum_mkQ_fourierMultiplierCLM`: the reconstruction in the
  quotient by the polynomials.
* `TauCeti.IsHomogeneousDyadicPartition.forall_fourierMultiplierCLM_eq_zero_iff` and
  `TauCeti.IsHomogeneousDyadicPartition.forall_fourierMultiplierCLM_eq_iff`: the blocks determine a
  tempered distribution exactly up to a polynomial.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Sections 2.2
  and 2.3.
* J. Peetre, *New Thoughts on Besov Spaces*, Duke University Mathematics Series 1, 1976, Chapter 3.
-/

public section

open Filter Metric Topology
open Distribution FourierTransform TemperedDistribution
open scoped ContDiff SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] {ψ : ℤ → E → ℝ}

/-- **The blocks of a polynomial vanish.** The Fourier multipliers `ψⱼ(D)` of a homogeneous dyadic
family annihilate the polynomials, since `ψⱼ` vanishes near the origin. -/
theorem IsHomogeneousDyadicFamily.fourierMultiplierCLM_eq_zero_of_mem_polynomialFunctions
    (hψ : IsHomogeneousDyadicFamily ψ) {u : 𝓢'(E, F)} (hu : u ∈ polynomialFunctions E F) (j : ℤ) :
    fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u = 0 := by
  refine fourierMultiplierCLM_eq_zero_of_isVanishingOn
    (isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions.2 hu) fun ξ hξ h0 ↦ ?_
  rw [Set.mem_singleton_iff.1 h0] at hξ
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hξ
  filter_upwards [hψ.eventuallyEq_zero j] with η hη
  simp [hη]

namespace IsHomogeneousDyadicPartition

/-- **Reconstruction on test functions flat at the origin.** For every tempered distribution `u`
there is an order `N` such that `∑ⱼ (ψⱼ(D) u) (𝓕 g) = u (𝓕 g)` for every Schwartz function `g` whose
derivatives of order at most `N` vanish at the origin. -/
theorem exists_forall_hasSum_fourierMultiplierCLM_apply_fourier
    (hψ : IsHomogeneousDyadicPartition ψ) (u : 𝓢'(E, F)) :
    ∃ N : ℕ, ∀ g : 𝓢(E, ℂ), (∀ i ≤ N, iteratedFDeriv ℝ i g 0 = 0) →
      HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u (𝓕 g)) (u (𝓕 g)) := by
  obtain ⟨N, hN⟩ := (𝓕 u : 𝓢'(E, F)).exists_tendsto_zero_of_tendsto_seminorm
  refine ⟨N, fun g hg ↦ tendsto_sub_nhds_zero_iff.1 ?_⟩
  refine (hN fun k n hn ↦ hψ.tendsto_seminorm_sum_smulLeftCLM_sub k
    fun i hi ↦ hg i (hi.trans hn)).congr fun t ↦ ?_
  rw [map_sub, map_sum, TemperedDistribution.fourier_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  beta_reduce
  rw [fourierMultiplierCLM_apply_apply, fourierInv_fourier_eq, TemperedDistribution.fourier_apply,
    ← SchwartzMap.smulLeftCLM_ofReal ℂ (hψ.hasTemperateGrowth j), RCLike.ofReal_eq_complex_ofReal]

/-- **Reconstruction without low frequencies.** If the Fourier transform of `u` vanishes on a ball
of positive radius about the origin, then `u = ∑_{j ∈ ℤ} ψⱼ(D) u`, unconditionally in
`𝓢'(E, F)`. -/
theorem hasSum_fourierMultiplierCLM_of_isVanishingOn_ball (hψ : IsHomogeneousDyadicPartition ψ)
    {u : 𝓢'(E, F)} {r : ℝ} (hr : 0 < r) (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (ball 0 r)) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) u := by
  -- The symbol `m = 1 - φ` vanishes near the origin and is equal to `1` near the spectrum of `u`.
  set φ : ContDiffBump (0 : E) := ballBump 0 hr
  set m : E → ℂ := fun ξ ↦ ((1 - φ ξ : ℝ) : ℂ)
  have hφ : (⇑φ).HasTemperateGrowth := φ.hasCompactSupport.hasTemperateGrowth φ.contDiff
  have hm : m.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp ((Function.HasTemperateGrowth.const 1).sub hφ)
  have hmu : fourierMultiplierCLM F m u = u := by
    refine fourierMultiplierCLM_eq_self_of_isVanishingOn hu hm ?_
    have hm1 : m - 1 = fun ξ ↦ ((-φ ξ : ℝ) : ℂ) := by
      funext ξ
      simp [m]
    rw [hm1]
    refine (tsupport_comp_subset (g := fun x : ℝ ↦ ((-x : ℝ) : ℂ)) (by simp) φ).trans ?_
    rw [φ.tsupport_eq, ballBump_rOut]
    exact closedBall_subset_ball (half_lt_self hr)
  obtain ⟨N, hN⟩ := hψ.exists_forall_hasSum_fourierMultiplierCLM_apply_fourier u
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun h ↦ ?_
  have key := hN (SchwartzMap.smulLeftCLM ℂ m (𝓕⁻ h)) fun i _ ↦ ?_
  · have hv (v : 𝓢'(E, F)) : v (𝓕 (SchwartzMap.smulLeftCLM ℂ m (𝓕⁻ h))) =
        fourierMultiplierCLM F m v h := (fourierMultiplierCLM_apply_apply m v h).symm
    simp only [hv, fourierMultiplierCLM_fourierMultiplierCLM_comm m, hmu] at key
    simpa only [HasSum, sum_apply] using key
  · have h0 : ⇑(SchwartzMap.smulLeftCLM ℂ m (𝓕⁻ h)) =ᶠ[𝓝 0] 0 := by
      filter_upwards [φ.eventuallyEq_one] with ξ hξ
      rw [SchwartzMap.smulLeftCLM_apply_apply hm]
      simp [m, hξ]
    rw [(h0.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]

/-- **The low frequencies of a tempered distribution.** Every tempered distribution `u` differs by a
distribution with no spectrum near the origin from a distribution `v` whose blocks `ψⱼ(D) v` vanish
for `j > 0`. -/
private theorem exists_lowFrequencyPart (hψ : IsHomogeneousDyadicPartition ψ) (u : 𝓢'(E, F)) :
    ∃ (v : 𝓢'(E, F)) (r : ℝ), 0 < r ∧
      (∀ j, 0 < j → fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) v = 0) ∧
        IsVanishingOn (𝓕 (u - v) : 𝓢'(E, F)) (ball 0 r) := by
  obtain ⟨a, _, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  set φ : ContDiffBump (0 : E) := ⟨a, 2 * a, ha, by linarith⟩
  have hφ : (fun ξ ↦ (φ ξ : ℂ)).HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal.comp
    (φ.hasCompactSupport.hasTemperateGrowth φ.contDiff)
  set v := fourierMultiplierCLM F (fun ξ ↦ (φ ξ : ℂ)) u
  refine ⟨v, a, ha, fun j hj ↦ ?_, ?_⟩
  · have h0 : (fun ξ ↦ (φ ξ : ℂ)) * (fun ξ ↦ (ψ j ξ : ℂ)) = fun _ ↦ 0 := by
      funext ξ
      rcases eq_or_ne (ψ j ξ) 0 with h | h
      · simp [h]
      have hξ : φ.rOut ≤ dist ξ 0 := by
        rw [dist_zero_right]
        have h2 : (2 : ℝ) ≤ 2 ^ j := by
          simpa using zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ j by omega)
        exact (mul_le_mul_of_nonneg_right h2 ha.le).trans (hab j ξ h).2
      simp [φ.zero_of_le_dist hξ]
    simp only [v]
    rw [fourierMultiplierCLM_fourierMultiplierCLM_apply hφ (hψ.hasTemperateGrowth_ofReal j), h0]
    simp
  · -- `φ = 1` on the ball of radius `a`, so `𝓕 (u - v) = 𝓕 u - φ 𝓕 u` has no support there.
    have hsub := dsupport_sub_smulLeftCLM_subset (𝓕 u) hφ (isOpen_ball (x := 0) (ε := a))
      fun ξ hξ ↦ by simp [φ.one_of_mem_closedBall (ball_subset_closedBall hξ)]
    have heq : (𝓕 (u - v) : 𝓢'(E, F)) = 𝓕 u - smulLeftCLM F (fun ξ ↦ (φ ξ : ℂ)) (𝓕 u) := by
      simp only [v]
      rw [fourier_sub, fourierMultiplierCLM_apply, fourier_fourierInv_eq]
    rw [heq]
    exact (isVanishingOn_iff_disjoint_dsupport _ isOpen_ball).2
      (Set.subset_compl_iff_disjoint_left.1 hsub)

/-- **Homogeneous Littlewood–Paley reconstruction modulo polynomials.** Let `ψ` be a smooth
homogeneous dyadic partition. For every tempered distribution `u` there are polynomials `Qⱼ`, zero
for `j > 0`, such that `u = ∑_{j ∈ ℤ} (ψⱼ(D) u + Qⱼ)`, unconditionally in `𝓢'(E, F)`. So
`u = ∑_{j ∈ ℤ} ψⱼ(D) u` modulo polynomials, for every `u`, with no hypothesis at low
frequencies. -/
theorem exists_hasSum_fourierMultiplierCLM_add (hψ : IsHomogeneousDyadicPartition ψ)
    (u : 𝓢'(E, F)) :
    ∃ Q : ℤ → 𝓢'(E, F), (∀ j, Q j ∈ polynomialFunctions E F) ∧ (∀ j, 0 < j → Q j = 0) ∧
      HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u + Q j) u := by
  obtain ⟨v, r, hr, hv, huv⟩ := hψ.exists_lowFrequencyPart u
  obtain ⟨N, hN⟩ := hψ.exists_forall_hasSum_fourierMultiplierCLM_apply_fourier v
  obtain ⟨P, R, hP, hR, hsub⟩ :=
    exists_isVanishingOn_fourier_compl_singleton_and_sub_apply_eq (F := F) (0 : E) N
  have hR' (w : 𝓢'(E, F)) : R w ∈ polynomialFunctions E F :=
    isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions.1 (hR w)
  -- Modulo the polynomials `R (ψⱼ(D) v)`, the distribution `v` is the sum of its blocks.
  have hlow : HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) v -
      R (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) v)) (v - R v) := by
    refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun h ↦ ?_
    simpa only [HasSum, sum_apply, hsub] using hN _ (hP (𝓕⁻ h))
  refine ⟨fun j ↦ (if j = 0 then R v else 0) - R (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) v),
    fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · refine sub_mem ?_ (hR' _)
    split_ifs
    exacts [hR' v, zero_mem _]
  · simp [hv j hj, hj.ne']
  · convert ((hψ.hasSum_fourierMultiplierCLM_of_isVanishingOn_ball hr huv).add hlow).add
      (hasSum_ite_eq 0 (R v)) using 1
    · funext j
      beta_reduce
      rw [map_sub]
      abel
    · abel

/-- **Homogeneous Littlewood–Paley reconstruction modulo polynomials, for two-sided partial sums.**
Let `ψ` be a smooth homogeneous dyadic partition. For every tempered distribution `u` there are
polynomials `Qₐ`, `a ∈ ℤ`, such that `∑_{a < j ≤ b} ψⱼ(D) u + Qₐ` converges to `u` as `a → -∞` and
`b → ∞`. The correction does not depend on `b`. -/
theorem exists_tendsto_sum_Ioc_fourierMultiplierCLM_add (hψ : IsHomogeneousDyadicPartition ψ)
    (u : 𝓢'(E, F)) :
    ∃ Q : ℤ → 𝓢'(E, F), (∀ a, Q a ∈ polynomialFunctions E F) ∧
      Tendsto (fun ab : ℤ × ℤ ↦
        ∑ j ∈ Finset.Ioc ab.1 ab.2, fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u + Q ab.1)
          (atBot ×ˢ atTop) (𝓝 u) := by
  obtain ⟨Q, hQ, hQ0, hsum⟩ := hψ.exists_hasSum_fourierMultiplierCLM_add u
  refine ⟨fun a ↦ ∑ j ∈ Finset.Ioc a 0, Q j, fun a ↦ sum_mem fun j _ ↦ hQ j,
    (hsum.comp Finset.tendsto_Ioc_atBot_prod_atTop).congr' ?_⟩
  filter_upwards [tendsto_snd.eventually (eventually_ge_atTop (0 : ℤ))] with ab hb
  rw [Function.comp_apply, Finset.sum_add_distrib]
  congr 1
  refine (Finset.sum_subset (Finset.Ioc_subset_Ioc_right hb) fun j hj hj' ↦ hQ0 j ?_).symm
  simp only [Finset.mem_Ioc, not_and, not_le] at hj hj'
  exact hj' hj.1

/-- **Homogeneous Littlewood–Paley reconstruction in the distributions modulo polynomials.** Let `ψ`
be a smooth homogeneous dyadic partition. In the quotient of the tempered distributions by the
polynomials, a Hausdorff space, the class of every `u` is the unconditional sum of the classes of
its blocks `ψⱼ(D) u`. -/
theorem hasSum_mkQ_fourierMultiplierCLM (hψ : IsHomogeneousDyadicPartition ψ) (u : 𝓢'(E, F)) :
    HasSum (fun j ↦ (polynomialFunctions E F).mkQ (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u))
      ((polynomialFunctions E F).mkQ u) := by
  obtain ⟨Q, hQ, -, hsum⟩ := hψ.exists_hasSum_fourierMultiplierCLM_add u
  refine (hsum.map (polynomialFunctions E F).mkQ (polynomialFunctions E F).continuous_mkQ).congr_fun
    fun j ↦ ?_
  rw [Function.comp_apply, map_add, Submodule.mkQ_apply _ (Q j),
    (Submodule.Quotient.mk_eq_zero _).2 (hQ j), add_zero]

/-- **Only the polynomials have no blocks.** For a smooth homogeneous dyadic partition `ψ`, all the
blocks `ψⱼ(D) u` of a tempered distribution `u` vanish if and only if `u` is a polynomial. -/
theorem forall_fourierMultiplierCLM_eq_zero_iff (hψ : IsHomogeneousDyadicPartition ψ)
    {u : 𝓢'(E, F)} :
    (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u = 0) ↔ u ∈ polynomialFunctions E F := by
  refine ⟨fun h ↦ ?_, fun hu j ↦ hψ.fourierMultiplierCLM_eq_zero_of_mem_polynomialFunctions hu j⟩
  have hsum := hψ.hasSum_mkQ_fourierMultiplierCLM u
  simp only [h, map_zero] at hsum
  exact (Submodule.Quotient.mk_eq_zero _).1 (hsum.unique hasSum_zero)

/-- **The blocks determine a distribution up to a polynomial.** For a smooth homogeneous dyadic
partition `ψ`, two tempered distributions have the same blocks if and only if their difference is a
polynomial. -/
theorem forall_fourierMultiplierCLM_eq_iff (hψ : IsHomogeneousDyadicPartition ψ)
    {u v : 𝓢'(E, F)} :
    (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u =
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) v) ↔ u - v ∈ polynomialFunctions E F := by
  simp only [← hψ.forall_fourierMultiplierCLM_eq_zero_iff, map_sub, sub_eq_zero]

end IsHomogeneousDyadicPartition

end TauCeti
