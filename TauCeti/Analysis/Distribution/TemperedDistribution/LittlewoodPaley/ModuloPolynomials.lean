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
import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.HomogeneousPartition
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Seminorm
import TauCeti.Analysis.Distribution.TemperedDistribution.Support

/-!
# Homogeneous dyadic decompositions modulo polynomials

Let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic partition
(`TauCeti.IsHomogeneousDyadicPartition`) of a finite-dimensional real inner product space `E`, and
let `ψⱼ(D) = 𝓕⁻ ψⱼ 𝓕` be its frequency blocks. This file proves that

`∑_{j ∈ ℤ} ψⱼ(D) = I` on `𝓢'(E, F)` modulo polynomials.

The series `∑ⱼ ψⱼ(D) u` need not converge in `𝓢'(E, F)`, and when it does, its sum need not be `u`:
every block annihilates the polynomials, since `ψⱼ` vanishes near the origin. The precise statement
is that the series converges to `u` in the quotient of `𝓢'(E, F)` by the polynomial functions
(`TemperedDistribution.polynomialFunctions`), unconditionally and for every `u`
(`TauCeti.IsHomogeneousDyadicPartition.hasSum_mkQ_fourierMultiplierCLM`). This quotient is
Hausdorff, because the polynomial functions form a closed subspace, so the sum is unique. In
`𝓢'(E, F)` itself, there are polynomials `qⱼ`, zero for `j > 0`, with `∑ⱼ (ψⱼ(D) u + qⱼ) = u`
(`TauCeti.IsHomogeneousDyadicPartition.exists_hasSum_fourierMultiplierCLM_add`). Only the low
frequencies need a correction.

No relation between the pieces at different scales is used. In particular the results apply to the
dilates of `χ (2⁻¹ ·) - χ` for any smooth cutoff function `χ`
(`TauCeti.isHomogeneousDyadicPartition_telescope`).

## The argument

Tested against `f`, the block is `ψⱼ(D) u f = 𝓕 u (ψⱼ 𝓕⁻ f)`. If `𝓕⁻ f` were flat at the origin, the
series `∑ⱼ ψⱼ 𝓕⁻ f` would converge to `𝓕⁻ f` in the Schwartz seminorms of low order
(`TauCeti.IsHomogeneousDyadicPartition.tendsto_seminorm_sum_smulLeftCLM_sub`), and `𝓕 u` is bounded
by seminorms of some order `N`. In general, subtract from `𝓕⁻ f` a function that depends only on its
jet of order `N` at the origin. This changes each block, and `u`, by a distribution with spectrum
at the origin
(`TemperedDistribution.exists_isVanishingOn_fourier_compl_singleton_and_sub_apply_eq`), which is a
polynomial. To see that no correction is needed for `j > 0`, split off from `u` a part
whose spectrum lies in a small ball, where these `ψⱼ` vanish. The remaining part has no spectrum
near the origin, and it is the sum of its blocks without corrections.

## Main declarations

* `TauCeti.IsHomogeneousDyadicFamily.fourierMultiplierCLM_eq_zero_of_mem_polynomialFunctions`: the
  blocks annihilate polynomials.
* `TauCeti.IsHomogeneousDyadicPartition.hasSum_fourierMultiplierCLM_of_isVanishingOn_ball`: a
  distribution without spectrum near the origin is the sum of its blocks.
* `TauCeti.IsHomogeneousDyadicPartition.exists_hasSum_fourierMultiplierCLM_add`: every tempered
  distribution is the sum of its blocks corrected by polynomials.
* `TauCeti.IsHomogeneousDyadicPartition.hasSum_mkQ_fourierMultiplierCLM`: every tempered
  distribution is the sum of its blocks in the quotient by the polynomials.
* `TauCeti.IsHomogeneousDyadicPartition.sub_mem_polynomialFunctions_of_tendsto_sum`: if the series
  of the blocks of `u` converges to `v` in `𝓢'(E, F)`, then `u - v` is a polynomial.
* `TauCeti.IsHomogeneousDyadicPartition.forall_fourierMultiplierCLM_eq_zero_iff`: the polynomials
  are the distributions all of whose blocks vanish.

## References

* J. Peetre, *New thoughts on Besov spaces*, Duke University Mathematics Series 1, 1976.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.2.
-/

public section

open Distribution Filter FourierTransform Metric TemperedDistribution Topology
open scoped SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] {ψ : ℤ → E → ℝ}

/-- **The blocks of a homogeneous dyadic family annihilate polynomials**, since the pieces vanish
near the origin. -/
theorem IsHomogeneousDyadicFamily.fourierMultiplierCLM_eq_zero_of_mem_polynomialFunctions
    (hψ : IsHomogeneousDyadicFamily ψ) {u : 𝓢'(E, F)} (hu : u ∈ polynomialFunctions E F) (j : ℤ) :
    fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u = 0 := by
  refine fourierMultiplierCLM_eq_zero_of_isVanishingOn
    (isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions.2 hu) ?_
  rw [Set.subset_compl_singleton_iff, notMem_tsupport_iff_eventuallyEq]
  filter_upwards [hψ.eventuallyEq_zero j] with ξ hξ
  simp [hξ]

namespace IsHomogeneousDyadicPartition

/-- The blocks of `u` tested against a Fourier transform `𝓕 h` are `𝓕 u` tested against `ψⱼ h`. -/
private theorem fourierMultiplierCLM_apply_eq (hψ : IsHomogeneousDyadicPartition ψ) (u : 𝓢'(E, F))
    (j : ℤ) (h : 𝓢(E, ℂ)) : fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u (𝓕 h) =
      (𝓕 u : 𝓢'(E, F)) (SchwartzMap.smulLeftCLM ℂ (ψ j) h) := by
  rw [fourierMultiplierCLM_apply_apply, fourierInv_fourier_eq, TemperedDistribution.fourier_apply,
    ← SchwartzMap.smulLeftCLM_ofReal ℂ (hψ.hasTemperateGrowth j), RCLike.ofReal_eq_complex_ofReal]

/-- If the symbol `g` vanishes near the origin, then `g(D) u` is the sum of its blocks. -/
private theorem hasSum_fourierMultiplierCLM_of_eventuallyEq_zero
    (hψ : IsHomogeneousDyadicPartition ψ) {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (hg0 : g =ᶠ[𝓝 0] 0) (u : 𝓢'(E, F)) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (fourierMultiplierCLM F g u))
      (fourierMultiplierCLM F g u) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun f ↦ ?_
  -- Tested against `f`, both sides are `𝓕 u` at products with the flat function `g 𝓕⁻ f`.
  set h := SchwartzMap.smulLeftCLM ℂ g (𝓕⁻ f)
  have hflat (i : ℕ) : iteratedFDeriv ℝ i h 0 = 0 := by
    have h0 : ⇑h =ᶠ[𝓝 0] 0 := by
      filter_upwards [hg0] with y hy
      simp [h, SchwartzMap.smulLeftCLM_apply_apply hg, hy]
    rw [(h0.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
  have hsum := (hψ.hasSum_smulLeftCLM hflat).map (𝓕 u : 𝓢'(E, F)) (map_continuous _)
  have hu : fourierMultiplierCLM F g u f = (𝓕 u : 𝓢'(E, F)) h := by
    rw [fourierMultiplierCLM_apply_apply, TemperedDistribution.fourier_apply]
  rw [hu]
  refine hsum.congr fun t ↦ ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourierMultiplierCLM_fourierMultiplierCLM_comm, fourierMultiplierCLM_apply_apply,
    hψ.fourierMultiplierCLM_apply_eq, Function.comp_apply]

/-- If `θ` is a bump function about the origin, then `u - θ(D) u` is the sum of its blocks. -/
private theorem hasSum_fourierMultiplierCLM_sub_bump (hψ : IsHomogeneousDyadicPartition ψ)
    (θ : ContDiffBump (0 : E)) (u : 𝓢'(E, F)) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ))
      (u - fourierMultiplierCLM F (fun ξ ↦ (θ ξ : ℂ)) u))
      (u - fourierMultiplierCLM F (fun ξ ↦ (θ ξ : ℂ)) u) := by
  have hθ : (fun ξ ↦ (θ ξ : ℂ)).HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal.comp <|
    θ.hasCompactSupport.hasTemperateGrowth θ.contDiff
  have hθ' : (fun ξ ↦ 1 - (θ ξ : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).sub hθ
  have hsub : fourierMultiplierCLM F (fun ξ ↦ 1 - (θ ξ : ℂ)) u =
      u - fourierMultiplierCLM F (fun ξ ↦ (θ ξ : ℂ)) u := by
    have h1 : (fun ξ ↦ 1 - (θ ξ : ℂ)) + (fun ξ ↦ (θ ξ : ℂ)) = fun _ ↦ 1 := by ext; simp
    rw [eq_sub_iff_add_eq, ← _root_.add_apply, ← fourierMultiplierCLM_add hθ' hθ, h1]
    simp
  rw [← hsub]
  refine hψ.hasSum_fourierMultiplierCLM_of_eventuallyEq_zero hθ' ?_ u
  filter_upwards [θ.eventuallyEq_one] with ξ hξ
  simp [hξ]

/-- **Distributions without low frequencies are the sums of their blocks.** If the Fourier transform
of `u` vanishes on a ball about the origin, then `u = ∑_{j ∈ ℤ} ψⱼ(D) u`, unconditionally in
`𝓢'(E, F)`. -/
theorem hasSum_fourierMultiplierCLM_of_isVanishingOn_ball (hψ : IsHomogeneousDyadicPartition ψ)
    {u : 𝓢'(E, F)} {r : ℝ} (hr : 0 < r) (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (ball 0 r)) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) u := by
  let θ : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hθu : fourierMultiplierCLM F (fun ξ ↦ (θ ξ : ℂ)) u = 0 := by
    refine fourierMultiplierCLM_eq_zero_of_isVanishingOn hu ?_
    refine (closure_mono fun ξ hξ ↦ ?_).trans
      (θ.tsupport_eq.trans_subset (closedBall_subset_ball (by simp [θ, hr])))
    exact fun h ↦ hξ (by simp [h])
  simpa only [hθu, sub_zero] using hψ.hasSum_fourierMultiplierCLM_sub_bump θ u

/-- For each `u` there is a continuous linear map `R` on `𝓢'(E, F)`, with polynomials as values,
such that the blocks of `u`, each corrected by its image under `R`, sum to `u - R u`. -/
private theorem exists_hasSum_fourierMultiplierCLM_sub (hψ : IsHomogeneousDyadicPartition ψ)
    (u : 𝓢'(E, F)) : ∃ R : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F), (∀ v, R v ∈ polynomialFunctions E F) ∧
      HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u -
        R (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u)) (u - R u) := by
  obtain ⟨N, hN⟩ := (𝓕 u : 𝓢'(E, F)).exists_tendsto_zero_of_tendsto_seminorm
  obtain ⟨P, R, hPflat, hR, hsub⟩ :=
    exists_isVanishingOn_fourier_compl_singleton_and_sub_apply_eq (F := F) (0 : E) N
  refine ⟨R, fun v ↦ isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions.1 (hR v),
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun f ↦ ?_⟩
  set h := 𝓕⁻ f - P (𝓕⁻ f)
  have hlim := (hN fun k n hn ↦
    hψ.tendsto_seminorm_sum_smulLeftCLM_sub (hPflat (𝓕⁻ f)) k hn).add_const ((𝓕 u : 𝓢'(E, F)) h)
  rw [zero_add] at hlim
  rw [hsub, ← TemperedDistribution.fourier_apply]
  refine hlim.congr fun t ↦ ?_
  rw [map_sub, sub_add_cancel, map_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hsub, hψ.fourierMultiplierCLM_apply_eq]

/-- **Every tempered distribution is the sum of its blocks, corrected by polynomials at low
frequencies.** For a smooth homogeneous dyadic partition `ψ` and a tempered distribution `u` there
are polynomials `qⱼ`, `j ∈ ℤ`, with `qⱼ = 0` for `j > 0`, such that `∑_{j ∈ ℤ} (ψⱼ(D) u + qⱼ) = u`
unconditionally in `𝓢'(E, F)`. -/
theorem exists_hasSum_fourierMultiplierCLM_add (hψ : IsHomogeneousDyadicPartition ψ)
    (u : 𝓢'(E, F)) : ∃ q : ℤ → 𝓢'(E, F), (∀ j, q j ∈ polynomialFunctions E F) ∧
      (∀ j, 0 < j → q j = 0) ∧
        HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u + q j) u := by
  obtain ⟨a, ha, h0⟩ := hψ.exists_forall_eq_zero_of_norm_lt
  -- Split `u = w + (u - w)`, where `w = θ(D) u` has its spectrum in the ball of radius `a`.
  let θ : ContDiffBump (0 : E) := ⟨a / 2, a, by positivity, by linarith⟩
  have hθ : (fun ξ ↦ (θ ξ : ℂ)).HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal.comp <|
    θ.hasCompactSupport.hasTemperateGrowth θ.contDiff
  set w := fourierMultiplierCLM F (fun ξ ↦ (θ ξ : ℂ)) u
  have hhigh : HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (u - w)) (u - w) :=
    hψ.hasSum_fourierMultiplierCLM_sub_bump θ u
  obtain ⟨R, hR, hlow⟩ := hψ.exists_hasSum_fourierMultiplierCLM_sub w
  -- The blocks of `w` with `j > 0` vanish, since `2^j a > a`.
  have hw (j : ℤ) (hj : 0 < j) : fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) w = 0 := by
    rw [fourierMultiplierCLM_fourierMultiplierCLM_apply hθ (hψ.hasTemperateGrowth_ofReal j)]
    have : (fun ξ ↦ (θ ξ : ℂ)) * (fun ξ ↦ (ψ j ξ : ℂ)) = fun _ ↦ 0 := by
      ext ξ
      rcases lt_or_ge ‖ξ‖ (2 ^ j * a) with h | h
      · simp [h0 j ξ h]
      · have h2 : a ≤ dist ξ 0 := by
          rw [dist_zero_right]
          exact (le_mul_of_one_le_left ha.le (one_le_zpow₀ one_le_two hj.le)).trans h
        simp [θ.zero_of_le_dist h2]
    rw [this]
    simp
  refine ⟨fun j ↦ (if j = 0 then R w else 0) - R (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) w),
    fun j ↦ sub_mem ?_ (hR _), fun j hj ↦ by simp [hj.ne', hw j hj], ?_⟩
  · split_ifs
    exacts [hR w, zero_mem _]
  · convert (hlow.add hhigh).add (hasSum_ite_eq (0 : ℤ) (R w)) using 1
    · ext1 j
      simp only [map_sub]
      abel
    · abel

/-- **`∑_{j ∈ ℤ} ψⱼ(D) = I` modulo polynomials.** For a smooth homogeneous dyadic partition `ψ`,
every tempered distribution is the unconditional sum of its frequency blocks in the quotient of
`𝓢'(E, F)` by the polynomial functions. The quotient is Hausdorff, since the polynomial functions
are closed (`TemperedDistribution.isClosed_polynomialFunctions`). -/
theorem hasSum_mkQ_fourierMultiplierCLM (hψ : IsHomogeneousDyadicPartition ψ) (u : 𝓢'(E, F)) :
    HasSum (fun j ↦ (polynomialFunctions E F).mkQ
      (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u)) ((polynomialFunctions E F).mkQ u) := by
  obtain ⟨q, hq, -, hsum⟩ := hψ.exists_hasSum_fourierMultiplierCLM_add u
  refine (hsum.map (polynomialFunctions E F).mkQ (Submodule.continuous_mkQ _)).congr_fun fun j ↦ ?_
  exact (Submodule.Quotient.eq _).2 (by simpa using neg_mem (hq j))

/-- **A sum of the blocks differs from the distribution by a polynomial.** If the two-sided partial
sums `∑_{a < j ≤ b} ψⱼ(D) u` converge to `v` in `𝓢'(E, F)` as `a → -∞` and `b → ∞`, then `u - v` is
a polynomial function. -/
theorem sub_mem_polynomialFunctions_of_tendsto_sum (hψ : IsHomogeneousDyadicPartition ψ)
    {u v : 𝓢'(E, F)} (h : Tendsto (fun ab : ℤ × ℤ ↦
      ∑ j ∈ Finset.Ioc ab.1 ab.2, fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u)
        (atBot ×ˢ atTop) (𝓝 v)) :
    u - v ∈ polynomialFunctions E F := by
  refine (Submodule.Quotient.eq _).1 (tendsto_nhds_unique
    ((hψ.hasSum_mkQ_fourierMultiplierCLM u).comp Finset.tendsto_Ioc_atBot_prod_atTop) ?_)
  refine (((Submodule.continuous_mkQ _).tendsto v).comp h).congr fun ab ↦ ?_
  exact map_sum (polynomialFunctions E F).mkQ _ _

/-- **The blocks determine a tempered distribution up to a polynomial:** all blocks `ψⱼ(D) u`
vanish exactly when `u` is a polynomial function. -/
theorem forall_fourierMultiplierCLM_eq_zero_iff (hψ : IsHomogeneousDyadicPartition ψ)
    {u : 𝓢'(E, F)} :
    (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u = 0) ↔ u ∈ polynomialFunctions E F := by
  refine ⟨fun h ↦ ?_, hψ.fourierMultiplierCLM_eq_zero_of_mem_polynomialFunctions⟩
  simpa using hψ.sub_mem_polynomialFunctions_of_tendsto_sum (u := u) (v := 0)
    (by simp only [h, Finset.sum_const_zero]; exact tendsto_const_nhds)

end IsHomogeneousDyadicPartition

end TauCeti
