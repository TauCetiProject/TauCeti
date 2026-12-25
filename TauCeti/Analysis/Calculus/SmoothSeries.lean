/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Series of smooth functions

This file adapts Mathlib's `contDiff_tsum` and `iteratedFDeriv_tsum` in three directions: to
bounds on the derivatives that decay geometrically, to summable bounds that only hold near each
point, and to telescoping series whose terms are of growing regularity. It also records that a sum
which is locally a finite sum of functions smooth at a point is smooth there.

## Geometric bounds

If the derivatives of order `m ≤ k` of a sequence of functions `Gⱼ` are bounded by `B m * q ^ j`
with `0 ≤ q < 1`, then `∑ⱼ Gⱼ` is `C^k`, its derivatives through order `k` are the sums of the
derivatives, and its `m`-th derivative is bounded by `B m / (1 - q)`.

* `TauCeti.contDiff_tsum_of_norm_iteratedFDeriv_le_geometric`: the sum is `C^k`.
* `TauCeti.iteratedFDeriv_tsum_of_norm_iteratedFDeriv_le_geometric`: its derivatives through
  order `k` are the sums of the derivatives.
* `TauCeti.norm_iteratedFDeriv_tsum_le_of_geometric`: the bound `B m / (1 - q)` on them.

## Locally summable bounds

Mathlib's `contDiff_tsum` asks for bounds on the derivatives that hold at every point. A series
whose terms are spread over the space, such as a sum of translates, often only has summable
bounds near each point. On a finite-dimensional real space this suffices: multiplying every term
by a bump function equal to `1` near a point gives a series with global summable bounds, which
agrees with the original one near that point.

* `TauCeti.contDiff_tsum_of_locally_summable`: a series of `C^N` functions whose derivatives of
  every order `k ≤ N` have summable bounds on a neighbourhood of each point is `C^N`.
* `TauCeti.iteratedFDeriv_tsum_of_locally_summable`: its derivatives through order `N` are the
  sums of the derivatives.

## Sequences of growing regularity

If the `n`-th function of a sequence is only `C^n`, and the derivatives of order less than `n` of
`f (n + 1) - f n` are bounded by the `n`-th term of a summable sequence, then the telescoping series
converges to a smooth function, although no `f n` needs to be smooth.

* `TauCeti.exists_contDiff_tendsto_of_norm_iteratedFDeriv_sub_le`: the statement for functions
  between normed spaces.
* `TauCeti.exists_contDiff_tendsto_of_norm_iteratedDeriv_sub_le`: the statement for functions of one
  variable.

## Open sets

* `TauCeti.contDiffOn_one_tsum_of_isPreconnected`: a series of functions with continuous
  derivatives on an open preconnected set, summable at one point and with summable bounds on the
  derivatives over the set, is `C¹` there.
* `TauCeti.fderiv_fderiv_tsum_of_isPreconnected`: on an open preconnected set, the second
  derivative of a series of `C²` functions with summable bounds on their first and second
  derivatives over the set is the sum of the second derivatives.

## Locally finite sums

* `Finset.contDiffAt_tsum_of_eventually_eq_zero`: a sum of functions smooth at `x`, all but
  finitely many of which vanish near `x`, is smooth at `x`.
-/

public section

open scoped ContDiff Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [CompleteSpace F] {k : ℕ} {G : ℕ → E → F} {B : ℕ → ℝ} {q : ℝ}

/-- A series of `C^k` functions whose derivatives of order `m ≤ k` are bounded by `B m * q ^ j`,
with `0 ≤ q < 1`, has a `C^k` sum. -/
theorem contDiff_tsum_of_norm_iteratedFDeriv_le_geometric (hG : ∀ j, ContDiff 𝕜 k (G j))
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbd : ∀ m ≤ k, ∀ j x, ‖iteratedFDeriv 𝕜 m (G j) x‖ ≤ B m * q ^ j) :
    ContDiff 𝕜 k (fun x ↦ ∑' j, G j x) :=
  contDiff_tsum hG (fun m _ ↦ (summable_geometric_of_lt_one hq0 hq1).mul_left (B m))
    fun m j x hm ↦ hbd m (by exact_mod_cast hm) j x

/-- For a series of `C^k` functions whose derivatives of order `m ≤ k` are bounded by
`B m * q ^ j`, with `0 ≤ q < 1`, the derivatives of the sum through order `k` are the sums of the
derivatives. -/
theorem iteratedFDeriv_tsum_of_norm_iteratedFDeriv_le_geometric (hG : ∀ j, ContDiff 𝕜 k (G j))
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbd : ∀ m ≤ k, ∀ j x, ‖iteratedFDeriv 𝕜 m (G j) x‖ ≤ B m * q ^ j) {i : ℕ} (hi : i ≤ k) :
    iteratedFDeriv 𝕜 i (fun x ↦ ∑' j, G j x) = fun x ↦ ∑' j, iteratedFDeriv 𝕜 i (G j) x :=
  iteratedFDeriv_tsum hG (fun m _ ↦ (summable_geometric_of_lt_one hq0 hq1).mul_left (B m))
    (fun m j x hm ↦ hbd m (by exact_mod_cast hm) j x) (by exact_mod_cast hi)

/-- For a series of `C^k` functions whose derivatives of order `m ≤ k` are bounded by
`B m * q ^ j`, with `0 ≤ q < 1`, the `i`-th derivative of the sum, `i ≤ k`, is bounded by
`B i / (1 - q)`. -/
theorem norm_iteratedFDeriv_tsum_le_of_geometric (hG : ∀ j, ContDiff 𝕜 k (G j))
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbd : ∀ m ≤ k, ∀ j x, ‖iteratedFDeriv 𝕜 m (G j) x‖ ≤ B m * q ^ j) {i : ℕ} (hi : i ≤ k)
    (x : E) :
    ‖iteratedFDeriv 𝕜 i (fun x ↦ ∑' j, G j x) x‖ ≤ B i * (1 - q)⁻¹ := by
  rw [iteratedFDeriv_tsum_of_norm_iteratedFDeriv_le_geometric hG hq0 hq1 hbd hi]
  exact tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq0 hq1).mul_left (B i))
    fun j ↦ hbd i hi j x

section Locally

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ι → E → F} {N : ℕ∞}

/-- Near each point, a series of smooth functions with locally summable bounds on its derivatives
agrees with a series of smooth functions with globally summable bounds on their derivatives,
term by term near that point. -/
private theorem exists_eventuallyEq_tsum_of_locally_summable (hf : ∀ i, ContDiff ℝ N (f i))
    (h : ∀ x₀, ∃ r > 0, ∀ k : ℕ, (k : ℕ∞) ≤ N → ∃ u : ι → ℝ, Summable u ∧
      ∀ i, ∀ x ∈ Metric.ball x₀ r, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ u i) (x₀ : E) :
    ∃ g : ι → E → F, (∀ i, g i =ᶠ[𝓝 x₀] f i) ∧
      (fun x ↦ ∑' i, g i x) =ᶠ[𝓝 x₀] (fun x ↦ ∑' i, f i x) ∧
      ContDiff ℝ N (fun x ↦ ∑' i, g i x) ∧
      ∀ k : ℕ, (k : ℕ∞) ≤ N →
        iteratedFDeriv ℝ k (fun x ↦ ∑' i, g i x) x₀ = ∑' i, iteratedFDeriv ℝ k (g i) x₀ := by
  obtain ⟨r, hr, hu⟩ := h x₀
  -- Bounds of the orders above `N` are never used; take them to be `0`.
  have hu' (k : ℕ) : ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ x ∈ Metric.ball x₀ r, (k : ℕ∞) ≤ N →
      ‖iteratedFDeriv ℝ k (f i) x‖ ≤ u i := by
    by_cases hk : (k : ℕ∞) ≤ N
    · obtain ⟨u, hus, hu⟩ := hu k hk
      exact ⟨u, hus, fun i x hx _ ↦ hu i x hx⟩
    · exact ⟨0, summable_zero, fun _ _ _ h ↦ absurd h hk⟩
  choose u hus hu using hu'
  -- A bump function equal to `1` on the ball of radius `r / 4` and supported in that of `r / 2`.
  let ρ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hrout : ρ.rOut = r / 2 := rfl
  choose B hB using fun j : ℕ ↦ ((ρ.contDiff (n := ⊤)).continuous_iteratedFDeriv (m := j)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (ρ.hasCompactSupport.iteratedFDeriv j)
  set g : ι → E → F := fun i x ↦ ρ x • f i x
  have hρ1 : ∀ᶠ x in 𝓝 x₀, ρ x = 1 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ (by positivity : 0 < r / 4)) fun x hx ↦
      ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hg : ∀ i, ContDiff ℝ N (g i) := fun i ↦ ρ.contDiff.smul (hf i)
  set v : ℕ → ι → ℝ := fun k i ↦
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B j * u (k - j) i
  have hv : ∀ k : ℕ, Summable (v k) := fun k ↦
    summable_sum fun j _ ↦ (hus (k - j)).mul_left _
  have hgv : ∀ (k : ℕ) (i : ι) (x : E), (k : ℕ∞) ≤ N → ‖iteratedFDeriv ℝ k (g i) x‖ ≤ v k i := by
    intro k i x hk
    refine (norm_iteratedFDeriv_smul_le ρ.contDiff (hf i) x (by exact_mod_cast hk)).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hB j x) (Nat.cast_nonneg _))
        (hu (k - j) i x hx ((Nat.cast_le.2 (k.sub_le j)).trans hk)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hB j x)))
    · have hx' : x ∉ tsupport ρ := by
        rw [ρ.tsupport_eq]
        exact fun h' ↦ hx (Metric.closedBall_subset_ball (by rw [hrout]; linarith) h')
      rw [Function.notMem_support.1 fun h' ↦ hx' (support_iteratedFDeriv_subset j h'), norm_zero,
        mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hB j x)))
        ((norm_nonneg _).trans (hu (k - j) i x₀ (Metric.mem_ball_self hr)
          ((Nat.cast_le.2 (k.sub_le j)).trans hk)))
  refine ⟨g, fun i ↦ ?_, ?_, contDiff_tsum hg (fun k _ ↦ hv k) fun k i x hk ↦ hgv k i x hk,
    fun k hk ↦ iteratedFDeriv_tsum_apply hg (fun k _ ↦ hv k) (fun k i x hk ↦ hgv k i x hk) hk x₀⟩
  · filter_upwards [hρ1] with x hx
    simp [g, hx]
  · filter_upwards [hρ1] with x hx
    simp [g, hx]

/-- **Smoothness of a series with locally summable bounds.** A series of `C^N` functions on a
finite-dimensional real space whose derivatives of every order `k ≤ N` have summable bounds on a
neighbourhood of each point is `C^N`. -/
theorem contDiff_tsum_of_locally_summable (hf : ∀ i, ContDiff ℝ N (f i))
    (h : ∀ x₀, ∃ r > 0, ∀ k : ℕ, (k : ℕ∞) ≤ N → ∃ u : ι → ℝ, Summable u ∧
      ∀ i, ∀ x ∈ Metric.ball x₀ r, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ u i) :
    ContDiff ℝ N (fun x ↦ ∑' i, f i x) :=
  contDiff_iff_contDiffAt.2 fun x₀ ↦ by
    obtain ⟨g, -, hgf, hgs, -⟩ := exists_eventuallyEq_tsum_of_locally_summable hf h x₀
    exact hgs.contDiffAt.congr_of_eventuallyEq hgf.symm

/-- **Derivatives of a series with locally summable bounds.** For a series of `C^N` functions on a
finite-dimensional real space whose derivatives of every order `k ≤ N` have summable bounds on a
neighbourhood of each point, the derivatives of the sum through order `N` are the sums of the
derivatives. -/
theorem iteratedFDeriv_tsum_of_locally_summable (hf : ∀ i, ContDiff ℝ N (f i))
    (h : ∀ x₀, ∃ r > 0, ∀ k : ℕ, (k : ℕ∞) ≤ N → ∃ u : ι → ℝ, Summable u ∧
      ∀ i, ∀ x ∈ Metric.ball x₀ r, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ u i) {k : ℕ}
    (hk : (k : ℕ∞) ≤ N) (x₀ : E) :
    iteratedFDeriv ℝ k (fun x ↦ ∑' i, f i x) x₀ = ∑' i, iteratedFDeriv ℝ k (f i) x₀ := by
  obtain ⟨g, hg, hgf, -, hgk⟩ := exists_eventuallyEq_tsum_of_locally_summable hf h x₀
  rw [← (hgf.iteratedFDeriv ℝ k).eq_of_nhds, hgk k hk]
  exact tsum_congr fun i ↦ ((hg i).iteratedFDeriv ℝ k).eq_of_nhds

end Locally

section GrowingRegularity

open Filter

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [CompleteSpace F] {u : ℕ → ℝ}

/-- If `f n` is `C^n` and the derivatives of `f (n + 1) - f n` of order less than `n` are bounded by
`u n` for a summable sequence `u`, then `f` converges pointwise to a smooth function. -/
theorem exists_contDiff_tendsto_of_norm_iteratedFDeriv_sub_le (hu : Summable u) {f : ℕ → E → F}
    (hf : ∀ n : ℕ, ContDiff 𝕜 n (f n))
    (hd : ∀ n, ∀ m < n, ∀ x, ‖iteratedFDeriv 𝕜 m (fun y ↦ f (n + 1) y - f n y) x‖ ≤ u n) :
    ∃ g : E → F, ContDiff 𝕜 ∞ g ∧ ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  let S (N : ℕ) (x : E) : F := ∑' i, (f (N + i + 1) x - f (N + i) x)
  have hu' (N : ℕ) : Summable fun n ↦ u (N + n) := hu.comp_injective (add_right_injective N)
  have hlim (N : ℕ) (x : E) : Tendsto (fun n ↦ f n x) atTop (𝓝 (f (N + 1) x + S (N + 1) x)) := by
    have hs : Summable fun i ↦ f (N + 1 + i + 1) x - f (N + 1 + i) x :=
      (hu' (N + 1)).of_norm_bounded fun i ↦ by
        simpa only [norm_iteratedFDeriv_zero] using hd (N + 1 + i) 0 (by omega) x
    refine (tendsto_add_atTop_iff_nat (N + 1)).1
      ((hs.hasSum.tendsto_sum_nat.const_add (f (N + 1) x)).congr fun n ↦ ?_)
    have h := Finset.sum_range_sub (fun i ↦ f (N + 1 + i) x) n
    simp only [← add_assoc] at h
    rw [h, add_zero, add_sub_cancel, add_comm (N + 1) n]
  refine ⟨fun x ↦ f 1 x + S 1 x, contDiff_infty.2 fun M ↦ ?_, hlim 0⟩
  -- The limit is also the sum of the tail from `M + 1` on, all of whose terms are `C^M`.
  rw [show (fun x ↦ f 1 x + S 1 x) = fun x ↦ f (M + 1) x + S (M + 1) x from
    funext fun x ↦ tendsto_nhds_unique (hlim 0 x) (hlim M x)]
  have hle {i : ℕ} (h : M ≤ i) : ContDiff 𝕜 M (f i) := (hf i).of_le (by exact_mod_cast h)
  refine (hle (Nat.le_succ M)).add ?_
  exact contDiff_tsum (N := (M : ℕ∞)) (v := fun _ i ↦ u (M + 1 + i))
    (fun i ↦ (hle (by omega)).sub (hle (by omega))) (fun _ _ ↦ hu' (M + 1)) fun k i x hk ↦
      hd (M + 1 + i) k (by have : k ≤ M := by exact_mod_cast hk
                           omega) x

/-- If `f n` is a `C^n` function of one variable and the derivatives of order less than `n` of
`f (n + 1)` and `f n` differ by at most `u n` for a summable sequence `u`, then `f` converges
pointwise to a smooth function. -/
theorem exists_contDiff_tendsto_of_norm_iteratedDeriv_sub_le (hu : Summable u) {f : ℕ → 𝕜 → F}
    (hf : ∀ n : ℕ, ContDiff 𝕜 n (f n))
    (hd : ∀ n, ∀ m < n, ∀ x, ‖iteratedDeriv m (f (n + 1)) x - iteratedDeriv m (f n) x‖ ≤ u n) :
    ∃ g : 𝕜 → F, ContDiff 𝕜 ∞ g ∧ ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  refine exists_contDiff_tendsto_of_norm_iteratedFDeriv_sub_le hu hf fun n m hm x ↦ ?_
  have h {i : ℕ} (hi : m ≤ i) : ContDiffAt 𝕜 m (f i) x :=
    ((hf i).of_le (by exact_mod_cast hi)).contDiffAt
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (congrArg norm (iteratedDeriv_sub (h (by omega)) (h hm.le))).trans_le (hd n m hm x)

end GrowingRegularity

section OpenSet

variable {𝕜 E F α : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [CompleteSpace F] {f : α → E → F} {f' : α → E → E →L[𝕜] F} {u : α → ℝ} {s : Set E} {x₀ : E}

/-- **A series of `C¹` functions on an open set.** Let `s` be an open preconnected set on which
every term `f n` of a series has a continuous derivative `f' n`, bounded on `s` by `u n` with `u`
summable. If the series converges at one point of `s`, its sum is `C¹` on `s`. Unlike
`contDiff_tsum`, neither the terms nor the bounds are asked for outside `s`. -/
theorem contDiffOn_one_tsum_of_isPreconnected (hu : Summable u) (hs : IsOpen s)
    (h's : IsPreconnected s) (hf : ∀ n x, x ∈ s → HasFDerivAt (f n) (f' n x) x)
    (hf'c : ∀ n, ContinuousOn (f' n) s) (hf' : ∀ n x, x ∈ s → ‖f' n x‖ ≤ u n) (hx₀ : x₀ ∈ s)
    (hf0 : Summable fun n ↦ f n x₀) :
    ContDiffOn 𝕜 1 (fun y ↦ ∑' n, f n y) s := fun _ hx ↦
  (contDiffAt_one_iff.2 ⟨fun y ↦ ∑' n, f' n y, s, hs.mem_nhds hx,
    continuousOn_tsum hf'c hu hf', fun _ hy ↦
      hasFDerivAt_tsum_of_isPreconnected hu hs h's hf hf' hx₀ hf0 hy⟩).contDiffWithinAt

/-- **The second derivative of a series on an open set.** Let `s` be an open preconnected set on
which every term `f n` of a series is `C²`, with first and second derivatives bounded on `s` by
`u n` and `v n` for summable `u` and `v`. If the series converges at one point of `s`, then at
every point of `s` the second derivative of its sum is the sum of the second derivatives. Neither
the terms nor the bounds are asked for outside `s`. -/
theorem fderiv_fderiv_tsum_of_isPreconnected {v : α → ℝ} {x : E} (hu : Summable u)
    (hv : Summable v) (hs : IsOpen s) (h's : IsPreconnected s) (hf : ∀ n, ContDiffOn 𝕜 2 (f n) s)
    (hf' : ∀ n x, x ∈ s → ‖fderiv 𝕜 (f n) x‖ ≤ u n)
    (hf'' : ∀ n x, x ∈ s → ‖fderiv 𝕜 (fderiv 𝕜 (f n)) x‖ ≤ v n) (hx₀ : x₀ ∈ s)
    (hf0 : Summable fun n ↦ f n x₀) (hx : x ∈ s) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ ∑' n, f n y) x = ∑' n, fderiv 𝕜 (fderiv 𝕜 (f n)) x := by
  have hd : ∀ n y, y ∈ s → HasFDerivAt (f n) (fderiv 𝕜 (f n) y) y := fun n y hy ↦
    (((hf n).contDiffAt (hs.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
  have hdd : ∀ n y, y ∈ s → HasFDerivAt (fderiv 𝕜 (f n)) (fderiv 𝕜 (fderiv 𝕜 (f n)) y) y :=
    fun n y hy ↦ ((((hf n).contDiffAt (hs.mem_nhds hy)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  -- On `s`, the derivative of the sum is the sum of the derivatives.
  have h1 : fderiv 𝕜 (fun y ↦ ∑' n, f n y) =ᶠ[𝓝 x] fun y ↦ ∑' n, fderiv 𝕜 (f n) y :=
    Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy ↦
      (hasFDerivAt_tsum_of_isPreconnected hu hs h's hd hf' hx₀ hf0 hy).fderiv
  rw [h1.fderiv_eq]
  exact (hasFDerivAt_tsum_of_isPreconnected hv hs h's hdd hf'' hx₀
    (.of_norm_bounded hu fun n ↦ hf' n x₀ hx₀) hx).fderiv

end OpenSet

section Eventually

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞} {g : ι → E → F} {x : E}

/-- A sum of functions which are smooth at `x` is smooth at `x` if, on a neighbourhood of `x`,
all but finitely many of them vanish. This makes locally finite sums of smooth functions, such as
those built from a smooth partition of unity, smooth. -/
theorem _root_.Finset.contDiffAt_tsum_of_eventually_eq_zero (s : Finset ι)
    (hg : ∀ j ∈ s, ContDiffAt 𝕜 n (g j) x) (hs : ∀ᶠ y in 𝓝 x, ∀ j ∉ s, g j y = 0) :
    ContDiffAt 𝕜 n (fun y => ∑' j, g j y) x :=
  (ContDiffAt.sum hg).congr_of_eventuallyEq (hs.mono fun _ hy => tsum_eq_sum hy)

end Eventually

end TauCeti
