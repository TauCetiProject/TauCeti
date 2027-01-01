/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Martingale.Local.Dominated
import TauCeti.Probability.Martingale.Local.InitialMultiplier
import TauCeti.Probability.Martingale.QuadraticSums
import TauCeti.Probability.Process.CountableLevelLocalizer
import TauCeti.Probability.Process.GridIncrement
import TauCeti.Topology.Instances.NNReal.UniformGrid

/-!
# Exponential characterization of the quadratic variation

Let `M` be an adapted real process and `A` an adapted nondecreasing process, both with almost
surely continuous paths. Then `M` and `M ^ 2 - A` are local martingales if and only if the
exponential `exp (α M - α ^ 2 A / 2)` is a local martingale for every real `α`, and also if and only
if this holds with `M - M₀` in place of `M`. In this case `exp (z M - z ^ 2 A / 2)` is a local
martingale for every complex `z` as well. If `A` starts at zero, the condition that `M ^ 2 - A` is a
local martingale says that `A` is the quadratic variation of `M`.

The time index is `ℝ≥0` and the measure is finite. The filtration need not be complete or
right-continuous, and the initial value `M₀` need not be integrable: local martingales are
understood in the sense of `ProbabilityTheory.Locally`, where a process stopped at time zero is
replaced by zero.

The proofs use no stochastic integral. By stopping, `M` and `A` can be taken to be bounded. From
`M` to the exponential, the increment of the exponential over a cell of a fine grid is expanded to
second order. The main terms have conditional expectation zero, and the remainders add up
to at most a constant times the largest increment of `M` and `A` times the sum of the squared
increments of `M` plus a constant. This tends to zero in mean, because the largest increment is
bounded and tends to zero and the square sums of a bounded martingale are bounded in `L²`. In
the other direction, the integrals of the exponential over an event of the past are expanded at
`α = 0`; their coefficients of order one and two are the integrals of `M` and of `(M ^ 2 - A) / 2`.

## Main results

* `MeasureTheory.StronglyAdapted.locally_martingale_cexp`: if `M` and `M ^ 2 - A` are local
  martingales, then `exp (z M - z ^ 2 A / 2)` is a local martingale for every complex `z`.
* `MeasureTheory.StronglyAdapted.setIntegral_cexp_sub_eq`: if `M` is strongly adapted and
  `exp (i M + c t / 2)` is a local martingale for a real number `c`, then the integral of
  `exp (i (M t - M s))` over an event of the past of `s ≤ t` is the measure of the event times
  `exp (-c (t - s) / 2)`. Here the paths need not be continuous.
* `MeasureTheory.StronglyAdapted.locally_martingale_of_frequently_exp`: if
  `exp (α M - α ^ 2 A / 2)` is a local martingale for real numbers `α ≠ 0` arbitrarily close to
  zero, then `M` and `M ^ 2 - A` are local martingales. Here `A` need not be monotone.
* `MeasureTheory.StronglyAdapted.tfae_locally_martingale_exp`: the equivalences, for the
  exponentials of `M` and of `M - M₀` with real parameters, and of `M` with complex parameters.
* `MeasureTheory.StronglyAdapted.locally_martingale_exp`: if `M` and `M ^ 2 - A` are local
  martingales, then `exp (α M - α ^ 2 A / 2)` is a local martingale for every real `α`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3 and §3.5.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, §3.
-/

public section

open Filter ProbabilityTheory Set
open Finset hiding Iic mem_Iic Icc mem_Icc
open scoped NNReal Topology

namespace MeasureTheory.StronglyAdapted

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M A : ℝ≥0 → Ω → ℝ}

/-- The terms of the square of `z m - z ^ 2 a / 2` other than `(z m) ^ 2` are of order three, if `m`
has order one and `a` has order two. -/
private theorem norm_mul_sq_sub_mul_mul_le (z : ℂ) (m a : ℝ) :
    ‖z ^ 4 / 8 * a ^ 2 - z ^ 3 / 2 * (m * a)‖ ≤
      (‖z‖ ^ 3 + ‖z‖ ^ 4) * ((|m| + |a|) * (m ^ 2 + |a|)) := by
  have hS : 0 ≤ |m| + |a| := by positivity
  have h5 : |m| * |a| ≤ (|m| + |a|) * (m ^ 2 + |a|) :=
    mul_le_mul (by linarith [abs_nonneg a]) (by linarith [sq_nonneg m]) (abs_nonneg a) hS
  have h6 : |a| ^ 2 ≤ (|m| + |a|) * (m ^ 2 + |a|) := by
    rw [sq]
    exact mul_le_mul (by linarith [abs_nonneg m]) (by linarith [sq_nonneg m]) (abs_nonneg a) hS
  calc
    _ ≤ ‖z‖ ^ 4 / 8 * |a| ^ 2 + ‖z‖ ^ 3 / 2 * (|m| * |a|) := by
      refine (norm_sub_le _ _).trans_eq ?_
      simp
    _ ≤ ‖z‖ ^ 4 * ((|m| + |a|) * (m ^ 2 + |a|)) +
        ‖z‖ ^ 3 * ((|m| + |a|) * (m ^ 2 + |a|)) := by
      gcongr <;> linarith [pow_nonneg (norm_nonneg z) 4, pow_nonneg (norm_nonneg z) 3]
    _ = _ := by ring

/-- The Taylor expansion of `exp (z m - z ^ 2 a / 2)` in which `m` has order one and `a` has order
two, with a remainder of order three. -/
private theorem exists_norm_cexp_sub_le (z : ℂ) (c : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ m a : ℝ, |m| ≤ c → |a| ≤ c →
      ‖Complex.exp (z * m - z ^ 2 / 2 * a) - 1 - (z * m + z ^ 2 / 2 * (m ^ 2 - a))‖ ≤
        K * ((|m| + |a|) * (m ^ 2 + |a|)) := by
  let L := ‖z‖ + ‖z‖ ^ 2
  have : 0 ≤ L := by positivity
  refine ⟨L ^ 3 * Real.exp (L * (2 * |c|)) * (2 + 2 * |c|) + ‖z‖ ^ 3 + ‖z‖ ^ 4, by positivity,
    fun m a hm ha ↦ ?_⟩
  replace hm := hm.trans (le_abs_self c)
  replace ha := ha.trans (le_abs_self c)
  set x : ℂ := z * m - z ^ 2 / 2 * a with hx
  have : 0 ≤ |m| + |a| := by positivity
  have : 0 ≤ m ^ 2 + |a| := by positivity
  have hxS : ‖x‖ ≤ L * (|m| + |a|) := by
    calc
      ‖x‖ ≤ ‖z‖ * |m| + ‖z‖ ^ 2 / 2 * |a| := by
        refine (norm_sub_le _ _).trans_eq ?_
        simp
      _ ≤ _ := by
        have h1 : 0 ≤ ‖z‖ * |a| := by positivity
        have h2 : 0 ≤ ‖z‖ ^ 2 * |m| := by positivity
        have h3 : 0 ≤ ‖z‖ ^ 2 * |a| := by positivity
        simp only [L]
        linarith
  have hexp : ‖Complex.exp x - (1 + x + x ^ 2 / 2)‖ ≤ ‖x‖ ^ 3 * Real.exp ‖x‖ := by
    simpa [sum_range_succ, Nat.factorial] using Complex.norm_exp_sub_sum_le_norm_mul_exp x 3
  have hSS : (|m| + |a|) ^ 2 ≤ (2 + 2 * |c|) * (m ^ 2 + |a|) := by
    nlinarith [sq_nonneg (|m| - |a|), sq_abs m, mul_le_mul_of_nonneg_right ha (abs_nonneg a),
      mul_nonneg (abs_nonneg c) (sq_nonneg m), abs_nonneg a]
  have h3 : ‖x‖ ^ 3 * Real.exp ‖x‖ ≤
      L ^ 3 * Real.exp (L * (2 * |c|)) * (2 + 2 * |c|) * ((|m| + |a|) * (m ^ 2 + |a|)) := by
    calc
      _ ≤ (L * (|m| + |a|)) ^ 3 * Real.exp (L * (2 * |c|)) := by
        gcongr
        exact hxS.trans (by gcongr; linarith)
      _ = L ^ 3 * Real.exp (L * (2 * |c|)) * ((|m| + |a|) * (|m| + |a|) ^ 2) := by ring
      _ ≤ L ^ 3 * Real.exp (L * (2 * |c|)) *
          ((|m| + |a|) * ((2 + 2 * |c|) * (m ^ 2 + |a|))) := by gcongr
      _ = _ := by ring
  have hid : Complex.exp x - 1 - (z * m + z ^ 2 / 2 * (m ^ 2 - a)) =
      (Complex.exp x - (1 + x + x ^ 2 / 2)) + (z ^ 4 / 8 * a ^ 2 - z ^ 3 / 2 * (m * a)) := by
    rw [hx]
    ring
  rw [hid]
  exact (norm_add_le _ _).trans
    ((add_le_add (hexp.trans h3) (norm_mul_sq_sub_mul_mul_le z m a)).trans_eq (by ring))

/-- The compensated exponential of numbers bounded by `C` is bounded. -/
private theorem norm_cexp_le (z : ℂ) {C m a : ℝ} (hm : |m| ≤ C) (ha : |a| ≤ C) :
    ‖Complex.exp (z * m - z ^ 2 / 2 * a)‖ ≤ Real.exp (‖z‖ * C + ‖z‖ ^ 2 / 2 * C) := by
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((norm_sub_le _ _).trans ?_))
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_ofNat]
  gcongr

/-- For numbers bounded by `C`, a bound of `m ^ 2 - a`. -/
private theorem abs_sq_sub_le {C m a : ℝ} (hm : |m| ≤ C) (ha : |a| ≤ C) :
    |m ^ 2 - a| ≤ C ^ 2 + C :=
  (abs_sub _ _).trans (by rw [abs_pow]; gcongr)

/-- The exponentials `E j = exp (z x j - z ^ 2 a j / 2)` along two bounded sequences, compared with
the sum of the second order expansions of their increments. The sequence `a` is nondecreasing, and
`w` bounds the increments of both sequences. -/
private theorem exists_norm_cexp_sub_sum_le (z : ℂ) (C : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (x a : ℕ → ℝ) (n : ℕ) (w : ℝ), (∀ j, |x j| ≤ C) → (∀ j, |a j| ≤ C) →
      Monotone a → 0 ≤ w → (∀ j < n, |x (j + 1) - x j| ≤ w ∧ |a (j + 1) - a j| ≤ w) →
      ‖Complex.exp (z * x n - z ^ 2 / 2 * a n) - Complex.exp (z * x 0 - z ^ 2 / 2 * a 0) -
        ∑ j ∈ range n, Complex.exp (z * x j - z ^ 2 / 2 * a j) *
          (z * (x (j + 1) - x j : ℝ) + z ^ 2 / 2 *
            (((x (j + 1) - x j) ^ 2 : ℝ) - (a (j + 1) - a j : ℝ)))‖ ≤
        K * (w * (∑ j ∈ range n, (x (j + 1) - x j) ^ 2 + 2 * C)) := by
  obtain ⟨K, hK, hrem⟩ := exists_norm_cexp_sub_le z (2 * C)
  let D := Real.exp (‖z‖ * C + ‖z‖ ^ 2 / 2 * C)
  refine ⟨2 * (D * K), by positivity, fun x a n w hx ha ham hw hxa ↦ ?_⟩
  let E (j : ℕ) : ℂ := Complex.exp (z * x j - z ^ 2 / 2 * a j)
  have hE (j : ℕ) : ‖E j‖ ≤ D := norm_cexp_le z (hx j) (ha j)
  have hΔ (f : ℕ → ℝ) (hf : ∀ j, |f j| ≤ C) (j : ℕ) : |f (j + 1) - f j| ≤ 2 * C :=
    (abs_sub _ _).trans (by linarith [hf (j + 1), hf j])
  -- each increment is the exponential of the increments minus one, up to the factor `E j`
  have hcell (j : ℕ) (hj : j ∈ range n) :
      ‖E (j + 1) - E j - E j * (z * (x (j + 1) - x j : ℝ) + z ^ 2 / 2 *
        (((x (j + 1) - x j) ^ 2 : ℝ) - (a (j + 1) - a j : ℝ)))‖ ≤
      2 * (D * K) * (w * ((x (j + 1) - x j) ^ 2 + (a (j + 1) - a j))) := by
    have hstep : E (j + 1) = E j * Complex.exp (z * (x (j + 1) - x j : ℝ) -
        z ^ 2 / 2 * (a (j + 1) - a j : ℝ)) := by
      simp only [E]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hda : 0 ≤ a (j + 1) - a j := sub_nonneg.2 (ham j.le_succ)
    obtain ⟨h1, h2⟩ := hxa j (mem_range.1 hj)
    have hr := hrem _ _ (hΔ x hx j) (hΔ a ha j)
    rw [abs_of_nonneg hda] at h2 hr
    rw [hstep, Complex.ofReal_pow, ← mul_sub_one, ← mul_sub, norm_mul]
    calc
      _ ≤ D * (K * ((w + w) * ((x (j + 1) - x j) ^ 2 + (a (j + 1) - a j)))) := by
        gcongr
        · exact hE j
        · exact hr.trans (by gcongr)
      _ = _ := by ring
  have htel := sum_range_sub E n
  -- the claim in terms of `E`
  change ‖E n - E 0 - ∑ j ∈ range n, E j * _‖ ≤ _
  rw [← htel, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ hcell).trans ?_
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_range_sub a]
  gcongr
  linarith [abs_le.1 (ha n), abs_le.1 (ha 0)]

section Bounded

variable [IsFiniteMeasure P] {C : ℝ}

/-- Let `M` and `M ^ 2 - A` be martingales, with `M s` bounded. The second order expansion of the
exponential over a cell `[s, t]`, multiplied by a bounded height known at time `s`, is integrable
and has integral zero over every event of the past of `s`. -/
private theorem setIntegral_mul_expansion_eq_zero (hM : Martingale M 𝓕 P)
    (hN : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝓕 P) (z : ℂ) {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℂ} {D : ℝ} (hξ : StronglyMeasurable[𝓕 s] ξ) (hD : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ D)
    (hMb : ∀ᵐ ω ∂P, |M s ω| ≤ C) {S : Set Ω} (hS : MeasurableSet[𝓕 s] S) :
    Integrable (fun ω ↦ ξ ω * (z * (M t ω - M s ω : ℝ) +
      z ^ 2 / 2 * (((M t ω - M s ω) ^ 2 : ℝ) - (A t ω - A s ω : ℝ)))) P ∧
    ∫ ω in S, ξ ω * (z * (M t ω - M s ω : ℝ) +
      z ^ 2 / 2 * (((M t ω - M s ω) ^ 2 : ℝ) - (A t ω - A s ω : ℝ))) ∂P = 0 := by
  let B : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip
  -- a bounded height against an increment of a martingale
  have key {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X 𝓕 P) {η : Ω → ℂ} {c : ℝ}
      (hη : StronglyMeasurable[𝓕 s] η) (hc : ∀ᵐ ω ∂P, ‖η ω‖ ≤ c) :
      Integrable (fun ω ↦ η ω * (X t ω - X s ω : ℝ)) P ∧
        ∫ ω in S, η ω * (X t ω - X s ω : ℝ) ∂P = 0 := by
    have hB (y : ℂ) (r : ℝ) : B y r = y * r := by simp [B, mul_comm]
    simp only [← hB]
    refine ⟨B.integrable_of_bilin_of_bdd_left c (hη.mono (𝓕.le s)).aestronglyMeasurable hc
      ((hX.integrable t).sub (hX.integrable s)), ?_⟩
    rw [← integral_indicator (𝓕.le s _ hS), ← hX.integral_bilin_sub_eq_zero B hst
      (hη.indicator hS).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ S <;> simp [hω]
  have hMs := Complex.continuous_ofReal.comp_stronglyMeasurable (hM.stronglyMeasurable s)
  have h1 := key hM (c := D * (‖z‖ + ‖z‖ ^ 2 * C))
    (hξ.mul (stronglyMeasurable_const.sub ((stronglyMeasurable_const (b := z ^ 2)).mul hMs)))
    (η := fun ω ↦ ξ ω * (z - z ^ 2 * M s ω)) <| by
      filter_upwards [hD, hMb] with ω h1 h2
      rw [norm_mul]
      refine mul_le_mul h1 ((norm_sub_le _ _).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans h1)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      gcongr
  have h2 := key hN (hξ.mul (stronglyMeasurable_const (b := z ^ 2 / 2))) (c := D * ‖z ^ 2 / 2‖)
    (η := fun ω ↦ ξ ω * (z ^ 2 / 2)) <| by
      filter_upwards [hD] with ω h1
      rw [norm_mul]
      gcongr
  have he : (fun ω ↦ ξ ω * (z * (M t ω - M s ω : ℝ) +
      z ^ 2 / 2 * (((M t ω - M s ω) ^ 2 : ℝ) - (A t ω - A s ω : ℝ)))) =
      fun ω ↦ ξ ω * (z - z ^ 2 * M s ω) * (M t ω - M s ω : ℝ) +
        ξ ω * (z ^ 2 / 2) * (M t ω ^ 2 - A t ω - (M s ω ^ 2 - A s ω) : ℝ) := by
    ext ω
    push_cast
    ring
  rw [he]
  exact ⟨h1.1.add h2.1, by
    rw [integral_add h1.1.integrableOn h2.1.integrableOn, h1.2, h2.2, add_zero]⟩

/-- Let `M` be a bounded continuous martingale and `A` a bounded continuous process. Along uniform
grids `u k` of `[s, t]` there are bounds `w k` of the increments of `M` and `A` such that the
product of `w k` with the sum of the squared increments of `M` plus `2 * C` tends to zero in
mean. -/
private theorem exists_tendsto_integral_mul_sum_sq (hM : Martingale M 𝓕 P)
    (hA : StronglyAdapted 𝓕 A) (hMb : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ C)
    (hAb : ∀ᵐ ω ∂P, ∀ t, |A t ω| ≤ C) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ (M t ω, A t ω))
    {s t : ℝ≥0} {u : ℕ → ℕ → ℝ≥0} (hu : ∀ k, Monotone (u k)) (hu0 : ∀ k, u k 0 = s)
    (hu1 : ∀ k, u k (k + 1) = t)
    (hum : ∀ k j, dist (u k (j + 1)) (u k j) ≤ ((t - s : ℝ≥0) : ℝ) / (k + 1 : ℕ)) :
    ∃ w : ℕ → Ω → ℝ, (∀ k ω, 0 ≤ w k ω) ∧
      (∀ k ω, ∀ j < k + 1, |M (u k (j + 1)) ω - M (u k j) ω| ≤ w k ω ∧
        |A (u k (j + 1)) ω - A (u k j) ω| ≤ w k ω) ∧
      (∀ k, Integrable (fun ω ↦ w k ω *
        (∑ j ∈ range (k + 1), (M (u k (j + 1)) ω - M (u k j) ω) ^ 2 + 2 * C)) P) ∧
      Tendsto (fun k ↦ ∫ ω, w k ω *
        (∑ j ∈ range (k + 1), (M (u k (j + 1)) ω - M (u k j) ω) ^ 2 + 2 * C) ∂P) atTop (𝓝 0) := by
  let X (r : ℝ≥0) (ω : Ω) : ℝ × ℝ := (M r ω, A r ω)
  have hXm (r : ℝ≥0) : AEStronglyMeasurable (X r) P :=
    (((hM.stronglyMeasurable r).prodMk (hA r)).mono (𝓕.le r)).aestronglyMeasurable
  have hXb : ∀ᵐ ω ∂P, ∀ r, ‖X r ω‖ ≤ C := by
    filter_upwards [hMb, hAb] with ω h1 h2 r using norm_prod_le_iff.2 ⟨h1 r, h2 r⟩
  have hXL (r : ℝ≥0) : MemLp (X r) 2 P := .of_bound (hXm r) C (hXb.mono fun ω h ↦ h r)
  have hmem (k i : ℕ) (hi : i ≤ k + 1) : u k i ∈ Icc s t :=
    ⟨(hu0 k).symm.trans_le (hu k i.zero_le), (hu k hi).trans_eq (hu1 k)⟩
  -- the largest norm of the increments of the pair `(M, A)`
  let w (k : ℕ) (ω : Ω) : ℝ := ‖fun i : Fin (k + 1) ↦ X (u k (i + 1)) ω - X (u k i) ω‖
  have hwL (k : ℕ) : MemLp (w k) 2 P := (memLp_pi_iff.2 fun _ ↦ (hXL _).sub (hXL _)).norm
  have hw2 : Tendsto (fun k ↦ ∫ ω, w k ω ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_integral_norm_sub_pow_of_dist_le (K := Icc s t) (fun r _ ↦ hXm r)
      (hc.mono fun ω h ↦ isCompact_Icc.uniformContinuousOn_of_continuous h.continuousOn)
      two_ne_zero (memLp_const C) (hXb.mono fun ω h r _ ↦ h r)
      (.of_forall fun k i ↦ hmem k i i.isLt.le) (.of_forall fun k i ↦ hmem k (i + 1) i.isLt)
      (.of_forall fun k i ↦ hum k i)
      ((tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1))
  have hinc (k : ℕ) : ∀ᵐ ω ∂P, |M (u k (k + 1)) ω - M (u k 0) ω| ≤ 2 * C :=
    hMb.mono fun ω h ↦ (abs_sub _ _).trans (by linarith [h (u k (k + 1)), h (u k 0)])
  have hi1 (k : ℕ) : Integrable (fun ω ↦ w k ω *
      ∑ j ∈ range (k + 1), (M (u k (j + 1)) ω - M (u k j) ω) ^ 2) P := (hwL k).integrable_mul <|
    (hM.memLp_sum_sq_sub (p := ⊤) ((hu k).monotoneOn _) le_top (memLp_top_of_bound
      ((hM.integrable _).sub (hM.integrable _)).aestronglyMeasurable _ (hinc k))).mono_exponent
        (q := ⊤) (p := 2) le_top
  have hi2 (k : ℕ) := ((hwL k).integrable one_le_two).mul_const (2 * C)
  have h1 := hM.tendsto_integral_mul_sum_sq_sub (n := (· + 1))
    (.of_forall fun k ↦ (hu k).monotoneOn _) (.of_forall hinc) (.of_forall hwL) hw2
  have h2 := TauCeti.tendsto_integral_mul_of_integral_sq_le (g := fun _ _ ↦ 2 * C)
    (.of_forall hwL) (.of_forall fun _ ↦ memLp_const _) hw2 (.of_forall fun _ ↦ le_rfl)
  refine ⟨w, fun _ _ ↦ norm_nonneg _, fun k ω j hj ↦ ?_,
    fun k ↦ by simpa only [mul_add] using (hi1 k).fun_add (hi2 k), ?_⟩
  · simpa only [w, X, Prod.mk_sub_mk, norm_prod_le_iff, Real.norm_eq_abs] using
      norm_le_pi_norm (fun i : Fin (k + 1) ↦ X (u k (i + 1)) ω - X (u k i) ω) ⟨j, hj⟩
  simpa only [mul_add, integral_add (hi1 _) (hi2 _), add_zero] using h1.add h2

omit [IsFiniteMeasure P] in
/-- The compensated exponential of bounded adapted processes is adapted and bounded. -/
private theorem stronglyAdapted_cexp_and_bound (hM : StronglyAdapted 𝓕 M)
    (hA : StronglyAdapted 𝓕 A) (hMb : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ C)
    (hAb : ∀ᵐ ω ∂P, ∀ t, |A t ω| ≤ C) (z : ℂ) :
    StronglyAdapted 𝓕 (fun t ω ↦ Complex.exp (z * M t ω - z ^ 2 / 2 * A t ω)) ∧
      ∃ D, ∀ᵐ ω ∂P, ∀ t, ‖Complex.exp (z * M t ω - z ^ 2 / 2 * A t ω)‖ ≤ D := by
  refine ⟨fun t ↦ Complex.continuous_exp.comp_stronglyMeasurable <|
    (stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable (hM t))).sub
    (stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable (hA t))),
    Real.exp (‖z‖ * C + ‖z‖ ^ 2 / 2 * C), ?_⟩
  filter_upwards [hMb, hAb] with ω h1 h2 t
  exact norm_cexp_le z (h1 t) (h2 t)

/-- The exponential of a bounded continuous martingale `M`, compensated by a bounded continuous
nondecreasing `A` such that `M ^ 2 - A` is a martingale, is a martingale. -/
private theorem martingale_cexp_of_bounded (hC : 0 ≤ C) (hM : Martingale M 𝓕 P)
    (hN : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝓕 P)
    (hMb : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ C) (hAb : ∀ᵐ ω ∂P, ∀ t, |A t ω| ≤ C)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ (M t ω, A t ω)) (hAm : ∀ᵐ ω ∂P, Monotone (A · ω)) (z : ℂ) :
    Martingale (fun t ω ↦ Complex.exp (z * M t ω - z ^ 2 / 2 * A t ω)) 𝓕 P := by
  have hAa : StronglyAdapted 𝓕 A := fun t ↦ by
    simpa [Pi.sub_def] using ((hM.stronglyMeasurable t).pow 2).sub (hN.stronglyMeasurable t)
  obtain ⟨hZa, D, hZb⟩ := stronglyAdapted_cexp_and_bound hM.stronglyAdapted hAa hMb hAb z
  set Z : ℝ≥0 → Ω → ℂ := fun t ω ↦ Complex.exp (z * M t ω - z ^ 2 / 2 * A t ω)
  have hZi (t : ℝ≥0) : Integrable (Z t) P :=
    .of_bound ((hZa t).mono (𝓕.le t)).aestronglyMeasurable D (hZb.mono fun _ h ↦ h t)
  refine (hZa.martingale_iff_setIntegral_eq hZi).2 fun s t hst S hS ↦ ?_
  obtain ⟨K, hK, hrem⟩ := exists_norm_cexp_sub_sum_le z C
  choose u hu hu0 hu1 hum using fun k : ℕ ↦
    NNReal.exists_monotone_grid s t hst (k + 1) k.succ_pos
  have hsu (k j : ℕ) : s ≤ u k j := (hu0 k).symm.trans_le (hu k j.zero_le)
  obtain ⟨w, hw0, hw, hint, hlim⟩ :=
    exists_tendsto_integral_mul_sum_sq hM hAa hMb hAb hc hu hu0 hu1 hum
  -- the difference of the two integrals does not see the martingale terms of the expansion
  have hle (k : ℕ) : ‖∫ ω in S, Z t ω ∂P - ∫ ω in S, Z s ω ∂P‖ ≤ K * ∫ ω,
      w k ω * (∑ j ∈ range (k + 1), (M (u k (j + 1)) ω - M (u k j) ω) ^ 2 + 2 * C) ∂P := by
    have hj (j : ℕ) := setIntegral_mul_expansion_eq_zero hM hN z (hu k j.le_succ) (hZa (u k j))
      (hZb.mono fun ω h ↦ h (u k j)) (hMb.mono fun ω h ↦ h (u k j)) (𝓕.mono (hsu k j) _ hS)
    have hsum := integral_finsetSum (μ := P.restrict S) (range (k + 1))
      fun j _ ↦ (hj j).1.integrableOn
    rw [sum_eq_zero fun j _ ↦ (hj j).2] at hsum
    have hI := integrable_finsetSum (range (k + 1)) fun j _ ↦ (hj j).1
    rw [← integral_sub (hZi t).integrableOn (hZi s).integrableOn, ← sub_zero (∫ ω in S, _ ∂P),
      ← hsum, ← integral_sub (f := fun ω ↦ Z t ω - Z s ω) ((hZi t).sub (hZi s)).integrableOn
        hI.integrableOn,
      ← integral_const_mul]
    refine (norm_integral_le_of_norm_le ((hint k).const_mul K).integrableOn ?_).trans
      (setIntegral_le_integral ((hint k).const_mul K) ?_)
    · refine ae_restrict_of_ae ?_
      filter_upwards [hMb, hAb, hAm] with ω h1 h2 h3
      have h := hrem (fun j ↦ M (u k j) ω) (fun j ↦ A (u k j) ω) (k + 1) _ (fun j ↦ h1 _)
        (fun j ↦ h2 _) (h3.comp (hu k)) (hw0 k ω) (hw k ω)
      simpa only [hu0, hu1] using h
    · exact .of_forall fun ω ↦ mul_nonneg hK <| mul_nonneg
        (hw0 k ω) (add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  have h0 := ge_of_tendsto' (hlim.const_mul K) hle
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
  exact h0.symm

/-- If `|a₁ α + a₂ α² / 2| ≤ K |α|³` for real numbers `α ≠ 0` arbitrarily close to zero, then `a₁`
and `a₂` vanish. -/
private theorem eq_zero_of_frequently_abs_add_le {a₁ a₂ K : ℝ}
    (h : ∃ᶠ α in 𝓝[≠] (0 : ℝ), |α * a₁ + α ^ 2 / 2 * a₂| ≤ K * |α| ^ 3) : a₁ = 0 ∧ a₂ = 0 := by
  have := frequently_iff_neBot.1 h
  -- the coefficients of a polynomial of degree two which is `O(α³)`
  have hb := TauCeti.eq_zero_of_isBigO_sum_pow_smul (𝕜 := ℝ) (inf_le_left (a := 𝓝[≠] (0 : ℝ))
    (b := 𝓟 {α | |α * a₁ + α ^ 2 / 2 * a₂| ≤ K * |α| ^ 3})) (m := 3)
    (b := fun k ↦ if k = 1 then a₁ else if k = 2 then a₂ / 2 else 0) <| by
      refine .of_bound K ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with α hα
      rw [norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
      convert hα using 2
      simp only [sum_range_succ, range_zero, sum_empty, smul_eq_mul]
      norm_num
      ring
  exact ⟨by simpa using hb 1 (by norm_num), by simpa using hb 2 (by norm_num)⟩

/-- The second order expansion in `α` of `exp (α m - α ^ 2 a / 2)` for bounded `m` and `a`. -/
private theorem exists_abs_exp_sub_le (C : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ α m a : ℝ, |α| ≤ 1 → |m| ≤ C → |a| ≤ C →
      |Real.exp (α * m - α ^ 2 / 2 * a) - 1 - (α * m + α ^ 2 / 2 * (m ^ 2 - a))| ≤
        K * |α| ^ 3 := by
  obtain ⟨K, hK, h⟩ := exists_norm_cexp_sub_le 1 C
  refine ⟨K * ((2 * |C|) * (C ^ 2 + |C|)), by positivity, fun α m a hα hm ha ↦ ?_⟩
  have hC : 0 ≤ C := (abs_nonneg m).trans hm
  have hα2 : |α ^ 2 * a| ≤ |α| * C := by
    rw [abs_mul, abs_pow, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg a) hα).trans ha)
      (abs_nonneg α)
  have hαm : |α * m| ≤ |α| * C := by rw [abs_mul]; gcongr
  have h1 := h (α * m) (α ^ 2 * a) (hαm.trans (mul_le_of_le_one_left hC hα))
    (hα2.trans (mul_le_of_le_one_left hC hα))
  have he : Complex.exp (1 * (α * m : ℝ) - 1 ^ 2 / 2 * (α ^ 2 * a : ℝ)) - 1 -
      (1 * (α * m : ℝ) + 1 ^ 2 / 2 * ((α * m : ℝ) ^ 2 - (α ^ 2 * a : ℝ))) =
      (Real.exp (α * m - α ^ 2 / 2 * a) - 1 - (α * m + α ^ 2 / 2 * (m ^ 2 - a)) : ℝ) := by
    push_cast
    congr 2 <;> ring_nf
  rw [he, Complex.norm_real, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [mul_assoc K]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [abs_of_nonneg hC]
  calc
    _ ≤ (|α| * C + |α| * C) * (|α| ^ 2 * C ^ 2 + |α| ^ 2 * C) := by
      gcongr
      · rw [mul_pow, ← sq_abs α, ← sq_abs m]
        gcongr
      · rw [abs_mul, abs_pow]
        gcongr
    _ = _ := by ring

/-- If the exponentials of bounded adapted processes `M` and `A` are martingales for real `α ≠ 0`
arbitrarily close to zero, then `M` and `M ^ 2 - A` are martingales. -/
private theorem martingale_of_frequently_exp_of_bounded (hM : StronglyAdapted 𝓕 M)
    (hA : StronglyAdapted 𝓕 A) (hMb : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ C) (hAb : ∀ᵐ ω ∂P, ∀ t, |A t ω| ≤ C)
    (h : ∃ᶠ α in 𝓝[≠] (0 : ℝ),
      Martingale (fun t ω ↦ Real.exp (α * M t ω - α ^ 2 / 2 * A t ω)) 𝓕 P) :
    Martingale M 𝓕 P ∧ Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝓕 P := by
  have hN : StronglyAdapted 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) := fun t ↦ ((hM t).pow 2).sub (hA t)
  have hMi (t : ℝ≥0) : Integrable (M t) P :=
    .of_bound ((hM t).mono (𝓕.le t)).aestronglyMeasurable C (hMb.mono fun _ h ↦ h t)
  have hNi (t : ℝ≥0) : Integrable (fun ω ↦ M t ω ^ 2 - A t ω) P := by
    refine .of_bound ((hN t).mono (𝓕.le t)).aestronglyMeasurable (C ^ 2 + C) ?_
    filter_upwards [hMb, hAb] with ω h1 h2
    exact abs_sq_sub_le (h1 t) (h2 t)
  obtain ⟨K, -, hrem⟩ := exists_abs_exp_sub_le C
  have hsmall : ∀ᶠ α in 𝓝[≠] (0 : ℝ), |α| ≤ 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with α hα
    simpa using hα
  have key {s t : ℝ≥0} (hst : s ≤ t) {S : Set Ω} (hS : MeasurableSet[𝓕 s] S) :
      ∫ ω in S, M t ω ∂P - ∫ ω in S, M s ω ∂P = 0 ∧
      ∫ ω in S, (M t ω ^ 2 - A t ω) ∂P - ∫ ω in S, (M s ω ^ 2 - A s ω) ∂P = 0 := by
    refine eq_zero_of_frequently_abs_add_le (K := 2 * (K * P.real S))
      ((h.and_eventually hsmall).mono fun α ⟨hE, hα⟩ ↦ ?_)
    -- at each time, the expansion integrated over `S`
    have hexp (r : ℝ≥0) :
        |∫ ω in S, Real.exp (α * M r ω - α ^ 2 / 2 * A r ω) ∂P - P.real S -
          (α * ∫ ω in S, M r ω ∂P + α ^ 2 / 2 * ∫ ω in S, (M r ω ^ 2 - A r ω) ∂P)| ≤
        K * |α| ^ 3 * P.real S := by
      have h0 := (hE.integrable r).integrableOn (s := S)
      have h1 := ((hMi r).const_mul α).integrableOn (s := S)
      have h2 := ((hNi r).const_mul (α ^ 2 / 2)).integrableOn (s := S)
      have h3 : IntegrableOn (fun _ ↦ (1 : ℝ)) S P := (integrable_const _).integrableOn
      have h4 := norm_setIntegral_le_of_norm_le_const_ae (μ := P) (s := S)
        (f := fun ω ↦ Real.exp (α * M r ω - α ^ 2 / 2 * A r ω) - 1 -
          (α * M r ω + α ^ 2 / 2 * (M r ω ^ 2 - A r ω))) (measure_lt_top P S)
        (ae_restrict_of_ae (hMb.mp (hAb.mono fun ω h2 h1 ↦ hrem α _ _ hα (h1 r) (h2 r))))
      rw [integral_sub (f := fun ω ↦ Real.exp (α * M r ω - α ^ 2 / 2 * A r ω) - 1)
        (g := fun ω ↦ α * M r ω + α ^ 2 / 2 * (M r ω ^ 2 - A r ω)) (h0.sub h3)
        (Integrable.add h1 h2), integral_sub h0 h3, integral_add h1 h2] at h4
      simpa only [integral_const_mul, setIntegral_one_eq_measureReal, Real.norm_eq_abs] using h4
    have hs := hexp s
    have ht := hexp t
    rw [← hE.setIntegral_eq hst hS] at ht
    rw [abs_le] at hs ht ⊢
    constructor <;> linarith
  exact ⟨(hM.martingale_iff_setIntegral_eq hMi).2 fun s t hst S hS ↦
      (sub_eq_zero.1 (key hst hS).1).symm,
    (hN.martingale_iff_setIntegral_eq hNi).2 fun s t hst S hS ↦
      (sub_eq_zero.1 (key hst hS).2).symm⟩

end Bounded

section Localization

variable [IsFiniteMeasure P]

/-- **Exponential local martingales.** Let `M` and `A` be adapted, almost surely continuous
processes, with `A` almost surely nondecreasing. If `M` and `M ^ 2 - A` are local martingales, then
`exp (z M - z ^ 2 A / 2)` is a local martingale for every complex `z`. -/
theorem locally_martingale_cexp (hM : StronglyAdapted 𝓕 M) (hA : StronglyAdapted 𝓕 A)
    (hMc : ∀ᵐ ω ∂P, Continuous (M · ω)) (hAc : ∀ᵐ ω ∂P, Continuous (A · ω))
    (hAm : ∀ᵐ ω ∂P, Monotone (A · ω)) (hMl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hNl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P) (z : ℂ) :
    Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
      (fun t ω ↦ Complex.exp (z * M t ω - z ^ 2 / 2 * A t ω)) P := by
  obtain ⟨ρ, hρ, hcount, hb⟩ :=
    hM.exists_isLocalizingSequence_countable_range_norm_stopIndicator_le₂ (P := P) hA hMc hAc
      (.of_forall fun _ _ _ hst ↦ (not_covBy_of_denselyOrdered hst).elim)
      (.of_forall fun _ _ _ hst ↦ (not_covBy_of_denselyOrdered hst).elim)
  refine locally_iff_stopIndicator.2 ⟨ρ, hρ, fun n ↦ ?_⟩
  have hτ := hρ.isStoppingTime n
  have hMa := hM.stopIndicator_of_countable_range hτ (hcount n)
  have hAa := hA.stopIndicator_of_countable_range hτ (hcount n)
  have hMb : ∀ᵐ ω ∂P, ∀ t, |stopIndicator (ρ n) M t ω| ≤ 2 * (n : ℝ) + 1 :=
    hb.mono fun ω h t ↦ (h n t).1
  have hAb : ∀ᵐ ω ∂P, ∀ t, |stopIndicator (ρ n) A t ω| ≤ 2 * (n : ℝ) + 1 :=
    hb.mono fun ω h t ↦ (h n t).2
  -- the bounded stages of `M` and `M ^ 2 - A` are martingales
  have hMn := hMa.martingale_of_locally_martingale_of_bounded
    (hMl.martingale_stopIndicator_of_countable_range hτ (hcount n))
    fun t ↦ ⟨_, hMb.mono fun ω h s _ ↦ h s⟩
  have hNs := stopIndicator_comp₂ (ρ n) M A (fun x a : ℝ ↦ x ^ 2 - a) (by simp)
  have hNn := StronglyAdapted.martingale_of_locally_martingale_of_bounded
    (fun t ↦ ((hMa t).pow 2).sub (hAa t))
    (hNs ▸ hNl.martingale_stopIndicator_of_countable_range hτ (hcount n))
    fun t ↦ ⟨(2 * (n : ℝ) + 1) ^ 2 + (2 * (n : ℝ) + 1), by
      filter_upwards [hMb, hAb] with ω h1 h2 s _
      exact abs_sq_sub_le (h1 s) (h2 s)⟩
  have hcont {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ᵐ ω ∂P, Continuous (Y · ω)) :
      ∀ᵐ ω ∂P, Continuous (stopIndicator (ρ n) Y · ω) :=
    isStable_iff_stopIndicator.1 (𝓕.isStable_ae_continuous P) Y hY _ hτ
  have h := martingale_cexp_of_bounded (by positivity) hMn hNn hMb hAb
    ((hcont hMc).mp ((hcont hAc).mono fun ω h2 h1 ↦ h1.prodMk h2))
    (hAm.mono fun ω h ↦ h.stopIndicator) z
  refine (martingale_stopIndicator_comp_iff (X := fun t ω ↦ (M t ω, A t ω))
    (fun x : ℝ × ℝ ↦ Complex.exp (z * x.1 - z ^ 2 / 2 * x.2)) (hτ ⊥)).2 ?_
  rwa [stopIndicator_comp₂ (ρ n) M A Prod.mk rfl]

/-- Let `M` be a strongly adapted real process and `c` a real number. If `exp (i M + c t / 2)` is a
local martingale, then the integral of `exp (i (M t - M s))` over an event of the past of `s ≤ t` is
the measure of the event times `exp (-c (t - s) / 2)`. No regularity of the paths is assumed. -/
theorem setIntegral_cexp_sub_eq (hM : StronglyAdapted 𝓕 M) {c : ℝ}
    (h : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
      (fun t ω ↦ Complex.exp (M t ω * Complex.I + c / 2 * t)) P)
    {s t : ℝ≥0} (hst : s ≤ t) {S : Set Ω} (hS : MeasurableSet[𝓕 s] S) :
    ∫ ω in S, Complex.exp ((M t ω - M s ω : ℝ) * Complex.I) ∂P =
      P.real S * Complex.exp (-(c / 2 * (t - s))) := by
  let Z (r : ℝ≥0) (ω : Ω) : ℂ := Complex.exp (M r ω * Complex.I + c / 2 * r)
  have hnorm (r q : ℝ≥0) (ω : Ω) : ‖Complex.exp (M r ω * Complex.I + c / 2 * q)‖ =
      Real.exp (c / 2 * q) := by
    simp [Complex.norm_exp]
  -- the exponential is bounded on bounded time intervals, hence is a martingale
  have hZ : Martingale Z 𝓕 P := by
    refine StronglyAdapted.martingale_of_locally_martingale_of_bounded (fun r ↦ ?_) h
      fun r ↦ ⟨Real.exp (|c / 2| * r), .of_forall fun ω q hq ↦ ?_⟩
    · exact (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (x * Complex.I + c / 2 * r)).comp_stronglyMeasurable (hM r)
    · rw [hnorm]
      gcongr
      exact le_abs_self _
  -- multiply it by a bounded function of the past
  let f : Ω → ℂ := S.indicator fun ω ↦ Complex.exp (-(M s ω * Complex.I + c / 2 * t))
  have hf : StronglyMeasurable[𝓕 s] f :=
    ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-(x * Complex.I + c / 2 * t)))
      |>.comp_stronglyMeasurable (hM s)).indicator hS
  have hfZ : Integrable (fun ω ↦ f ω * Z t ω) P := by
    refine (hZ.integrable t).bdd_mul (c := (Real.exp (c / 2 * t))⁻¹)
      (hf.mono (𝓕.le s)).aestronglyMeasurable
      (.of_forall fun ω ↦ (norm_indicator_le_norm_self _ _).trans_eq ?_)
    rw [Complex.exp_neg, norm_inv, hnorm s t ω]
  have hpull : ∫ ω, f ω * Z s ω ∂P = ∫ ω, f ω * Z t ω ∂P := by
    have hce : P[fun ω ↦ f ω * Z t ω | 𝓕 s] =ᵐ[P] fun ω ↦ f ω * Z s ω := by
      simpa only [ContinuousLinearMap.mul_apply'] using hZ.condExp_bilin_left
        (ContinuousLinearMap.mul ℝ ℂ) hst hf.aestronglyMeasurable
          (by simpa only [ContinuousLinearMap.mul_apply'] using hfZ)
    exact (integral_congr_ae hce).symm.trans (integral_condExp (𝓕.le s))
  have hmul (r : ℝ≥0) : (fun ω ↦ f ω * Z r ω) = S.indicator fun ω ↦
      Complex.exp ((M r ω - M s ω : ℝ) * Complex.I - c / 2 * (t - r)) := by
    ext ω
    by_cases hω : ω ∈ S
    · simp only [f, Z, Set.indicator_of_mem hω, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp [f, hω]
  have hS' := 𝓕.le s S hS
  simp only [hmul, integral_indicator hS'] at hpull
  simpa using hpull.symm

/-- Let `M` and `A` be adapted, almost surely continuous real processes. If the exponential
`exp (α M - α ^ 2 A / 2)` is a local martingale for real numbers `α ≠ 0` arbitrarily close to zero,
in particular if it is one for every real `α`, then `M` and `M ^ 2 - A` are local martingales. -/
theorem locally_martingale_of_frequently_exp (hM : StronglyAdapted 𝓕 M) (hA : StronglyAdapted 𝓕 A)
    (hMc : ∀ᵐ ω ∂P, Continuous (M · ω)) (hAc : ∀ᵐ ω ∂P, Continuous (A · ω))
    (h : ∃ᶠ α in 𝓝[≠] (0 : ℝ), Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
      (fun t ω ↦ Real.exp (α * M t ω - α ^ 2 / 2 * A t ω)) P) :
    Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P ∧
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P := by
  obtain ⟨ρ, hρ, hcount, hb⟩ :=
    hM.exists_isLocalizingSequence_countable_range_norm_stopIndicator_le₂ (P := P) hA hMc hAc
      (.of_forall fun _ _ _ hst ↦ (not_covBy_of_denselyOrdered hst).elim)
      (.of_forall fun _ _ _ hst ↦ (not_covBy_of_denselyOrdered hst).elim)
  have key (n : ℕ) : Martingale (stopIndicator (ρ n) M) 𝓕 P ∧
      Martingale (fun t ω ↦ stopIndicator (ρ n) M t ω ^ 2 - stopIndicator (ρ n) A t ω) 𝓕 P := by
    have hτ := hρ.isStoppingTime n
    refine martingale_of_frequently_exp_of_bounded
      (hM.stopIndicator_of_countable_range hτ (hcount n))
      (hA.stopIndicator_of_countable_range hτ (hcount n)) (hb.mono fun ω h t ↦ (h n t).1)
      (hb.mono fun ω h t ↦ (h n t).2) (h.mono fun α hα ↦ ?_)
    let φ (x : ℝ × ℝ) : ℝ := Real.exp (α * x.1 - α ^ 2 / 2 * x.2)
    suffices hs : Martingale (stopIndicator (ρ n) fun t ω ↦ φ (M t ω, A t ω)) 𝓕 P by
      have h' := (martingale_stopIndicator_comp_iff φ (hτ ⊥)).1 hs
      rwa [stopIndicator_comp₂ (ρ n) M A Prod.mk rfl] at h'
    refine StronglyAdapted.martingale_of_locally_martingale_of_bounded
        (StronglyAdapted.stopIndicator_of_countable_range (fun t ↦
          Real.continuous_exp.comp_stronglyMeasurable
            (((hM t).const_mul α).sub ((hA t).const_mul (α ^ 2 / 2)))) hτ (hcount n))
        (hα.martingale_stopIndicator_of_countable_range hτ (hcount n)) fun t ↦
          ⟨Real.exp (‖(α : ℂ)‖ * (2 * (n : ℝ) + 1) + ‖(α : ℂ)‖ ^ 2 / 2 * (2 * (n : ℝ) + 1)), ?_⟩
    filter_upwards [hb] with ω h1 s _
    obtain ⟨h3, h4⟩ := h1 n s
    simp only [stopIndicator_apply] at h3 h4 ⊢
    split_ifs at h3 h4 ⊢
    · rw [← Complex.norm_real]
      exact_mod_cast norm_cexp_le (α : ℂ) h3 h4
    · rw [norm_zero]
      positivity
  exact ⟨locally_iff_stopIndicator.2 ⟨ρ, hρ, fun n ↦ (key n).1⟩,
    locally_iff_stopIndicator.2 ⟨ρ, hρ, fun n ↦ by
      rw [stopIndicator_comp₂ (ρ n) M A (fun x a : ℝ ↦ x ^ 2 - a) (by simp)]
      exact (key n).2⟩⟩

/-- **Exponential characterization of the quadratic variation.** Let `M` and `A` be adapted, almost
surely continuous real processes, with `A` almost surely nondecreasing. The following are
equivalent:
1. `M` and `M ^ 2 - A` are local martingales;
2. `exp (α (M - M₀) - α ^ 2 A / 2)` is a local martingale for every real `α`;
3. `exp (α M - α ^ 2 A / 2)` is a local martingale for every real `α`;
4. `exp (z M - z ^ 2 A / 2)` is a local martingale for every complex `z`.

If moreover `A` starts at zero, the first statement says that `A` is the quadratic variation of the
local martingale `M`. No integrability of the initial value `M₀` is assumed. -/
theorem tfae_locally_martingale_exp (hM : StronglyAdapted 𝓕 M) (hA : StronglyAdapted 𝓕 A)
    (hMc : ∀ᵐ ω ∂P, Continuous (M · ω)) (hAc : ∀ᵐ ω ∂P, Continuous (A · ω))
    (hAm : ∀ᵐ ω ∂P, Monotone (A · ω)) :
    [Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P ∧
        Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P,
      ∀ α : ℝ, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
        (fun t ω ↦ Real.exp (α * (M t ω - M 0 ω) - α ^ 2 / 2 * A t ω)) P,
      ∀ α : ℝ, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
        (fun t ω ↦ Real.exp (α * M t ω - α ^ 2 / 2 * A t ω)) P,
      ∀ z : ℂ, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
        (fun t ω ↦ Complex.exp (z * M t ω - z ^ 2 / 2 * A t ω)) P].TFAE := by
  have hξ (c : ℝ) : StronglyMeasurable[𝓕 ⊥] fun ω ↦ Real.exp (c * M 0 ω) :=
    Real.continuous_exp.comp_stronglyMeasurable ((hM 0).const_mul c)
  tfae_have 1 → 4 := fun h ↦ hM.locally_martingale_cexp hA hMc hAc hAm h.1 h.2
  tfae_have 4 → 3 := fun h α ↦ by
    convert (h α).map (q := fun Y ↦ Martingale Y 𝓕 P) Complex.reCLM (map_zero _)
      fun _ hY ↦ Complex.reCLM.martingale_comp hY using 3 with t ω
    rw [Complex.reCLM_apply, ← Complex.exp_ofReal_re]
    norm_cast
  tfae_have 3 → 1 := fun h ↦ hM.locally_martingale_of_frequently_exp hA hMc hAc (.of_forall h)
  tfae_have 3 → 2 := fun h α ↦ by
    convert (h α).martingale_smul_initial (hξ (-α)) using 3 with t ω
    rw [smul_eq_mul, ← Real.exp_add]
    ring_nf
  tfae_have 2 → 3 := fun h α ↦ by
    convert (h α).martingale_smul_initial (hξ α) using 3 with t ω
    rw [smul_eq_mul, ← Real.exp_add]
    ring_nf
  tfae_finish

/-- Let `M` be an adapted process and `A` an adapted nondecreasing process, both with almost surely
continuous paths. If `M` and `M ^ 2 - A` are local martingales, then `exp (α M - α ^ 2 A / 2)` is a
local martingale for every real `α`. -/
theorem locally_martingale_exp (hM : StronglyAdapted 𝓕 M) (hA : StronglyAdapted 𝓕 A)
    (hMc : ∀ᵐ ω ∂P, Continuous (M · ω)) (hAc : ∀ᵐ ω ∂P, Continuous (A · ω))
    (hAm : ∀ᵐ ω ∂P, Monotone (A · ω)) (hMl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hNl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - A t ω) P) (α : ℝ) :
    Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
      (fun t ω ↦ Real.exp (α * M t ω - α ^ 2 / 2 * A t ω)) P := by
  have h := (hM.tfae_locally_martingale_exp hA hMc hAc hAm).out 1 3
  exact h.1 ⟨hMl, hNl⟩ α

end Localization

end MeasureTheory.StronglyAdapted
