/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Inhomogeneous.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Limit

/-!
# Strong ergodicity of time-inhomogeneous Markov chains

A time-inhomogeneous Markov chain with transition `P k` from time `k` to time `k + 1` is *strongly
ergodic* with limit `π` (`TauCeti.IsStronglyErgodic`) if its law converges to the probability
measure `π` in total variation, uniformly in the initial state, from every starting time. A
strongly ergodic chain on a finite set is weakly ergodic; the converse is false, since the law of
a chain that forgets its initial state need not converge.

The **Isaacson–Madsen theorem** gives a converse for a chain on a finite set whose transition
`P k` has a stationary law `π k`: if the chain is weakly ergodic and the total variation distances
between `π k` and `π (k + 1)` are summable, then the `π k` have a limit `π'`, and the chain is
strongly ergodic with limit `π'`. For the proof, start the chain at time `j` with the law `π j`.
Since each step leaves its own stationary law fixed and does not increase distances, the law at time
`n` is within `∑_{j ≤ i < n} ‖π i - π (i + 1)‖` of `π n`
(`TauCeti.tvDist_inhomProd_comp_le_sum_tvDist`). A chain started from any other state is close to
this one by weak ergodicity.

The definition, the uniqueness of the limit and the bound
`TauCeti.tvDist_inhomProd_comp_le_sum_tvDist` are for a general measurable space. The implication to
weak ergodicity, the convergence from every initial law and the Isaacson–Madsen theorem are proved
for a finite state space.

## Main declarations

* `TauCeti.IsStronglyErgodic`: strong ergodicity of a sequence of transition kernels.
* `TauCeti.isStronglyErgodic_const_iff`: for a homogeneous chain it is the convergence of the
  worst-case distance to `π`.
* `TauCeti.IsStronglyErgodic.unique`: the limit of a strongly ergodic chain is unique.
* `TauCeti.IsStronglyErgodic.isWeaklyErgodic`: a strongly ergodic chain on a finite set is weakly
  ergodic.
* `TauCeti.IsStronglyErgodic.tendsto_tvDist_comp`,
  `TauCeti.IsStronglyErgodic.tendsto_measureReal_comp`: on a finite set, the convergence from every
  initial law.
* `TauCeti.IsWeaklyErgodic.isStronglyErgodic`, `TauCeti.exists_isStronglyErgodic_of_summable`: the
  Isaacson–Madsen theorem on a finite set, with a given limit of the stationary laws and with the
  limit that exists by summability.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Adv. Appl. Probab. **18** (1986), 747–771, Definition 4.3 and Theorem 4.2.
* D. L. Isaacson and R. W. Madsen, *Markov Chains: Theory and Applications*, Wiley, 1976,
  Chapter V.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

/-- A sequence of transition kernels is *strongly ergodic* with limit `π` if `π` is a probability
measure and, from every starting time `m`, the worst-case normalized total variation distance
between the law at time `m + n` and `π` tends to `0` as `n → ∞`. It is the distance
`ProbabilityTheory.Kernel.tvToStationary` after one step of the kernel `inhomProd P m n`. -/
def IsStronglyErgodic (P : ℕ → Kernel S S) (π : Measure S) : Prop :=
  IsProbabilityMeasure π ∧
    ∀ m, Tendsto (fun n ↦ (inhomProd P m n).tvToStationary π 1) atTop (𝓝 0)

/-- Unfolding lemma for `IsStronglyErgodic`. -/
theorem isStronglyErgodic_iff {P : ℕ → Kernel S S} {π : Measure S} :
    IsStronglyErgodic P π ↔ IsProbabilityMeasure π ∧
      ∀ m, Tendsto (fun n ↦ (inhomProd P m n).tvToStationary π 1) atTop (𝓝 0) :=
  Iff.rfl

/-- A homogeneous chain is strongly ergodic with limit the probability measure `π` exactly when its
worst-case distance to `π` tends to `0`. -/
theorem isStronglyErgodic_const_iff (κ : Kernel S S) (π : Measure S) [hπ : IsProbabilityMeasure π] :
    IsStronglyErgodic (fun _ ↦ κ) π ↔ Tendsto (κ.tvToStationary π) atTop (𝓝 0) := by
  have h : (fun n ↦ (κ ^ n).tvToStationary π 1) = κ.tvToStationary π := by
    ext n
    simp only [Kernel.tvToStationary_def, pow_one]
  simp only [IsStronglyErgodic, inhomProd_const, h, hπ, forall_const, true_and]

/-- The limit of a strongly ergodic chain is a probability measure. -/
theorem IsStronglyErgodic.isProbabilityMeasure {P : ℕ → Kernel S S} {π : Measure S}
    (h : IsStronglyErgodic P π) : IsProbabilityMeasure π :=
  h.1

/-- **The chain started from the stationary laws.** If `π i` is invariant under the Markov kernel
`P i` for `m ≤ i < m + n`, then the chain started at time `m` with the law `π m` is at time `m + n`
within `∑_{m ≤ i < m + n} ‖π i - π (i + 1)‖` of `π (m + n)`. -/
theorem tvDist_inhomProd_comp_le_sum_tvDist {P : ℕ → Kernel S S} [∀ k, IsMarkovKernel (P k)]
    {π : ℕ → Measure S} [∀ k, IsFiniteMeasure (π k)] {m n : ℕ}
    (hinv : ∀ k ∈ Ico m (m + n), (P k).Invariant (π k)) :
    tvDist (inhomProd P m n ∘ₘ π m) (π (m + n)) ≤
      ∑ i ∈ Ico m (m + n), tvDist (π i) (π (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    replace ih := ih fun k hk ↦ hinv k (Ico_subset_Ico_right (by lia) hk)
    rw [← Nat.add_assoc, sum_Ico_succ_top (Nat.le_add_right m n), inhomProd_succ,
      ← Measure.comp_assoc]
    refine (tvDist_triangle _ (π (m + n)) _).trans (add_le_add_left ?_ _)
    calc tvDist (P (m + n) ∘ₘ (inhomProd P m n ∘ₘ π m)) (π (m + n))
        = tvDist (P (m + n) ∘ₘ (inhomProd P m n ∘ₘ π m)) (P (m + n) ∘ₘ π (m + n)) := by
          rw [(hinv (m + n) (by simp)).def]
      _ ≤ _ := (Measure.tvDist_comp_le _ _ _).trans ih

variable {P : ℕ → Kernel S S} {π : Measure S}

/-- In a strongly ergodic chain of finite kernels the law converges to the limit in total variation
from every initial state. -/
theorem IsStronglyErgodic.tendsto_tvDist [∀ k, IsFiniteKernel (P k)]
    (h : IsStronglyErgodic P π) (m : ℕ) (x : S) :
    Tendsto (fun n ↦ tvDist (inhomProd P m n x) π) atTop (𝓝 0) := by
  have h₂ := (h.2 m).const_mul 2
  rw [mul_zero] at h₂
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) h₂
  have := (inhomProd P m n).tvDist_pow_apply_div_two_le_tvToStationary_of_isFiniteKernel (t := 1)
    (π := π) x
  rw [pow_one] at this
  linarith

/-- The limit of a strongly ergodic chain of finite kernels is unique. -/
theorem IsStronglyErgodic.unique [∀ k, IsFiniteKernel (P k)] {π' : Measure S}
    (h : IsStronglyErgodic P π) (h' : IsStronglyErgodic P π') : π = π' := by
  have := h.1
  have := h'.1
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
  exact eq_of_tendsto_tvDist (h.tendsto_tvDist 0 x) (h'.tendsto_tvDist 0 x)

variable [Finite S]

/-- A strongly ergodic chain on a finite set is weakly ergodic. -/
theorem IsStronglyErgodic.isWeaklyErgodic (h : IsStronglyErgodic P π) : IsWeaklyErgodic P := by
  have := h.1
  refine isWeaklyErgodic_iff.2 fun m ↦ squeeze_zero (fun _ ↦ Kernel.tvBetweenStarts_nonneg)
    (fun n ↦ ?_) (by simpa using (h.2 m).const_mul 2)
  exact (inhomProd P m n).tvBetweenStarts_le_two_mul_tvToStationary

variable [MeasurableSingletonClass S]

/-- In a strongly ergodic chain on a finite set the law converges to the limit in total variation
from every initial law. -/
theorem IsStronglyErgodic.tendsto_tvDist_comp [∀ k, IsFiniteKernel (P k)]
    (h : IsStronglyErgodic P π) (m : ℕ) (μ : Measure S) [IsProbabilityMeasure μ] :
    Tendsto (fun n ↦ tvDist (inhomProd P m n ∘ₘ μ) π) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) (by simpa using (h.2 m).const_mul 2)
  have h' := (inhomProd P m n).tvDist_pow_comp_div_two_le_tvToStationary (t := 1) (π := π) μ
  rw [pow_one] at h'
  linarith

/-- In a strongly ergodic chain on a finite set the probability of every set converges to its mass
under the limit, from every initial law. -/
theorem IsStronglyErgodic.tendsto_measureReal_comp [∀ k, IsFiniteKernel (P k)]
    (h : IsStronglyErgodic P π) (m : ℕ) (μ : Measure S) [IsProbabilityMeasure μ] (A : Set S) :
    Tendsto (fun n ↦ (inhomProd P m n ∘ₘ μ).real A) atTop (𝓝 (π.real A)) := by
  have := h.1
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (h.tendsto_tvDist_comp m μ))
  rw [Real.dist_eq]
  exact abs_measureReal_sub_le_tvDist A.toFinite.measurableSet

omit [MeasurableSingletonClass S] in
/-- **The Isaacson–Madsen theorem.** Let the Markov kernels `P k` on a finite set have the
stationary probability measures `π k`, with summable total variation distances between `π k` and
`π (k + 1)`. If the chain is weakly ergodic and the `π k` tend to the finite measure `π'` in total
variation, then the chain is strongly ergodic with limit `π'`. -/
theorem IsWeaklyErgodic.isStronglyErgodic [∀ k, IsMarkovKernel (P k)] (hP : IsWeaklyErgodic P)
    {π : ℕ → Measure S} [∀ k, IsProbabilityMeasure (π k)] (hinv : ∀ k, (P k).Invariant (π k))
    (hsum : Summable fun k ↦ tvDist (π k) (π (k + 1))) {π' : Measure S} [IsFiniteMeasure π']
    (hlim : Tendsto (fun k ↦ tvDist (π k) π') atTop (𝓝 0)) : IsStronglyErgodic P π' := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure (π 0)
  refine ⟨isProbabilityMeasure_of_tendsto_tvDist hlim, fun m ↦ ?_⟩
  -- The distance at time `m + j + n` is at most the coefficient of the last `n` steps, plus the
  -- tail of the series from `m + j` on, plus the distance of the stationary law to the limit.
  have hle (j n : ℕ) : (inhomProd P m (j + n)).tvToStationary π' 1 ≤
      (inhomProd P (m + j) n).dobrushinCoeff +
        (∑' i, tvDist (π (i + (m + j))) (π (i + (m + j) + 1))) / 2 +
        tvDist (π (m + j + n)) π' / 2 := by
    have htail : ∑ i ∈ Ico (m + j) (m + j + n), tvDist (π i) (π (i + 1)) ≤
        ∑' i, tvDist (π (i + (m + j))) (π (i + (m + j) + 1)) := by
      rw [sum_Ico_eq_sum_range]
      simp_rw [add_comm (m + j)]
      exact ((summable_nat_add_iff (m + j)).2 hsum).sum_le_tsum _ fun _ _ ↦ tvDist_nonneg
    refine Kernel.tvToStationary_le_iff.2 fun x ↦ ?_
    rw [pow_one, inhomProd_add, Kernel.comp_apply]
    set Q := inhomProd P (m + j) n
    have h₁ : tvDist (Q ∘ₘ inhomProd P m j x) (Q ∘ₘ π (m + j)) / 2 ≤ Q.dobrushinCoeff := by
      simpa only [pow_one] using
        Q.tvDist_pow_comp_div_two_le_tvBetweenStarts (t := 1) (inhomProd P m j x) (π (m + j))
    have h₂ := (tvDist_inhomProd_comp_le_sum_tvDist (m := m + j) (n := n)
      fun k _ ↦ hinv k).trans htail
    have h₃ := tvDist_triangle (Q ∘ₘ inhomProd P m j x) (Q ∘ₘ π (m + j)) π'
    have h₄ := tvDist_triangle (Q ∘ₘ π (m + j)) (π (m + j + n)) π'
    linarith
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have htail := ((tendsto_sum_nat_add fun i ↦ tvDist (π i) (π (i + 1))).comp
    (tendsto_add_atTop_nat m)).eventually (gt_mem_nhds hε)
  obtain ⟨j, hj⟩ := htail.exists
  have hj' : ∑' i, tvDist (π (i + (m + j))) (π (i + (m + j) + 1)) < ε := by
    simpa only [Function.comp_apply, add_comm j m] using hj
  have hev : ∀ᶠ n in atTop, (inhomProd P (m + j) n).dobrushinCoeff < ε / 4 ∧
      tvDist (π (m + j + n)) π' < ε / 2 :=
    ((isWeaklyErgodic_iff.1 hP (m + j)).eventually (gt_mem_nhds (by positivity))).and
      ((hlim.comp (tendsto_atTop_mono (fun n ↦ Nat.le_add_left n (m + j)) tendsto_id)).eventually
        (gt_mem_nhds (by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨j + N, fun n hn ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left hn)
  obtain ⟨h₁, h₂⟩ := hN n (Nat.le_of_add_le_add_left hn)
  rw [Real.dist_0_eq_abs, abs_of_nonneg Kernel.tvToStationary_nonneg]
  linarith [hle j n]

omit [MeasurableSingletonClass S] in
/-- **The Isaacson–Madsen theorem, with the existence of the limit.** Let the Markov kernels `P k`
on a finite set have the stationary probability measures `π k`, with summable total variation
distances between `π k` and `π (k + 1)`. If the chain is weakly ergodic, then the `π k` have a limit
in total variation, and the chain is strongly ergodic with this limit. -/
theorem exists_isStronglyErgodic_of_summable [∀ k, IsMarkovKernel (P k)] (hP : IsWeaklyErgodic P)
    (π : ℕ → Measure S) [∀ k, IsProbabilityMeasure (π k)] (hinv : ∀ k, (P k).Invariant (π k))
    (hsum : Summable fun k ↦ tvDist (π k) (π (k + 1))) :
    ∃ π' : Measure S, Tendsto (fun k ↦ tvDist (π k) π') atTop (𝓝 0) ∧ IsStronglyErgodic P π' := by
  obtain ⟨π', _, hlim⟩ := exists_isProbabilityMeasure_tendsto_tvDist_of_summable hsum
  exact ⟨π', hlim, hP.isStronglyErgodic hinv hsum hlim⟩

end TauCeti
