/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Gibbs.Metropolis
public import TauCeti.Probability.MarkovChain.InhomogeneousStrong
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Gibbs.LowTemperature
import TauCeti.Probability.Distributions.Gibbs.Metropolis.Dobrushin

/-!
# Simulated annealing with logarithmic cooling

Simulated annealing looks for a global minimizer of an energy `U` on a finite set `S` with the
inhomogeneous Markov chain whose transition at time `k` is the Metropolis kernel
`TauCeti.metropolis q U (β k)` for a symmetric proposal `q` and inverse temperatures `β k → ∞`. If
the temperature is lowered too fast, the chain can stay in a local minimum forever. This file proves
that it does not for logarithmic cooling, `β k ≤ log (k + 1) / c + b` with a large enough constant
`c`: the law of the chain converges to the uniform law on the global minimizers, from every initial
state.

The constant is `c ≥ r L`. Here `L` bounds the increase of the energy along a proposal, and `r` the
number of proposals that lead from any state to a fixed state `z`, the centre. The centre needs a
proposal of strictly higher energy, so that the chain can stay there. In a block of `r` steps before
time `k` the chain moves from every state to `z` with probability at least a constant times
`exp (-(β k * (r * L))) ≥ exp (-(b * (r * L))) / k`. These probabilities have a divergent sum, so
the chain is weakly ergodic by the block criterion. The stationary laws of the transitions are the
Gibbs laws, which have summable variation for a monotone schedule and tend to the uniform law on the
global minimizers. So the Isaacson–Madsen theorem applies.

## Main results

* `TauCeti.isWeaklyErgodic_metropolis`: weak ergodicity under logarithmic cooling.
* `TauCeti.isStronglyErgodic_metropolis`: strong ergodicity, with limit the uniform law on the
  global minimizers.
* `TauCeti.tendsto_measureReal_argmin_metropolis`: the probability to be at a global minimizer tends
  to `1`.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Advances in Applied Probability 18 (1986), 747–771, Theorems 5.1 and 5.2,
  for the schedule `β k = log (k + k₀ + 1) / c`.
-/

public section

open MeasureTheory ProbabilityTheory Real Finset Filter Topology

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {q : S → S → ℝ} {U : S → ℝ} {z y₀ : S} {r : ℕ} {L c b : ℝ} {β : ℕ → ℝ}

/-- One block of `r` steps of the annealing chain, from time `j r` to time `(j + 1) r`: its
Dobrushin coefficient is at most `1 - C / (j + 1)`, with a constant `C > 0` that does not depend on
`j`. -/
private theorem exists_pos_eventually_dobrushinCoeff_metropolis_le (hq₀ : ∀ x y, 0 ≤ q x y)
    (hq₁ : ∀ x, ∑ y, q x y ≤ 1) (hqs : ∀ x y, 0 < q x y → 0 < q y x) (hzy : 0 < q z y₀)
    (hU : U z < U y₀) (hr₀ : r ≠ 0)
    (hr : (SimpleGraph.fromRel fun x y ↦ 0 < q x y).eccent z ≤ r)
    (hL : ∀ x y, 0 < q x y → U y - U x ≤ L) (hc : r * L ≤ c) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (hβ : ∀ᶠ k in atTop, β₁ ≤ β k) (hlog : ∀ᶠ k : ℕ in atTop, β k ≤ log (k + 1) / c + b) :
    ∃ C > 0, ∀ᶠ j : ℕ in atTop,
      C / (j + 1) ≤ 1 - (inhomProd (fun k ↦ metropolis q U (β k)) (j * r) r).dobrushinCoeff := by
  have hr₁ : (0 : ℝ) < r := by positivity
  have hL₀ : 0 < L := (sub_pos.2 hU).trans_le (hL z y₀ hzy)
  have hc₀ : 0 < c := (mul_pos hr₁ hL₀).trans_le hc
  -- The smallest positive entry of the proposal, and the bound for one step.
  obtain ⟨p, hp, hpmin⟩ := (univ.filter fun p : S × S ↦ 0 < q p.1 p.2).exists_min_image
    (fun p ↦ q p.1 p.2) ⟨(z, y₀), by simpa using hzy⟩
  simp only [mem_filter, mem_univ, true_and] at hp hpmin
  set M := min (q p.1 p.2) (q z y₀ * (1 - exp (-(β₁ * (U y₀ - U z))))) with hM
  have hM₀ : 0 < M := by
    refine lt_min hp (mul_pos hzy (sub_pos.2 ?_))
    rw [← exp_zero, exp_lt_exp]
    exact neg_neg_of_pos (mul_pos hβ₁ (sub_pos.2 hU))
  refine ⟨M ^ r * exp (-(b * (r * L))) / r, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hβ.and hlog)
  filter_upwards [eventually_ge_atTop N] with j hj
  set t : ℝ := (j + 1) * r with ht
  have ht₁ : 1 ≤ t := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr₀
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  -- The inverse temperatures of the block lie between `β₁` and `log t / c + b`.
  have hβs : ∀ β' ∈ ((List.range' (j * r) r).reverse.map β), β₁ ≤ β' ∧ β' ≤ log t / c + b := by
    simp only [List.mem_map, List.mem_reverse, List.mem_range'_1]
    rintro _ ⟨k, ⟨hk, hk'⟩, rfl⟩
    have hkN : N ≤ k := hj.trans ((Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero hr₀)).trans hk)
    refine ⟨(hN k hkN).1, (hN k hkN).2.trans ?_⟩
    gcongr
    rw [ht, add_one_mul]
    exact_mod_cast hk'
  have h := dobrushinCoeff_list_prod_metropolis_le hq₀ hq₁ hqs hp.le
    (fun x y _ hxy ↦ hpmin (x, y) hxy) hU.le hL (by simpa using hr) hβ₁.le hβs
  rw [← hM, List.map_map, List.length_map, List.length_reverse, List.length_range'] at h
  rw [inhomProd_eq_list_prod]
  refine le_trans ?_ (le_sub_comm.1 h)
  -- Since `r L ≤ c`, the exponential is at least `exp (-(b (r L))) / t`.
  have hexp : exp (-(b * (r * L))) / t ≤ exp (-((log t / c + b) * (r * L))) := by
    rw [← exp_log (zero_lt_one.trans_le ht₁), ← exp_sub, exp_log (zero_lt_one.trans_le ht₁),
      exp_le_exp]
    have h₁ : log t / c * (r * L) ≤ log t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc₀]
      exact mul_le_mul_of_nonneg_left hc (log_nonneg ht₁)
    linarith
  calc M ^ r * exp (-(b * (r * L))) / r / (j + 1) = M ^ r * (exp (-(b * (r * L))) / t) := by
        rw [ht]
        field_simp
    _ ≤ _ := by gcongr

/-- **Weak ergodicity under logarithmic cooling.** Let the proposal `q` have symmetric support and
rows summing to at most `1`, let `z` have a proposal `y₀` of strictly higher energy and eccentricity
at most `r` in the proposal graph, and let `L` bound the increase of the energy `U` along a
proposal. If the inverse temperatures are nonnegative, bounded below by some `β₁ > 0` from some time
on, and `β k ≤ log (k + 1) / c + b` from some time on for a constant `c ≥ r L`, then the annealing
chain is weakly ergodic. -/
theorem isWeaklyErgodic_metropolis (hq₀ : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1)
    (hqs : ∀ x y, 0 < q x y → 0 < q y x) (hzy : 0 < q z y₀) (hU : U z < U y₀)
    (hr : (SimpleGraph.fromRel fun x y ↦ 0 < q x y).eccent z ≤ r)
    (hL : ∀ x y, 0 < q x y → U y - U x ≤ L) (hc : r * L ≤ c) (hβ₀ : ∀ k, 0 ≤ β k) {β₁ : ℝ}
    (hβ₁ : 0 < β₁) (hβ : ∀ᶠ k in atTop, β₁ ≤ β k)
    (hlog : ∀ᶠ k : ℕ in atTop, β k ≤ log (k + 1) / c + b) :
    IsWeaklyErgodic fun k ↦ metropolis q U (β k) := by
  have (k : ℕ) := isMarkovKernel_metropolis U hq₀ hq₁ (hβ₀ k)
  have hr₀ : r ≠ 0 := by
    rintro rfl
    have hadj : (SimpleGraph.fromRel fun x y ↦ 0 < q x y).Adj z y₀ :=
      (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h ↦ hU.ne (congrArg U h), .inl hzy⟩
    have h := (SimpleGraph.edist_le_eccent (u := z) (v := y₀)).trans hr
    rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj] at h
    simp at h
  obtain ⟨C, hC, hle⟩ := exists_pos_eventually_dobrushinCoeff_metropolis_le hq₀ hq₁ hqs hzy hU hr₀
    hr hL hc hβ₁ hβ hlog
  refine IsWeaklyErgodic.of_not_summable (k := fun j ↦ j * r)
    (strictMono_mul_right_of_pos (Nat.pos_of_ne_zero hr₀)) fun hs ↦ ?_
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  refine Summable.of_norm_bounded_eventually_nat (hs.mul_left C⁻¹) (hle.mono fun j hj ↦ ?_)
  have hblock : (j + 1) * r - j * r = r := by
    rw [← Nat.sub_mul, Nat.add_sub_cancel_left, one_mul]
  rw [hblock, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, le_div_iff₀ hC]
  push_cast
  rwa [one_div_mul_eq_div]

/-- **Convergence of simulated annealing.** Let `q` be a symmetric proposal with rows summing to at
most `1`, let `z` have a proposal `y₀` of strictly higher energy and eccentricity at most `r` in the
proposal graph, and let `L` bound the increase of the energy `U` along a proposal. If the inverse
temperatures are nonnegative and nondecreasing, tend to infinity and satisfy
`β k ≤ log (k + 1) / c + b` for a constant `c ≥ r L`, then the annealing chain is strongly ergodic,
and its limit is the uniform law on the global minimizers of `U`. -/
theorem isStronglyErgodic_metropolis (hq₀ : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1)
    (hqs : ∀ x y, q x y = q y x) (hzy : 0 < q z y₀) (hU : U z < U y₀)
    (hr : (SimpleGraph.fromRel fun x y ↦ 0 < q x y).eccent z ≤ r)
    (hL : ∀ x y, 0 < q x y → U y - U x ≤ L) (hc : r * L ≤ c) (hβ₀ : 0 ≤ β 0) (hmono : Monotone β)
    (htop : Tendsto β atTop atTop) (hlog : ∀ᶠ k : ℕ in atTop, β k ≤ log (k + 1) / c + b) :
    IsStronglyErgodic (fun k ↦ metropolis q U (β k)) (uniformOn {x | ∀ y, U x ≤ U y}) := by
  have hβ (k : ℕ) : 0 ≤ β k := hβ₀.trans (hmono k.zero_le)
  have (k : ℕ) := isMarkovKernel_metropolis U hq₀ hq₁ (hβ k)
  have : Nonempty S := ⟨z⟩
  have : IsProbabilityMeasure (uniformOn {x | ∀ y, U x ≤ U y}) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) (Finite.exists_min U)
  exact (isWeaklyErgodic_metropolis hq₀ hq₁ (fun x y h ↦ hqs x y ▸ h) hzy hU hr hL hc hβ
    one_pos (htop.eventually_ge_atTop 1) hlog).isStronglyErgodic
    (fun k ↦ invariant_metropolis U (β k) hqs) (summable_tvDist_gibbs U hmono)
    ((tendsto_tvDist_gibbs_uniformOn U).comp htop)

/-- **Simulated annealing finds the global minimizers.** Under the hypotheses of
`TauCeti.isStronglyErgodic_metropolis`, for every initial law the probability that the annealing
chain is at a global minimizer of `U` at time `n` tends to `1`. -/
theorem tendsto_measureReal_argmin_metropolis (hq₀ : ∀ x y, 0 ≤ q x y)
    (hq₁ : ∀ x, ∑ y, q x y ≤ 1) (hqs : ∀ x y, q x y = q y x) (hzy : 0 < q z y₀) (hU : U z < U y₀)
    (hr : (SimpleGraph.fromRel fun x y ↦ 0 < q x y).eccent z ≤ r)
    (hL : ∀ x y, 0 < q x y → U y - U x ≤ L) (hc : r * L ≤ c) (hβ₀ : 0 ≤ β 0) (hmono : Monotone β)
    (htop : Tendsto β atTop atTop) (hlog : ∀ᶠ k : ℕ in atTop, β k ≤ log (k + 1) / c + b)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    Tendsto (fun n ↦ (inhomProd (fun k ↦ metropolis q U (β k)) 0 n ∘ₘ μ).real
      {x | ∀ y, U x ≤ U y}) atTop (𝓝 1) := by
  have (k : ℕ) := isMarkovKernel_metropolis U hq₀ hq₁ (hβ₀.trans (hmono k.zero_le))
  have : Nonempty S := ⟨z⟩
  have hne : {x | ∀ y, U x ≤ U y}.Nonempty := Finite.exists_min U
  have h := (isStronglyErgodic_metropolis hq₀ hq₁ hqs hzy hU hr hL hc hβ₀ hmono htop
    hlog).tendsto_measureReal_comp 0 μ {x | ∀ y, U x ≤ U y}
  rwa [measureReal_def, uniformOn_self (Set.toFinite _) hne,
    ENNReal.toReal_one] at h

end TauCeti
