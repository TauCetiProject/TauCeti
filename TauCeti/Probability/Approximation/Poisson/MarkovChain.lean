/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.LocalDependence
public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Probability.Process.MarkovChain
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Stein.TotalVariation
import TauCeti.Probability.MarkovChain.Examples.TwoState.Mixing
import TauCeti.Probability.MarkovChain.Mixing.PastFuture

/-!
# Poisson approximation of the number of visits of a two-state Markov chain

The first `n` states of a Markov chain on `{false, true}` are dependent indicators, and no two of
them are independent in general. The theorem of Arratia, Goldstein and Gordon still applies to their
number of successes: its term `b₃` measures how much the indicators outside a neighbourhood of `i`
say about the indicator `i`, and for the window `{j | |j - i| ≤ m}` this is of the order of
`|1 - a - b| ^ (m + 1)`, where `a` and `b` are the probabilities of leaving `false` and `true`. This
file proves that bound on `b₃`, and the resulting bound on the total variation distance between the
law of the number of visits to `true` and the Poisson law with the same mean.

The law of the first `n` states is a measure `ξ` on `Fin n → Bool`, given with an equation `hξ` that
identifies it as the image of the path law `TauCeti.Probability.markovChainLaw`. Total variation is
Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in `[0, 2]`.

## Main statements

* `TauCeti.Probability.sum_integral_abs_condExp_sub_le_of_twoStateChain`: the bound on `b₃`.
* `TauCeti.Probability.tvDist_occurrences_le_of_twoStateChain`: the Poisson approximation, for
  windows of any radius.
* `TauCeti.Probability.tvDist_occurrences_le_sum_sq_of_twoStateChain`: the case of radius `0`, where
  the bound only involves the success probabilities.

## Implementation notes

The bound on `b₃` is computed on path space. By
`MeasureTheory.Measure.integral_abs_condExp_markovChainLaw_le`, the states after the window add at
most `|1 - a - b| ^ (m + 1) E|xᵢ - pᵢ|` to `E|E[xᵢ - pᵢ | past]|`. Given the past up to time
`i - (m + 1)`, the conditional mean of `xᵢ - pᵢ` is `(1 - a - b) ^ (m + 1)` times the centred
indicator at that time, and an indicator with success probability `p` has mean absolute deviation
`2 p (1 - p)`. Each index is thus counted at most twice, once for its future and once as the past of
a later index.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, Theorem 1.
* David A. Levin and Yuval Peres, with contributions by Elizabeth L. Wilmer, *Markov Chains and
  Mixing Times*, second edition, American Mathematical Society, 2017, §1.1 for the chain.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable (ν : Measure Bool) [IsProbabilityMeasure ν] (a b : unitInterval)

/-- The mean of the indicator of `true` on `Bool`. -/
private theorem integral_bool_toNat (μ : Measure Bool) [IsFiniteMeasure μ] :
    ∫ x, (x.toNat : ℝ) ∂μ = μ.real {true} := by
  simp [integral_fintype .of_finite]

/-- The mean absolute deviation of an indicator with success probability `p` is `2 p (1 - p)`. -/
private theorem integral_abs_bool_toNat_sub (μ : Measure Bool) [IsProbabilityMeasure μ] :
    ∫ x, |(x.toNat : ℝ) - μ.real {true}| ∂μ = 2 * (μ.real {true} * (1 - μ.real {true})) := by
  have h1 : μ.real {true} ≤ 1 := measureReal_le_one
  rw [integral_fintype .of_finite, Fintype.sum_bool, measureReal_singleton_false, probReal_univ]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, zero_sub, abs_neg,
    smul_eq_mul, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (measureReal_nonneg (μ := μ))]
  ring

omit [IsProbabilityMeasure ν] in
/-- The success probability at time `i`, read off the time-`i` law. -/
private theorem measureReal_eval_eq_true (i : ℕ) :
    (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} =
      ((markovChainLaw ν (twoStateChain a b)).map fun ω ↦ ω i).real {true} := by
  rw [map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton _)]
  rfl

/-- The centred indicators of the chain are integrable. -/
private theorem integrable_eval_sub (i : ℕ) (c : ℝ) :
    Integrable (fun ω : ℕ → Bool ↦ ((ω i).toNat : ℝ) - c)
      (markovChainLaw ν (twoStateChain a b)) :=
  (Integrable.of_finite (μ := (markovChainLaw ν (twoStateChain a b)).map fun ω ↦ ω i)
    (f := fun x : Bool ↦ (x.toNat : ℝ) - c)).comp_measurable (measurable_pi_apply i)

/-- The mean absolute deviation of the `i`-th indicator of the chain. -/
private theorem integral_abs_eval_sub (i : ℕ) :
    ∫ ω, |((ω i).toNat : ℝ) - (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true}|
        ∂markovChainLaw ν (twoStateChain a b) =
      2 * ((markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} *
        (1 - (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true})) := by
  have : IsProbabilityMeasure ((markovChainLaw ν (twoStateChain a b)).map fun ω ↦ ω i) :=
    Measure.markovChainLaw_map_eval ν (twoStateChain a b) i ▸ inferInstance
  rw [measureReal_eval_eq_true, ← integral_abs_bool_toNat_sub,
    integral_map (measurable_pi_apply i).aemeasurable (measurable_of_finite _).aestronglyMeasurable]

/-- Given the history up to time `j`, the centred indicator at time `j + r` has conditional mean
`(1 - a - b) ^ r` times the centred indicator at time `j`. -/
private theorem condExp_eval_sub (j r : ℕ) :
    (markovChainLaw ν (twoStateChain a b))[fun ω ↦ ((ω (j + r)).toNat : ℝ) -
        (markovChainLaw ν (twoStateChain a b)).real {ω | ω (j + r) = true} | Filtration.piLE j]
      =ᵐ[markovChainLaw ν (twoStateChain a b)] fun ω ↦ (1 - (a : ℝ) - b) ^ r *
        (((ω j).toNat : ℝ) - (markovChainLaw ν (twoStateChain a b)).real {ω | ω j = true}) := by
  set P := markovChainLaw ν (twoStateChain a b)
  set c := P.real {ω | ω (j + r) = true} with hc
  have hsh := Measure.condExp_shift_iterate_markovChainLaw ν (twoStateChain a b) j
    (f := fun y ↦ ((y r).toNat : ℝ) - c) (integrable_eval_sub _ a b r c)
  simp only [shift_iterate_apply, Nat.add_comm r j] at hsh
  refine hsh.trans (.of_forall fun ω ↦ ?_)
  have h := twoStateChain_pow_comp_real_true_sub a b r (ν := Measure.dirac (ω j))
    (ν' := P.map fun ω ↦ ω j) (by
      rw [measure_univ, Measure.map_apply (measurable_pi_apply j) .univ, Set.preimage_univ,
        measure_univ])
  have hnext : (twoStateChain a b ^ r : Kernel Bool Bool) ∘ₘ (P.map fun ω ↦ ω j) =
      P.map fun ω ↦ ω (j + r) := by
    rw [Measure.markovChainLaw_map_eval, Measure.markovChainLaw_map_eval, Nat.add_comm j r,
      Kernel.pow_add, Measure.comp_assoc]
  rw [hnext, ← measureReal_eval_eq_true, ← measureReal_eval_eq_true, ← hc,
    ← Measure.markovChainLaw_map_eval] at h
  have hmean : ∫ y, ((y r).toNat : ℝ) ∂markovChainLaw (Measure.dirac (ω j)) (twoStateChain a b) =
      ((markovChainLaw (Measure.dirac (ω j)) (twoStateChain a b)).map fun w ↦ w r).real {true} := by
    rw [← integral_bool_toNat, integral_map (measurable_pi_apply r).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
  have hdirac : (Measure.dirac (ω j)).real {true} = ((ω j).toNat : ℝ) := by
    cases ω j <;> simp
  beta_reduce
  rw [integral_sub (by simpa using integrable_eval_sub (Measure.dirac (ω j)) a b r 0)
    (integrable_const _), integral_const, probReal_univ, one_smul, hmean, h, hdirac]

/-- The mean absolute value of the conditional mean in `condExp_eval_sub`. -/
private theorem integral_abs_condExp_eval_sub_piLE (j r : ℕ) :
    ∫ ω, |(markovChainLaw ν (twoStateChain a b))[fun ω ↦ ((ω (j + r)).toNat : ℝ) -
        (markovChainLaw ν (twoStateChain a b)).real {ω | ω (j + r) = true} | Filtration.piLE j] ω|
          ∂markovChainLaw ν (twoStateChain a b) =
      2 * |1 - (a : ℝ) - b| ^ r * ((markovChainLaw ν (twoStateChain a b)).real {ω | ω j = true} *
        (1 - (markovChainLaw ν (twoStateChain a b)).real {ω | ω j = true})) := by
  rw [integral_congr_ae ((condExp_eval_sub ν a b j r).mono fun ω h ↦ congrArg abs h)]
  simp only [abs_mul, abs_pow]
  rw [integral_const_mul, integral_abs_eval_sub]
  ring

/-- One index `i`, and conditioning on the indicators outside a set `s` of indices that contains
the window `[i - m, i + m]`; those with `j < i` are observed by `𝓕`. The indicators after the window
only count if there are any, that is if `i + m + 1 < n`. -/
private theorem integral_abs_condExp_eval_sub_le {n m : ℕ} (i : Fin n) {s : Finset (Fin n)}
    (hs : ∀ j ∉ s, (j : ℕ) + m + 1 ≤ i ∨ (i : ℕ) + m + 1 ≤ j) {𝓕 : MeasurableSpace (ℕ → Bool)}
    (h𝓕 : 𝓕 ≤ Filtration.piLE i.val)
    (hpast : ∀ j : ℕ, j + m + 1 ≤ i → Measurable[𝓕] fun ω : ℕ → Bool ↦ ω j) :
    ∫ ω, |(markovChainLaw ν (twoStateChain a b))[fun ω ↦ ((ω i).toNat : ℝ) -
        (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} |
          MeasurableSpace.comap (fun (ω : ℕ → Bool) (j : {j // j ∉ s}) ↦ ω j) inferInstance] ω|
          ∂markovChainLaw ν (twoStateChain a b) ≤
      ∫ ω, |(markovChainLaw ν (twoStateChain a b))[fun ω ↦ ((ω i).toNat : ℝ) -
        (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} | 𝓕] ω|
          ∂markovChainLaw ν (twoStateChain a b) +
        if (i : ℕ) + m + 1 < n then 2 * |1 - (a : ℝ) - b| ^ (m + 1) *
          ((markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} *
            (1 - (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true})) else 0 := by
  rw [MeasurableSpace.comap_process_pi]
  split_ifs with hi
  · have hle : (⨆ j : {j // j ∉ s}, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) ≤
        𝓕 ⊔ MeasurableSpace.comap (shift Bool)^[(i : ℕ) + (m + 1)] MeasurableSpace.pi := by
      refine iSup_le fun ⟨j, hj⟩ ↦ ?_
      rcases hs j hj with hj | hj
      · exact (hpast j hj).comap_le.trans le_sup_left
      · -- the state at time `j` is read off the path from time `i + (m + 1)` on
        have h : (fun ω : ℕ → Bool ↦ ω j) =
            (fun y ↦ y ((j : ℕ) - (i + (m + 1)))) ∘ (shift Bool)^[(i : ℕ) + (m + 1)] := by
          funext ω
          rw [Function.comp_apply, shift_iterate_apply, Nat.sub_add_cancel (by omega)]
        rw [h, ← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le).trans le_sup_right
    refine (Measure.integral_abs_condExp_markovChainLaw_le ν (twoStateChain a b) h𝓕 hle
      ((measurable_of_finite fun x : Bool ↦ (x.toNat : ℝ) - _).comp
        (Filtration.adapted_piLE i.val)).stronglyMeasurable.aestronglyMeasurable
      (integrable_eval_sub ν a b i _)).trans_eq ?_
    refine congrArg (_ + ·) ?_
    refine (congrArg₂ (· * ·) (twoStateChain_tvBetweenStarts a b (m + 1))
      (integral_abs_eval_sub ν a b i)).trans ?_
    ring
  · rw [add_zero]
    have hle : (⨆ j : {j // j ∉ s}, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance) ≤
        𝓕 := iSup_le fun j ↦ (hpast j ((hs j j.property).resolve_right (by omega))).comap_le
    simpa only [Real.norm_eq_abs] using TauCeti.MeasureTheory.integral_norm_condExp_mono (E := ℝ)
      (μ := markovChainLaw ν (twoStateChain a b)) hle (h𝓕.trans (Filtration.piLE.le i.val))
      fun ω ↦ ((ω i).toNat : ℝ) - (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true}

/-- One index `i`, with the contribution of the past evaluated: it is there if the index
`i - (m + 1)` exists. -/
private theorem integral_abs_condExp_eval_sub_le_add {n m : ℕ} (i : Fin n) {s : Finset (Fin n)}
    (hs : ∀ j ∉ s, (j : ℕ) + m + 1 ≤ i ∨ (i : ℕ) + m + 1 ≤ j) :
    ∫ ω, |(markovChainLaw ν (twoStateChain a b))[fun ω ↦ ((ω i).toNat : ℝ) -
        (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} |
          MeasurableSpace.comap (fun (ω : ℕ → Bool) (j : {j // j ∉ s}) ↦ ω j) inferInstance] ω|
          ∂markovChainLaw ν (twoStateChain a b) ≤
      ∑ j : Fin n, (if (j : ℕ) + m + 1 = i then 2 * |1 - (a : ℝ) - b| ^ (m + 1) *
          ((markovChainLaw ν (twoStateChain a b)).real {ω | ω j = true} *
            (1 - (markovChainLaw ν (twoStateChain a b)).real {ω | ω j = true})) else 0) +
        if (i : ℕ) + m + 1 < n then 2 * |1 - (a : ℝ) - b| ^ (m + 1) *
          ((markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} *
            (1 - (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true})) else 0 := by
  by_cases hi : m + 1 ≤ i
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hi
    refine (integral_abs_condExp_eval_sub_le ν a b i hs
      (Filtration.piLE.mono (by omega : j ≤ i)) fun k hk ↦
        (Filtration.adapted_piLE k).mono (Filtration.piLE.mono (by omega)) le_rfl).trans
          (add_le_add_left (le_of_eq ?_) _)
    rw [Finset.sum_eq_single ⟨j, by omega⟩ (fun k _ hk ↦ ite_eq_right fun h ↦ hk (Fin.ext (by
      simp only; omega))) (by simp), ite_eq_left (by simp only; omega),
      ← integral_abs_condExp_eval_sub_piLE, hj]
  · refine (integral_abs_condExp_eval_sub_le ν a b i hs (𝓕 := ⊥) bot_le fun k hk ↦
      absurd hk (by omega)).trans (add_le_add_left ?_ _)
    have h0 : ∫ ω, (((ω i).toNat : ℝ) - (markovChainLaw ν (twoStateChain a b)).real
        {ω | ω i = true}) ∂markovChainLaw ν (twoStateChain a b) = 0 := by
      rw [integral_sub (by simpa using integrable_eval_sub ν a b i 0) (integrable_const _),
        integral_const, probReal_univ, one_smul, measureReal_eval_eq_true, ← integral_bool_toNat,
        integral_map (measurable_pi_apply _).aemeasurable
          (measurable_of_finite _).aestronglyMeasurable, sub_self]
    rw [condExp_bot, h0]
    simp only [abs_zero, integral_zero]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact mul_nonneg (by positivity)
        (mul_nonneg measureReal_nonneg (sub_nonneg.2 measureReal_le_one))
    · exact le_rfl

section Law

variable {n : ℕ} {ξ : Measure (Fin n → Bool)}

omit [IsProbabilityMeasure ν] in
/-- The success probabilities under the law of the first `n` states of the chain. -/
private theorem measureReal_eq_of_eq_map
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin n) ↦ ω i) (i : Fin n) :
    ξ.real {x | x i = true} = (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} := by
  rw [hξ, map_measureReal_apply (by fun_prop) .of_discrete]
  rfl

/-- The law of the first `n` states of the chain is a probability measure. -/
private theorem isProbabilityMeasure_of_eq_map
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin n) ↦ ω i) :
    IsProbabilityMeasure ξ := by
  rw [hξ, Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))]
  infer_instance

/-- The conditional means of the indicators, computed on path space. -/
private theorem integral_abs_condExp_sub_eq
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin n) ↦ ω i) (i : Fin n)
    (s : Finset (Fin n)) :
    ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) |
        MeasurableSpace.comap (fun (x : Fin n → Bool) (j : {j // j ∉ s}) ↦ x j) inferInstance] x -
          ξ.real {x | x i = true}| ∂ξ =
      ∫ ω, |(markovChainLaw ν (twoStateChain a b))[fun ω ↦ ((ω i).toNat : ℝ) -
        (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} |
          MeasurableSpace.comap (fun (ω : ℕ → Bool) (j : {j // j ∉ s}) ↦ ω j) inferInstance] ω|
          ∂markovChainLaw ν (twoStateChain a b) := by
  rw [measureReal_eq_of_eq_map ν a b hξ]
  set P := markovChainLaw ν (twoStateChain a b)
  set p := P.real {ω | ω i = true}
  have hρ : MeasurePreserving (fun (ω : ℕ → Bool) (i : Fin n) ↦ ω i) P ξ := ⟨by fun_prop, hξ.symm⟩
  have := isProbabilityMeasure_of_eq_map ν a b hξ
  have hres : Measurable fun (x : Fin n → Bool) (j : {j // j ∉ s}) ↦ x j := by fun_prop
  have hcomap := hρ.condExp_comap hres.comap_le (f := fun x ↦ ((x i).toNat : ℝ)) .of_discrete
  rw [MeasurableSpace.comap_comp] at hcomap
  have hrestrict : Measurable fun (ω : ℕ → Bool) (j : {j // j ∉ s}) ↦ ω j := by fun_prop
  have hsub := condExp_sub (μ := P) (f := fun ω ↦ ((ω i).toNat : ℝ)) (g := fun _ ↦ p)
    (by simpa using integrable_eval_sub ν a b i 0) (integrable_const p)
    (MeasurableSpace.comap (fun (ω : ℕ → Bool) (j : {j // j ∉ s}) ↦ ω j) inferInstance)
  rw [condExp_const hrestrict.comap_le] at hsub
  conv_lhs => rw [← hρ.map_eq]
  rw [integral_map hρ.aemeasurable .of_discrete, hρ.map_eq]
  refine integral_congr_ae ?_
  filter_upwards [hcomap, hsub] with ω h1 h2
  exact congrArg abs ((congrArg (· - p) h1.symm).trans h2.symm)

/-- **The term `b₃` of a two-state Markov chain.** Let `x₀, …, xₙ₋₁` be the first `n` states of the
chain on `{false, true}` that moves from `false` to `true` with probability `a` and back with
probability `b`, started from any law. Let `pᵢ = P(xᵢ = true)`, and let `𝓕ᵢ` be the σ-algebra
generated by the `xⱼ` with `|j - i| > m`. Then

`∑ᵢ E|E[xᵢ | 𝓕ᵢ] - pᵢ| ≤ 4 |1 - a - b|^(m + 1) ∑_{i + m + 1 < n} pᵢ (1 - pᵢ)`,

where `xᵢ` is read as `0` or `1`. The left side is the term `b₃` of Arratia, Goldstein and Gordon
for the windows of radius `m`, in the form in which it appears in
`TauCeti.Probability.abs_integral_stein_le_of_neighbourhoods`. -/
theorem sum_integral_abs_condExp_sub_le_of_twoStateChain
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin n) ↦ ω i) (m : ℕ) :
    ∑ i : Fin n, ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) | MeasurableSpace.comap (fun (x : Fin n → Bool)
        (j : {j // j ∉ Finset.univ.filter fun j : Fin n ↦
          (j : ℕ) ≤ (i : ℕ) + m ∧ (i : ℕ) ≤ (j : ℕ) + m}) ↦ x j) inferInstance] x -
        ξ.real {x | x i = true}| ∂ξ ≤
      4 * |1 - (a : ℝ) - b| ^ (m + 1) *
        ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + m + 1 < n,
          ξ.real {x | x i = true} * (1 - ξ.real {x | x i = true}) := by
  simp only [integral_abs_condExp_sub_eq ν a b hξ]
  simp only [measureReal_eq_of_eq_map ν a b hξ]
  refine (Finset.sum_le_sum fun i _ ↦ integral_abs_condExp_eval_sub_le_add ν a b i (m := m)
    fun j hj ↦ ?_).trans_eq ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    omega
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- the index `j` contributes to the past of `j + (m + 1)`, if this is an index
  by_cases hj : (j : ℕ) + m + 1 < n
  · rw [Finset.sum_eq_single ⟨j + m + 1, hj⟩ (fun k _ hk ↦ ite_eq_right fun h ↦
      hk (Fin.ext h.symm)) (by simp), ite_eq_left rfl, ite_eq_left hj, ite_eq_left hj]
    ring
  · rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by have := k.isLt; omega), ite_eq_right hj,
      ite_eq_right hj]
    ring

/-- **Poisson approximation for a two-state Markov chain.** Let `x₀, …, xₙ₋₁` be the first `n`
states of the chain on `{false, true}` that moves from `false` to `true` with probability `a` and
back with probability `b`, started from any law. Let `λ` be the sum of `pᵢ = P(xᵢ = true)`. For
every window radius `m`, with

* `b₁ = ∑ᵢ ∑_{|j - i| ≤ m} pᵢ pⱼ`,
* `b₂ = ∑ᵢ ∑_{0 < |j - i| ≤ m} P(xᵢ = xⱼ = true)`,
* `β = 4 |1 - a - b|^(m + 1) ∑_{i + m + 1 < n} pᵢ (1 - pᵢ)`,

the law of the number of visits to `true` is within

`2 ((1 - e^(-λ)) / λ · (b₁ + b₂) + min(1, λ^(-1/2)) · β)`

of `Po(λ)`. A larger window makes `β` smaller and the terms `b₁` and `b₂` larger. -/
theorem tvDist_occurrences_le_of_twoStateChain
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin n) ↦ ω i) (m : ℕ) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤
      2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter fun j : Fin n ↦
              (j : ℕ) ≤ (i : ℕ) + m ∧ (i : ℕ) ≤ (j : ℕ) + m,
              ξ.real {x | x i = true} * ξ.real {x | x j = true} +
            ∑ i : Fin n, ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦
              (j : ℕ) ≤ (i : ℕ) + m ∧ (i : ℕ) ≤ (j : ℕ) + m).erase i,
              ξ.real {x | x i = true ∧ x j = true}) +
        min 1 ((intensity ξ : ℝ) ^ (-(1 / 2 : ℝ))) * (4 * |1 - (a : ℝ) - b| ^ (m + 1) *
          ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + m + 1 < n,
            ξ.real {x | x i = true} * (1 - ξ.real {x | x i = true}))) := by
  have := isProbabilityMeasure_of_eq_map ν a b hξ
  rcases eq_zero_or_pos (intensity ξ) with h0 | hr
  · -- at intensity `0` both laws are the point mass at `0`
    rw [map_occurrences_eq_dirac_zero h0, h0, poissonMeasure_zero, tvDist_self,
      NNReal.coe_zero, div_zero, zero_mul, zero_add]
    have hs := Finset.sum_nonneg (s := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + m + 1 < n)
      (f := fun i ↦ ξ.real {x | x i = true} * (1 - ξ.real {x | x i = true})) fun i _ ↦
        mul_nonneg measureReal_nonneg (sub_nonneg.2 measureReal_le_one)
    positivity
  refine tvDist_poissonMeasure_le_of_integral_stein_le _ hr fun A ↦ ?_
  rw [integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  refine (le_abs_self _).trans ((abs_integral_stein_le_of_neighbourhoods ξ
    (fun i ↦ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) ≤ (i : ℕ) + m ∧ (i : ℕ) ≤ (j : ℕ) + m)
    (fun i ↦ by simp) (abs_poissonSteinSolution_sub_le (intensity ξ) A)
    fun k ↦ abs_poissonSteinSolution_le (intensity ξ) A (k + 1)).trans ?_)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_integral_abs_condExp_sub_le_of_twoStateChain ν a b hξ m) (by positivity)) _

/-- **Poisson approximation for a two-state Markov chain, from the success probabilities alone**:
the case `m = 0` of `TauCeti.Probability.tvDist_occurrences_le_of_twoStateChain`. The law of the
number of visits to `true` is within

`2 ((1 - e^(-λ)) / λ · ∑ᵢ pᵢ² + min(1, λ^(-1/2)) · 4 |1 - a - b| ∑_{i + 1 < n} pᵢ (1 - pᵢ))`

of `Po(λ)`. For `a + b = 1` the states after the first are independent of the past, and this is the
bound of Barbour and Hall for independent indicators,
`TauCeti.Probability.tvDist_poissonBinomialMeasure_le`. -/
theorem tvDist_occurrences_le_sum_sq_of_twoStateChain
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin n) ↦ ω i) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤
      2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ *
          ∑ i : Fin n, ξ.real {x | x i = true} ^ 2 +
        min 1 ((intensity ξ : ℝ) ^ (-(1 / 2 : ℝ))) * (4 * |1 - (a : ℝ) - b| *
          ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n,
            ξ.real {x | x i = true} * (1 - ξ.real {x | x i = true}))) := by
  have hN (i : Fin n) : (Finset.univ.filter fun j : Fin n ↦
      (j : ℕ) ≤ (i : ℕ) + 0 ∧ (i : ℕ) ≤ (j : ℕ) + 0) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  have h := tvDist_occurrences_le_of_twoStateChain ν a b hξ 0
  simp only [hN, Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty,
    Finset.sum_const_zero, ← sq] at h
  simpa only [add_zero, zero_add, pow_one] using h

end Law

end TauCeti.Probability
