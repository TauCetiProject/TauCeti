/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Clique.Triangle.Count
public import TauCeti.Probability.Approximation.Poisson.ChenStein
public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Combinatorics.Colex
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Measurability
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.MarkovChain.Cylinder

/-!
# Exact distances of three dependent counts from the Poisson law

Total variation bounds for Poisson approximation are compared here with the distance itself, for
three counts of dependent indicators whose law can be computed. The distance is Mathlib's
`MeasureTheory.tvDist`, with values in `[0, 2]`.

* **A mixture.** Four tosses of a coin whose bias is `1/10` or `1/5`, with probability `1/2` each.
  The mean number of heads is `3/5`, and the distance of its law from `Po(3/5)` is
  `4517/5000 - (39/25) e^(-3/5)`, which is `0.0473` to four decimal places.
* **A Markov chain.** Three indicators, the first `true` with probability `1/10`, each later one
  `true` with probability `1/5` after `true` and `1/10` after `false`. The mean number of `true`
  indicators is `λ = 0.321`, and the distance from `Po(λ)` is
  `31/20 - 2 e^(-λ) (1 + λ²/2 + λ³/6)`, which is `0.0164` to four decimal places.
* **Triangles.** The number of triangles of `G(6, 1/10)` has mean `1/50`, and the distance of its
  law from `Po(1/50)` is `0.00274`, to five decimal places. The probabilities of `0`, `1` and `2`
  triangles are computed exactly.

For the first two counts the sign of the difference of the point masses is known at every point, and
`MeasureTheory.tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le` gives the distance in
closed form. For the triangles, the three probabilities fix the distance up to twice the mass that
`Po(1/50)` gives to `{3, 4, …}`.

The law of the triangle count is a sum over the `2 ^ 15` graphs on six vertices. The sum is
evaluated by a recursion that decides the `15` pairs of vertices one after the other. It drops a
branch as soon as there are too many triangles, which makes it short enough for the kernel.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25.
* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293,
  Theorems 4.14 and 4.15.
-/

public section

open MeasureTheory SimpleGraph ProbabilityTheory unitInterval TauCeti.Probability
open scoped Finset NNReal

namespace TauCeti.Examples.PoissonExactDistance

/-! ### Three values of the exponential function -/

/-- `e^(-3/5)` to six decimal places. -/
private theorem abs_exp_neg_three_fifths_sub_lt :
    |Real.exp (-(3 / 5)) - 0.548812| < 0.000001 := by
  have h := Real.exp_bound (x := -(3 / 5)) (by norm_num [abs_of_pos]) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- `e^(-0.321)` to six decimal places. -/
private theorem abs_exp_neg_sub_lt : |Real.exp (-(321 / 1000)) - 0.725423| < 0.000001 := by
  have h := Real.exp_bound (x := -(321 / 1000)) (by norm_num [abs_of_pos]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- `e^(-1/50)` to eight decimal places. -/
private theorem abs_exp_neg_one_div_fifty_sub_lt :
    |Real.exp (-(1 / 50)) - 0.98019867| < 0.00000001 := by
  have h := Real.exp_bound (x := -(1 / 50)) (by norm_num [abs_of_pos]) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-! ### A mixture of independent indicators -/

/-- The law of four tosses of a coin whose bias is `a` or `b`, with probability `1/2` each: the
probability of an event is the average of its probabilities for the two biases. -/
private theorem measureReal_mixture (a b : I) (S : Set (Fin 4 → Bool)) :
    ((bernoulliMeasure a b unitInterval.half).bind fun q ↦
      Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false q).real S =
    ((Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false a).real S +
      (Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false b).real S) / 2 := by
  have hm : Measurable fun q : I ↦ Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false q :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure
      (fun q : I ↦ ⟨bernoulliMeasure true false q, inferInstance⟩)
      (Measurable.subtype_mk (by fun_prop))
  rw [measureReal_def, Measure.bind_apply .of_discrete hm.aemeasurable, lintegral_bernoulliMeasure,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal,
    unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, unitInterval.coe_half, ← measureReal_def]
  ring

/-- The number of heads in four tosses of a coin whose bias is `a` or `b`, with probability `1/2`
each, has the average of the two binomial laws. -/
private theorem measureReal_map_occurrences_mixture (a b : I) (k : ℕ) :
    (((bernoulliMeasure a b unitInterval.half).bind fun q ↦
      Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false q).map occurrences).real {k} =
    ((binomial 4 a).real {k} + (binomial 4 b).real {k}) / 2 := by
  have hocc (q : I) : (Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false q).real
      (occurrences ⁻¹' {k}) = (binomial 4 q).real {k} := by
    have h := (hasLaw_card_filter_pi_bernoulliMeasure (ι := Fin 4) (a := true) (b := false)
      (by decide) .of_discrete q).map_eq
    rw [Fintype.card_fin] at h
    rw [← h, map_measureReal_apply .of_discrete .of_discrete]
    simp only [Set.preimage, occurrences_def, Set.mem_singleton_iff]
  rw [map_measureReal_apply .of_discrete .of_discrete, measureReal_mixture, hocc, hocc]

/-- Four tosses of a coin whose bias is `1/10` or `1/5`, with probability `1/2` each, have mean
number of heads `3/5`. -/
theorem intensity_mixture {a b : I} (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 1 / 5) :
    intensity ((bernoulliMeasure a b unitInterval.half).bind fun q ↦
      Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false q) = 3 / 5 := by
  ext
  simp only [coe_intensity, measureReal_mixture, measureReal_pi_bernoulliMeasure_eval_eq_true, ha,
    hb]
  norm_num

/-- For four tosses of a coin whose bias is `1/10` or `1/5`, with probability `1/2` each, the total
variation distance of the law of the number of heads from the Poisson law with the same mean `3/5`
is `4517/5000 - (39/25) e^(-3/5)`. -/
theorem tvDist_mixture_eq {a b : I} (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 1 / 5) :
    tvDist (((bernoulliMeasure a b unitInterval.half).bind fun q ↦
      Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false q).map occurrences)
      (poissonMeasure (3 / 5)) = 4517 / 5000 - 39 / 25 * Real.exp (-(3 / 5)) := by
  have hP (k : ℕ) : (poissonMeasure (3 / 5)).real {k} =
      Real.exp (-(3 / 5)) * (3 / 5) ^ k / k.factorial := by
    rw [poissonMeasure_real_singleton]
    norm_num
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_three_fifths_sub_lt
  have hprob : IsProbabilityMeasure ((bernoulliMeasure a b unitInterval.half).bind fun q ↦
      Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false q) :=
    isProbabilityMeasure_iff_real.2 (by simp [measureReal_mixture])
  -- the count has the larger mass exactly at `1` and `2`
  have hset : ({1, 2} : Set ℕ) = (({1, 2} : Finset ℕ) : Set ℕ) := by simp
  rw [tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le (by simp) (s := {1, 2}) ?_ ?_,
    hset, ← sum_measureReal_singleton, ← sum_measureReal_singleton, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)]
  · simp only [measureReal_map_occurrences_mixture, binomial_real_singleton, hP, ha, hb]
    norm_num [Nat.choose, Nat.factorial]
    ring
  · rintro x (rfl | rfl) <;>
    simp only [measureReal_map_occurrences_mixture, binomial_real_singleton, hP, ha, hb] <;>
    norm_num [Nat.choose, Nat.factorial] at hlo hhi ⊢ <;> linarith
  · intro x hx
    rw [measureReal_map_occurrences_mixture, binomial_real_singleton, binomial_real_singleton]
    match x, hx with
    | 0, _ | 3, _ | 4, _ =>
      simp only [hP, ha, hb]
      norm_num [Nat.choose, Nat.factorial] at hlo hhi ⊢
      linarith
    | 1, hx | 2, hx => simp at hx
    | x + 5, _ =>
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp

/-- The distance `4517/5000 - (39/25) e^(-3/5)` is `0.0473`, to four decimal places. -/
theorem abs_tvDist_mixture_sub_lt {a b : I} (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 1 / 5) :
    |tvDist (((bernoulliMeasure a b unitInterval.half).bind fun q ↦
      Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false q).map occurrences)
      (poissonMeasure (3 / 5)) - 0.0473| < 0.00005 := by
  rw [tvDist_mixture_eq ha hb]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_three_fifths_sub_lt
  rw [abs_lt]
  constructor <;> linarith

/-! ### Three steps of a two-state Markov chain -/

section MarkovChain

variable {ν : Measure Bool} {a b : I}

/-- The probability of a path of three states is the product of the initial and the transition
probabilities. -/
private theorem measureReal_threeStates_singleton (x : Fin 3 → Bool) :
    ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).real {x} =
      ν.real {x 0} * ((twoStateChain a b (x 0)).real {x 1} *
        (twoStateChain a b (x 1)).real {x 2}) := by
  have h := Measure.markovChainLaw_setOf_forall_apply_eq ν (twoStateChain a b) 2
    (t := fun i ↦ (i : ℕ)) Fin.val_strictMono.monotone x
  have hset : (fun (ω : ℕ → Bool) (i : Fin 3) ↦ ω i) ⁻¹' {x} = {ω | ∀ i : Fin 3, ω i = x i} := by
    ext ω
    simp [funext_iff]
  have hid : (((twoStateChain a b) ^ 0 : Kernel Bool Bool) ∘ₘ ν) = ν := by
    rw [pow_zero]
    exact Measure.id_comp
  rw [map_measureReal_apply (by fun_prop) .of_discrete, hset, measureReal_def, h, Fin.val_zero, hid]
  simp [Fin.prod_univ_two, measureReal_def]

variable [IsProbabilityMeasure ν]

/-- The probability of an event about three states is a sum over the eight paths. -/
private theorem measureReal_threeStates (hν : ν.real {true} = 1 / 10) (ha : (a : ℝ) = 1 / 10)
    (hb : (b : ℝ) = 4 / 5) (S : Set (Fin 3 → Bool)) [DecidablePred (· ∈ S)] :
    ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).real S =
      (if ![false, false, false] ∈ S then 729 / 1000 else 0) +
      (if ![false, false, true] ∈ S then 81 / 1000 else 0) +
      (if ![false, true, false] ∈ S then 72 / 1000 else 0) +
      (if ![false, true, true] ∈ S then 18 / 1000 else 0) +
      (if ![true, false, false] ∈ S then 72 / 1000 else 0) +
      (if ![true, false, true] ∈ S then 8 / 1000 else 0) +
      (if ![true, true, false] ∈ S then 16 / 1000 else 0) +
      (if ![true, true, true] ∈ S then 4 / 1000 else 0) := by
  have hν' : ν.real {false} = 9 / 10 := by
    rw [measureReal_singleton_false, hν, probReal_univ]
    norm_num
  have hS : S = (({x | x ∈ S} : Finset (Fin 3 → Bool)) : Set (Fin 3 → Bool)) := by simp
  have hu : (Finset.univ : Finset (Fin 3 → Bool)) = {![false, false, false], ![false, false, true],
    ![false, true, false], ![false, true, true], ![true, false, false], ![true, false, true],
    ![true, true, false], ![true, true, true]} := by decide
  conv_lhs => rw [hS, ← sum_measureReal_singleton, Finset.sum_filter, hu]
  simp only [measureReal_threeStates_singleton]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hν, hν', ha, hb,
    twoStateChain_false_real_true, twoStateChain_false_real_false, twoStateChain_true_real_true,
    twoStateChain_true_real_false]
  norm_num [add_assoc]

/-- For the chain that starts at `true` with probability `1/10`, enters `true` with probability
`1/10` and leaves it with probability `4/5`, the mean number of visits to `true` in the first three
states is `321/1000`. -/
theorem intensity_threeStates (hν : ν.real {true} = 1 / 10) (ha : (a : ℝ) = 1 / 10)
    (hb : (b : ℝ) = 4 / 5) :
    intensity ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) =
      321 / 1000 := by
  ext
  simp only [coe_intensity, measureReal_threeStates hν ha hb, Fin.sum_univ_three]
  norm_num

/-- For the chain that starts at `true` with probability `1/10`, enters `true` with probability
`1/10` and leaves it with probability `4/5`, the total variation distance of the law of the number
of visits to `true` in the first three states from the Poisson law with the same mean
`λ = 321/1000` is `31/20 - 2 e^(-λ) (1 + λ²/2 + λ³/6)`. -/
theorem tvDist_threeStates_eq (hν : ν.real {true} = 1 / 10) (ha : (a : ℝ) = 1 / 10)
    (hb : (b : ℝ) = 4 / 5) :
    tvDist (((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).map occurrences)
      (poissonMeasure (321 / 1000)) =
      31 / 20 - 2 * Real.exp (-(321 / 1000)) *
        (1 + (321 / 1000) ^ 2 / 2 + (321 / 1000) ^ 3 / 6) := by
  have hP (k : ℕ) : (poissonMeasure (321 / 1000)).real {k} =
      Real.exp (-(321 / 1000)) * (321 / 1000) ^ k / k.factorial := by
    rw [poissonMeasure_real_singleton]
    norm_num
  classical
  -- the law of the number of visits
  have hM (k : ℕ) : (((markovChainLaw ν (twoStateChain a b)).map
      fun ω (i : Fin 3) ↦ ω i).map occurrences).real {k} =
      (if 0 = k then 729 / 1000 else 0) + (if 1 = k then 225 / 1000 else 0) +
        (if 2 = k then 42 / 1000 else 0) + (if 3 = k then 4 / 1000 else 0) := by
    rw [map_measureReal_apply .of_discrete .of_discrete, measureReal_threeStates hν ha hb]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, occurrences_eq_sum_toNat,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Bool.toNat_true, Bool.toNat_false, Nat.reduceAdd]
    split_ifs <;> norm_num
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_sub_lt
  -- the count has the larger mass exactly at `0`, `2` and `3`
  have hset : ({0, 2, 3} : Set ℕ) = (({0, 2, 3} : Finset ℕ) : Set ℕ) := by simp
  rw [tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le (by simp) (s := {0, 2, 3}) ?_ ?_,
    hset, ← sum_measureReal_singleton, ← sum_measureReal_singleton]
  · simp only [hM, hP]
    norm_num [Nat.factorial]
    ring
  · rintro x (rfl | rfl | rfl) <;> rw [hM, hP] <;>
    norm_num [Nat.factorial] at hlo hhi ⊢ <;> linarith
  · intro x hx
    match x, hx with
    | 0, hx | 2, hx | 3, hx => simp at hx
    | 1, _ =>
      rw [hM, hP]
      norm_num at hlo hhi ⊢
      linarith
    | x + 4, _ =>
      rw [hM, hP]
      simp only [show ¬ 0 = x + 4 by omega, show ¬ 1 = x + 4 by omega, show ¬ 2 = x + 4 by omega,
        show ¬ 3 = x + 4 by omega, ite_false, add_zero]
      positivity

/-- The distance `31/20 - 2 e^(-λ) (1 + λ²/2 + λ³/6)`, with `λ = 0.321`, is `0.0164`, to four
decimal places. -/
theorem abs_tvDist_threeStates_sub_lt (hν : ν.real {true} = 1 / 10) (ha : (a : ℝ) = 1 / 10)
    (hb : (b : ℝ) = 4 / 5) :
    |tvDist (((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).map occurrences)
      (poissonMeasure (321 / 1000)) - 0.0164| < 0.00005 := by
  rw [tvDist_threeStates_eq hν ha hb]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_sub_lt
  rw [abs_lt]
  constructor <;> linarith

end MarkovChain

/-! ### Triangles in a random graph on six vertices

The `15` pairs of vertices are numbered so that the pairs within `{0, …, j - 1}` come first, for
every `j`. A set of pairs is a set `A ⊆ {0, …, 14}`, coded by the number `∑ i ∈ A, 2 ^ i`. -/

section TriangleCount

/-- The code `∑ i ∈ A, 2 ^ i` of a finite set of natural numbers. -/
local notation "bitCode" => Finset.equivBitIndices.symm

/-- Inclusion of sets in terms of the bitwise conjunction of their codes. -/
private theorem land_bitCode_eq_iff (A B : Finset ℕ) :
    Nat.land (bitCode A) (bitCode B) = bitCode B ↔ B ⊆ A := by
  have h (C : Finset ℕ) (i : ℕ) : (bitCode C).testBit i ↔ i ∈ C := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.equivBitIndices_symm_apply,
      Finset.toFinset_bitIndices_sum_two_pow]
  -- `&&&` on `ℕ` is `Nat.land`, which the kernel evaluates directly
  change bitCode A &&& bitCode B = bitCode B ↔ _
  constructor
  · intro e i hi
    have := (h B i).2 hi
    rw [← e, Nat.testBit_and, Bool.and_eq_true] at this
    exact (h A i).1 this.1
  · refine fun hs ↦ Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and, Bool.and_eq_right_iff_imp]
    exact fun hi ↦ (h A i).2 (hs ((h B i).1 hi))

/-- The number `s` increased by the number of codes in `ms` that are contained in the code `c`. The
functions of `Nat` are used without their notation to keep the evaluation in the kernel short. -/
private def closedCount (c : ℕ) (ms : List ℕ) (s : ℕ) : ℕ :=
  ms.foldr (fun m n ↦ cond (Nat.beq (Nat.land c m) m) (Nat.succ n) n) s

/-- The weighted number of ways to complete a set of pairs to one with exactly `t` triangles. The
list `l` has one entry for each pair still to be decided, with the codes of the two lower pairs of
the triangles that this pair closes. Further, `k` is the code of the next pair, `c` is the code of
the pairs chosen so far and `s` is their number of triangles. A pair that is left out has weight
`9`, and a branch with more than `t` triangles is dropped. -/
private def weightedCount (t : ℕ) (l : List (List ℕ)) : (k c s : ℕ) → ℕ :=
  l.foldr (fun ms ih k c s ↦ Nat.add (Nat.mul 9 (ih (Nat.mul 2 k) c s))
    (cond (Nat.ble (closedCount c ms s) t)
      (ih (Nat.mul 2 k) (Nat.add c k) (closedCount c ms s)) 0))
    fun _ _ s ↦ cond (Nat.beq s t) 1 0

/-- The code of a set of two pairs. -/
private def pairCode (q : ℕ × ℕ) : ℕ := 2 ^ q.1 + 2 ^ q.2

/-- `closedCount` counts the entries of `ps` whose two pairs lie in the set `C`. -/
private theorem closedCount_eq (C : Finset ℕ) (ps : List (ℕ × ℕ)) (hp : ∀ q ∈ ps, q.1 ≠ q.2)
    (s : ℕ) :
    closedCount (bitCode C) (ps.map pairCode) s = s + ps.countP fun q ↦ q.1 ∈ C ∧ q.2 ∈ C := by
  induction ps with
  | nil => simp [closedCount]
  | cons q ps ih =>
    have hq : pairCode q = bitCode {q.1, q.2} := by
      rw [pairCode, Finset.equivBitIndices_symm_apply, Finset.sum_pair (hp q (by simp))]
    have ih := ih fun q hq ↦ hp q (by simp [hq])
    simp only [closedCount, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, List.countP_cons, hq]
    by_cases h : q.1 ∈ C ∧ q.2 ∈ C
    · have h1 : Nat.beq (Nat.land (bitCode C) (bitCode {q.1, q.2})) (bitCode {q.1, q.2}) = true :=
        (Nat.beq_eq_true_eq _ _).mpr
          ((land_bitCode_eq_iff _ _).2 (by simp [Finset.insert_subset_iff, h]))
      rw [h1]
      simp [h, add_assoc]
    · have h1 : Nat.beq (Nat.land (bitCode C) (bitCode {q.1, q.2})) (bitCode {q.1, q.2}) = false :=
        Bool.eq_false_iff.2 fun h2 ↦ h (by
          simpa [Finset.insert_subset_iff] using
            (land_bitCode_eq_iff _ _).1 ((Nat.beq_eq_true_eq _ _).mp h2))
      rw [h1]
      simp [h]

/-- The number of triangles in a set `A` of pairs numbered from `j` on, for the list `P` of the
couples of lower pairs of the triangles that each pair closes. -/
private def closedSum : List (List (ℕ × ℕ)) → ℕ → Finset ℕ → ℕ
  | [], _, _ => 0
  | ps :: P, j, A => (if j ∈ A then 1 else 0) * (ps.countP fun q ↦ q.1 ∈ A ∧ q.2 ∈ A) +
      closedSum P (j + 1) A

/-- A pair that is left out closes no triangle. -/
private theorem closedSum_cons_of_notMem {j : ℕ} {A : Finset ℕ} (hj : j ∉ A) (ps : List (ℕ × ℕ))
    (P : List (List (ℕ × ℕ))) : closedSum (ps :: P) j A = closedSum P (j + 1) A := by
  simp [closedSum, hj]

/-- A pair that is chosen after the pairs in `C` and before those in `A` closes the triangles whose
lower pairs lie in `C`. -/
private theorem closedSum_cons_union_insert {j : ℕ} {C A : Finset ℕ} {ps : List (ℕ × ℕ)}
    (hps : ∀ q ∈ ps, q.1 < q.2 ∧ q.2 < j) (hA : ∀ i ∈ A, j < i) (P : List (List (ℕ × ℕ))) :
    closedSum (ps :: P) j (C ∪ insert j A) =
      (ps.countP fun q ↦ q.1 ∈ C ∧ q.2 ∈ C) + closedSum P (j + 1) (insert j C ∪ A) := by
  have hmem (i : ℕ) (hi : i < j) : i ∈ C ∪ insert j A ↔ i ∈ C := by
    simp only [Finset.mem_union, Finset.mem_insert, or_iff_left_iff_imp]
    rintro (rfl | h)
    · exact absurd hi (lt_irrefl i)
    · exact absurd hi (hA i h).not_gt
  have hcount : (ps.countP fun q ↦ q.1 ∈ C ∪ insert j A ∧ q.2 ∈ C ∪ insert j A) =
      ps.countP fun q ↦ q.1 ∈ C ∧ q.2 ∈ C :=
    List.countP_congr fun q hq ↦ by
      simp only [decide_eq_true_eq, hmem q.1 ((hps q hq).1.trans (hps q hq).2),
        hmem q.2 (hps q hq).2]
  rw [closedSum, ite_eq_left (Finset.mem_union_right _ (Finset.mem_insert_self j A)), one_mul,
    hcount, Finset.union_insert, Finset.insert_union]

/-- The recursion of `weightedCount`: the pair `j` is left out or chosen. -/
private theorem weightedCount_cons (t : ℕ) (ms : List ℕ) (l : List (List ℕ)) {j : ℕ}
    {C : Finset ℕ} (hj : j ∉ C) (s : ℕ) :
    weightedCount t (ms :: l) (2 ^ j) (bitCode C) s =
      9 * weightedCount t l (2 ^ (j + 1)) (bitCode C) s +
        if closedCount (bitCode C) ms s ≤ t then
          weightedCount t l (2 ^ (j + 1)) (bitCode (insert j C)) (closedCount (bitCode C) ms s)
        else 0 := by
  have hins : bitCode (insert j C) = Nat.add (bitCode C) (2 ^ j) := by
    rw [Finset.equivBitIndices_symm_apply, Finset.sum_insert hj, add_comm, Nat.add_eq,
      Finset.equivBitIndices_symm_apply]
  simp only [hins, pow_succ', weightedCount, List.foldr_cons, Bool.cond_eq_ite, Nat.ble_eq,
    Nat.add_eq, Nat.mul_eq]

/-- `weightedCount` is the sum of the weights `9 ^ (number of pairs left out)` over the sets of
pairs with exactly `t` triangles that extend `C`. -/
private theorem weightedCount_eq (t : ℕ) (P : List (List (ℕ × ℕ))) (j : ℕ) (C : Finset ℕ) (s : ℕ)
    (hC : ∀ i ∈ C, i < j)
    (hP : ∀ i ps, P[i]? = some ps → ∀ q ∈ ps, q.1 < q.2 ∧ q.2 < j + i) :
    weightedCount t (P.map (·.map pairCode)) (2 ^ j) (bitCode C) s =
      ∑ A ∈ (Finset.Ico j (j + P.length)).powerset,
        if s + closedSum P j (C ∪ A) = t then 9 ^ (P.length - #A) else 0 := by
  induction P generalizing j C s with
  | nil => simp [weightedCount, closedSum, Bool.cond_eq_ite]
  | cons ps P ih =>
    have hj : j ∉ C := fun h ↦ (hC j h).false
    have hps : ∀ q ∈ ps, q.1 < q.2 ∧ q.2 < j := hP 0 ps rfl
    have hP' (i : ℕ) (qs : List (ℕ × ℕ)) (h : P[i]? = some qs) (q : ℕ × ℕ) (hq : q ∈ qs) :
        q.1 < q.2 ∧ q.2 < j + 1 + i := by
      have := hP (i + 1) qs (by simpa using h) q hq
      omega
    have hIco : Finset.Ico j (j + (ps :: P).length) =
        insert j (Finset.Ico (j + 1) (j + 1 + P.length)) := by
      rw [List.length_cons, Finset.insert_Ico_add_one_left_eq_Ico (by omega)]
      congr 1
      omega
    have hA {A : Finset ℕ} (h : A ∈ (Finset.Ico (j + 1) (j + 1 + P.length)).powerset) :
        #A ≤ P.length ∧ ∀ i ∈ A, j < i := by
      rw [Finset.mem_powerset] at h
      exact ⟨by simpa using Finset.card_le_card h, fun i hi ↦ (Finset.mem_Ico.1 (h hi)).1⟩
    rw [List.map_cons, weightedCount_cons t _ _ hj, closedCount_eq C ps fun q hq ↦ (hps q hq).1.ne,
      ih (j + 1) C s (fun i hi ↦ (hC i hi).trans j.lt_succ_self) hP',
      ih (j + 1) (insert j C) _ (by simpa using fun i hi ↦ (hC i hi).le) hP',
      hIco, Finset.sum_powerset_insert (by simp), Finset.mul_sum]
    congr 1
    · -- the pair `j` is left out
      refine Finset.sum_congr rfl fun A h ↦ ?_
      have hjA : j ∉ C ∪ A := by simpa [hj] using fun h' ↦ ((hA h).2 j h').false
      rw [closedSum_cons_of_notMem hjA, List.length_cons, Nat.succ_sub (hA h).1, pow_succ']
      simp
    · -- the pair `j` is chosen; if there are now more than `t` triangles, every term vanishes
      trans ∑ A ∈ (Finset.Ico (j + 1) (j + 1 + P.length)).powerset,
        if s + (ps.countP fun q ↦ q.1 ∈ C ∧ q.2 ∈ C) ≤ t then
          if s + (ps.countP fun q ↦ q.1 ∈ C ∧ q.2 ∈ C) + closedSum P (j + 1) (insert j C ∪ A) = t
            then 9 ^ (P.length - #A) else 0
        else 0
      · split_ifs <;> simp
      refine Finset.sum_congr rfl fun A h ↦ ?_
      have hjA : j ∉ A := fun h' ↦ ((hA h).2 j h').false
      rw [closedSum_cons_union_insert hps (hA h).2, Finset.card_insert_of_notMem hjA,
        List.length_cons, Nat.add_sub_add_right, ← add_assoc]
      split_ifs <;> first | rfl | omega

/-- For each of the `15` pairs of vertices, the couples of lower pairs with which it forms a
triangle. -/
private def closedPairs : List (List (ℕ × ℕ)) :=
  [[], [], [(0, 1)], [], [(0, 3)], [(1, 3), (2, 4)], [], [(0, 6)], [(1, 6), (2, 7)],
    [(3, 6), (4, 7), (5, 8)], [], [(0, 10)], [(1, 10), (2, 11)], [(3, 10), (4, 11), (5, 12)],
    [(6, 10), (7, 11), (8, 12), (9, 13)]]

/-- The numbering of the pairs of six vertices. -/
private def vertexPair (k : ℕ) : Sym2 (Fin 6) :=
  [s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(1, 3), s(2, 3), s(0, 4), s(1, 4), s(2, 4), s(3, 4),
    s(0, 5), s(1, 5), s(2, 5), s(3, 5), s(4, 5)].getD k s(0, 0)

private theorem vertexPair_injOn : Set.InjOn vertexPair (Finset.range 15) := by
  have h : ∀ i ∈ Finset.range 15, ∀ j ∈ Finset.range 15,
      vertexPair i = vertexPair j → i = j := by decide +kernel
  exact fun i hi j hj ↦ h i hi j hj

private theorem image_vertexPair :
    (Finset.range 15).image vertexPair = (⊤ : SimpleGraph (Fin 6)).edgeFinset := by
  decide +kernel

/-- A set of vertices is a clique exactly when all pairs within it are chosen. -/
private theorem isClique_fromEdgeSet_iff {A : Finset ℕ} (hA : A ⊆ Finset.range 15)
    (s : Finset (Fin 6)) :
    (fromEdgeSet (SetLike.coe (A.image vertexPair))).IsClique (SetLike.coe s) ↔
      {k ∈ Finset.range 15 | vertexPair k ∈ s.sym2} ⊆ A := by
  have hd : ∀ k ∈ Finset.range 15, ¬ (vertexPair k).IsDiag := by decide +kernel
  constructor
  · intro h k hk
    obtain ⟨hk, hks⟩ := Finset.mem_filter.1 hk
    have hdk := hd k hk
    have : vertexPair k ∈ A.image vertexPair := by
      induction he : vertexPair k with | mk a b
      rw [he, Finset.mk_mem_sym2_iff] at hks
      rw [he, Sym2.mk_isDiag_iff] at hdk
      exact mod_cast ((fromEdgeSet_adj _).1 (h hks.1 hks.2 hdk)).1
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 this
    exact vertexPair_injOn (hA hj) hk hjk ▸ hj
  · intro h a ha b hb hab
    have : s(a, b) ∈ (Finset.range 15).image vertexPair := by simp [image_vertexPair, hab]
    obtain ⟨k, hk, hke⟩ := Finset.mem_image.1 this
    have hks : vertexPair k ∈ s.sym2 := by
      rw [hke]
      simpa using ⟨ha, hb⟩
    exact (fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2
      (Finset.mem_image.2 ⟨k, h (Finset.mem_filter.2 ⟨hk, hks⟩), hke⟩), hab⟩

/-- The number of triangles of the graph with the pairs `A` as edges. -/
private theorem triangleCount_fromEdgeSet {A : Finset ℕ} (hA : A ⊆ Finset.range 15) :
    (fromEdgeSet (SetLike.coe (A.image vertexPair))).triangleCount = closedSum closedPairs 0 A := by
  classical
  have h1 := (fromEdgeSet (SetLike.coe (A.image vertexPair))).triangleCount_eq_sum_indicator
    (R := ℕ)
  have h2 : ((Finset.univ : Finset (Fin 6)).powersetCard 3).val.map
      (fun s ↦ {k ∈ Finset.range 15 | vertexPair k ∈ s.sym2}) =
      ↑(closedPairs.zipIdx.flatMap fun q ↦ q.1.map fun r ↦ ({r.1, r.2, q.2} : Finset ℕ)) := by
    decide +kernel
  have h3 : (fromEdgeSet (SetLike.coe (A.image vertexPair))).triangleCount =
      ((((Finset.univ : Finset (Fin 6)).powersetCard 3).val.map
        (fun s ↦ {k ∈ Finset.range 15 | vertexPair k ∈ s.sym2})).map
          fun B ↦ if B ⊆ A then 1 else 0).sum := by
    rw [Multiset.map_map]
    refine Eq.trans (by rwa [Nat.cast_id] at h1) (Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [Function.comp_apply, Set.indicator_apply, Pi.one_apply]
    exact if_congr (isClique_fromEdgeSet_iff hA s) rfl rfl
  rw [h3, h2]
  simp only [closedPairs, closedSum, List.countP_cons, List.countP_nil, List.zipIdx_cons,
    List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.append_nil, Multiset.map_coe, Multiset.sum_coe,
    List.sum_cons, List.sum_nil, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    decide_eq_true_eq, Nat.reduceAdd]
  have hand (p q : Prop) [Decidable p] [Decidable q] :
      (if p ∧ q then 1 else 0 : ℕ) = (if p then 1 else 0) * if q then 1 else 0 := by
    split_ifs <;> simp_all
  simp only [hand]
  ring

/-- For `G(6, 1/10)`, the probability of exactly `t` triangles is the weighted count divided by
`10 ^ 15`. -/
private theorem measureReal_map_triangleCount {p : I} (hp : (p : ℝ) = 1 / 10) (t : ℕ) :
    (G(Fin 6, p).map triangleCount).real {t} =
      (weightedCount t (closedPairs.map (·.map pairCode)) 1 0 0 : ℕ) / 10 ^ 15 := by
  classical
  have h := weightedCount_eq t closedPairs 0 ∅ 0 (by simp) (by
    intro i ps h
    have : ∀ x ∈ closedPairs.zipIdx, ∀ q ∈ x.1, q.1 < q.2 ∧ q.2 < 0 + x.2 := by decide
    exact this (ps, i) (List.mk_mem_zipIdx_iff_getElem?.2 h))
  have hlen : closedPairs.length = 15 := rfl
  rw [hlen, zero_add, ← Finset.range_eq_Ico] at h
  simp only [pow_zero, zero_add, Finset.empty_union, Finset.equivBitIndices_symm_apply,
    Finset.sum_empty] at h
  have hinj : Set.InjOn (Finset.image vertexPair) ((Finset.range 15).powerset : Set (Finset ℕ)) :=
    Finset.image_injOn_powerset_of_injOn vertexPair_injOn
  rw [h, map_measureReal_apply .of_discrete .of_discrete, binomialRandom_real_eq_sum_powerset,
    Finset.sum_filter, ← image_vertexPair, Finset.powerset_image, Finset.sum_image hinj,
    Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.mem_powerset] at hA
  have hcard : #A ≤ 15 := by simpa using Finset.card_le_card hA
  rw [Set.mem_preimage, Set.mem_singleton_iff, triangleCount_fromEdgeSet hA,
    Finset.card_image_of_injOn (vertexPair_injOn.mono (Finset.coe_subset.2 hA)), hp]
  split_ifs with ht
  · have hsplit : (10 : ℝ) ^ 15 = 10 ^ #A * 10 ^ (15 - #A) := by
      rw [← pow_add, Nat.add_sub_cancel' hcard]
    have hchoose : (Fintype.card (Fin 6)).choose 2 = 15 := by decide
    rw [hchoose, hsplit, Nat.cast_pow, Nat.cast_ofNat, show (1 - 1 / 10 : ℝ) = 9 / 10 by norm_num,
      div_pow, div_pow, one_pow, div_mul_div_comm, one_mul]
  · simp

/-- The probability that `G(6, 1/10)` has no triangle. -/
theorem measureReal_map_triangleCount_zero {p : I} (hp : (p : ℝ) = 1 / 10) :
    (G(Fin 6, p).map triangleCount).real {0} = 980914834390797 / 10 ^ 15 := by
  have h : weightedCount 0 (closedPairs.map (·.map pairCode)) 1 0 0 = 980914834390797 := by
    decide +kernel
  rw [measureReal_map_triangleCount hp, h]
  norm_num

/-- The probability that `G(6, 1/10)` has exactly one triangle. -/
theorem measureReal_map_triangleCount_one {p : I} (hp : (p : ℝ) = 1 / 10) :
    (G(Fin 6, p).map triangleCount).real {1} = 18235451950020 / 10 ^ 15 := by
  have h : weightedCount 1 (closedPairs.map (·.map pairCode)) 1 0 0 = 18235451950020 := by
    decide +kernel
  rw [measureReal_map_triangleCount hp, h]
  norm_num

/-- The probability that `G(6, 1/10)` has exactly two triangles. -/
theorem measureReal_map_triangleCount_two {p : I} (hp : (p : ℝ) = 1 / 10) :
    (G(Fin 6, p).map triangleCount).real {2} = 802661914350 / 10 ^ 15 := by
  have h : weightedCount 2 (closedPairs.map (·.map pairCode)) 1 0 0 = 802661914350 := by
    decide +kernel
  rw [measureReal_map_triangleCount hp, h]
  norm_num

/-- The total variation distance of the law of the number of triangles of `G(6, 1/10)` from the
Poisson law with the same mean `C(6, 3) / 10 ^ 3 = 1/50` is `0.00274`, to five decimal places. -/
theorem abs_tvDist_triangleCount_sub_lt {p : I} (hp : (p : ℝ) = 1 / 10) :
    |tvDist (G(Fin 6, p).map triangleCount) (poissonMeasure (1 / 50)) - 0.00274| < 0.000005 := by
  have hP (k : ℕ) : (poissonMeasure (1 / 50)).real {k} =
      Real.exp (-(1 / 50)) * (1 / 50) ^ k / k.factorial := by
    rw [poissonMeasure_real_singleton]
    norm_num
  have h0 := measureReal_map_triangleCount_zero hp
  have h1 := measureReal_map_triangleCount_one hp
  have h2 := measureReal_map_triangleCount_two hp
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_one_div_fifty_sub_lt
  -- the difference of the masses at `1` is a lower bound for half the distance
  have hlower := (abs_le.1 (abs_measureReal_sub_le_tvDist_div_two
    (μ := G(Fin 6, p).map triangleCount) (ν := poissonMeasure (1 / 50)) (by simp) {1})).1
  -- the smaller masses at `0`, `1` and `2` are a lower bound for the overlap
  have hupper := tvDist_eq_measureReal_univ_add_sub_two_mul_tsum_min
    (μ := G(Fin 6, p).map triangleCount) (ν := poissonMeasure (1 / 50))
  have hsum : Summable fun k ↦ min ((G(Fin 6, p).map triangleCount).real {k})
      ((poissonMeasure (1 / 50)).real {k}) :=
    (hasSum_measureReal_singleton (poissonMeasure (1 / 50))).summable.of_nonneg_of_le
      (fun _ ↦ le_min measureReal_nonneg measureReal_nonneg) fun _ ↦ min_le_right _ _
  have hle := hsum.sum_le_tsum (Finset.range 3)
    fun _ _ ↦ le_min measureReal_nonneg measureReal_nonneg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, hP, hP, hP,
    min_eq_right, min_eq_left, min_eq_right] at hle
  · rw [h1, hP] at hlower
    simp only [probReal_univ] at hupper
    norm_num at hlo hhi hlower hle hupper ⊢
    rw [abs_lt]
    constructor <;> linarith
  all_goals
    norm_num at hlo hhi ⊢
    linarith

end TriangleCount

end TauCeti.Examples.PoissonExactDistance
