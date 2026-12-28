/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.BranchingRandomWalk.BranchingProperty
public import TauCeti.Probability.BranchingRandomWalk.Intensity
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Data.Fin.PartialProd
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.PartialProd
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# The many-to-one formula for a branching random walk

Let `wₙ(x) = e^{-tx} / m(t)ⁿ` be the weight of a particle at position `x` in generation `n`, and
let `S` be the random walk started at zero whose independent steps have the tilted law
`νₜ(dx) = w₁(x) λ(dx)`, where `λ` is the offspring intensity. The *many-to-one formula*
(`TauCeti.BranchingRandomWalk.lintegral_lintegral_weight_mul_pathMeasure`) says that for every
nonnegative measurable function `F` of `n + 1` positions,

`E[∑_{|u| = n} wₙ(V(u)) F(V(u|₀), …, V(u|ₙ))] = E[F(S₀, …, Sₙ)]`.

The expectation of a sum over all lines of descent, which are strongly dependent, is that of a
functional of a single random walk. The function `F` sees the whole ancestral path, so barriers
and other constraints along the line of descent are allowed. This is how first moments of the
additive martingale, of particles killed below a barrier and of the number of particles in a
half-line are computed.

The formula comes from a one-step recursion that involves neither the parameter `t` nor a
normalisation (`TauCeti.BranchingRandomWalk.lintegral_lintegral_pathMeasure_succ`): integrating
the families of generation `n` first, the expected sum over generation `n + 1` is the expected sum
over generation `n` of an integral against `λ`. The same recursion gives
`E[∑_{|u| = n} e^{-tV(u)}] = m(t)ⁿ` in `[0, ∞]` for **every** real `t`
(`TauCeti.BranchingRandomWalk.lintegral_lintegral_exp_population`). No σ-finiteness of `λ` is
needed: when the number of children has infinite mean, `λ` can give infinite mass to a point.

The weighted formula holds for every `t`. If `m(t) = 0`, families are almost surely empty, and if
`m(t) = ∞`, the weights `wₙ` vanish for `n ≥ 1`; in both cases `νₜ = 0` and both sides are zero for
`n ≥ 1`. It carries information at the admissible parameters, `0 < m(t) < ∞`, where `νₜ` is a
probability measure.

## Main statements

* `TauCeti.BranchingRandomWalk.lintegral_lintegral_pathMeasure_succ`: the one-step recursion.
* `TauCeti.BranchingRandomWalk.setLIntegral_lintegral_pathMeasure_succ`,
  `TauCeti.BranchingRandomWalk.setLIntegral_lintegral_population_succ`: the same recursion on an
  event of the families below generation `n`, as used for conditional expectations given the
  first `n` generations.
* `TauCeti.BranchingRandomWalk.lintegral_lintegral_weight_mul_pathMeasure`: the many-to-one
  formula, with the walk realised as the partial sums of a tuple of law `νₜ^{⊗n}`.
* `TauCeti.BranchingRandomWalk.lintegral_lintegral_weight_mul_pathMeasure_of_iIndepFun`: the same
  formula for the walk with any independent steps of law `νₜ`, on any probability space.
* `TauCeti.BranchingRandomWalk.lintegral_lintegral_pathMeasure_eq_lintegral_div_weight`: the
  formula for the unweighted sum, with the weight moved to the random walk.
* `TauCeti.BranchingRandomWalk.lintegral_lintegral_weight_mul_population`,
  `TauCeti.BranchingRandomWalk.lintegral_lintegral_weight_population`: the formula for functions
  of the endpoint, and the unit mean of the total weight of a generation.
* `TauCeti.BranchingRandomWalk.lintegral_lintegral_exp_population`,
  `TauCeti.BranchingRandomWalk.lintegral_encard_generation`: exponential moments of the population
  and the mean size `E[N]ⁿ` of a generation.

## References

* Z. Shi, *Branching Random Walks*, MAP575 lecture notes, September 2015, Theorem 1.1 (the
  many-to-one formula at a positive parameter).
* B. Mallein, *Extrêmes des processus branchants spatiaux*, habilitation (2023), Lemma 1.28 (the
  formula for functions of the path).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.BranchingRandomWalk

/-! ### Integrating the last family -/

variable {L : Measure Family}

/-- **One step of the conditional first-moment recursion.** On an event `A` of the families
strictly below depth `n`, the expected integral against the path measure of generation `n + 1` is
obtained by appending to each path of generation `n` one more displacement, integrated against the
offspring intensity. The intensity need not be σ-finite. -/
theorem setLIntegral_lintegral_pathMeasure_succ {n : ℕ} {A : Set Environment}
    (hA : MeasurableSet[familyFiltration n] A) {F : (Fin (n + 2) → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω in A, ∫⁻ x, F x ∂pathMeasure (n + 1) ω ∂fieldLaw L =
      ∫⁻ ω in A, ∫⁻ x, ∫⁻ y, F (Fin.snoc x (x (Fin.last n) + y)) ∂intensity L ∂pathMeasure n ω
        ∂fieldLaw L := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  have hG : Measurable fun p : (Fin (n + 1) → ℝ) × ℝ ↦
      F (Fin.snoc p.1 (p.1 (Fin.last n) + p.2)) := by fun_prop
  -- The families of the members of generation `n`, read as the roots of their subtree fields.
  have hH : Measurable (Function.uncurry fun (x : Fin (n + 1) → ℝ) (ω : Environment) ↦
      ∑' i, (ω [] i).elim 0 fun y ↦ F (Fin.snoc x (x (Fin.last n) + y))) := by
    refine Measurable.tsum fun i ↦ ?_
    have h (p : (Fin (n + 1) → ℝ) × Environment) :
        (p.2 [] i).elim 0 (fun y ↦ F (Fin.snoc p.1 (p.1 (Fin.last n) + y))) =
          {f : Family | f i ≠ none}.indicator (fun f ↦ F (Fin.snoc p.1
            (p.1 (Fin.last n) + (f i).getD 0))) (p.2 []) :=
      congrFun (elim_slot_eq_indicator (fun y ↦ F (Fin.snoc p.1 (p.1 (Fin.last n) + y))) i) (p.2 [])
    simp only [h, indicator_apply]
    exact Measurable.ite ((measurableSet_slot i).preimage (by fun_prop))
      (hG.comp (measurable_fst.prodMk ((measurable_getD_slot i).comp (by fun_prop))))
      measurable_const
  have hinner (x : Fin (n + 1) → ℝ) :
      ∫⁻ ω, ∑' i, (ω [] i).elim 0 (fun y ↦ F (Fin.snoc x (x (Fin.last n) + y))) ∂fieldLaw L =
        ∫⁻ y, F (Fin.snoc x (x (Fin.last n) + y)) ∂intensity L := by
    rw [← lintegral_lintegral_population_one
      (g := fun y ↦ F (Fin.snoc x (x (Fin.last n) + y))) (by fun_prop)]
    refine lintegral_congr fun ω ↦ ?_
    rw [population_one, lintegral_sum_measure]
    refine tsum_congr fun i ↦ ?_
    cases ω [] i <;> simp
  have h := setLIntegral_tsum_generation_subtree L hA hH
  simp only [hinner, subtree_apply, List.append_nil] at h
  simp_rw [lintegral_pathMeasure_succ, lintegral_pathMeasure, ← h]
  refine lintegral_congr fun ω ↦ tsum_congr fun u ↦ ?_
  by_cases hu : u ∈ generation n ω
  · simp only [indicator_of_mem hu, path_apply_last ω (mem_generation.1 hu).1]
  · simp only [indicator_of_notMem hu]

/-- **One step of the first-moment recursion.** The expected integral against the path measure of
generation `n + 1` is obtained by appending to each path of generation `n` one more displacement,
integrated against the offspring intensity. The intensity need not be σ-finite. -/
theorem lintegral_lintegral_pathMeasure_succ (n : ℕ) {F : (Fin (n + 2) → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ x, F x ∂pathMeasure (n + 1) ω ∂fieldLaw L =
      ∫⁻ ω, ∫⁻ x, ∫⁻ y, F (Fin.snoc x (x (Fin.last n) + y)) ∂intensity L ∂pathMeasure n ω
        ∂fieldLaw L := by
  simpa using setLIntegral_lintegral_pathMeasure_succ (L := L)
    (MeasurableSet.univ : MeasurableSet[familyFiltration n] univ) hF

/-- **One step of the conditional first-moment recursion at the endpoint.** On an event `A` of the
families strictly below depth `n`, the expected integral against the population of generation
`n + 1` is obtained by displacing each member of generation `n` once more and integrating the
displacement against the offspring intensity. -/
theorem setLIntegral_lintegral_population_succ {n : ℕ} {A : Set Environment}
    (hA : MeasurableSet[familyFiltration n] A) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in A, ∫⁻ x, g x ∂population (n + 1) ω ∂fieldLaw L =
      ∫⁻ ω in A, ∫⁻ x, ∫⁻ y, g (x + y) ∂intensity L ∂population n ω ∂fieldLaw L := by
  simp_rw [lintegral_population_eq_lintegral_pathMeasure]
  simpa using setLIntegral_lintegral_pathMeasure_succ hA
    (hg.comp (measurable_pi_apply (Fin.last (n + 1))))

/-! ### The many-to-one formula -/

/-- **The many-to-one formula.** The expected sum over generation `n` of a nonnegative function of
the ancestral path, each particle being weighted by `wₙ(V(u)) = e^{-tV(u)} / m(t)ⁿ`, is the integral
of that function along the random walk from zero whose `n` steps are independent with the tilted
step law. -/
theorem lintegral_lintegral_weight_mul_pathMeasure [IsProbabilityMeasure L] (t : ℝ) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ x, weight L t n (x (Fin.last n)) * F x ∂pathMeasure n ω ∂fieldLaw L =
      ∫⁻ y, F (Fin.partialSum y) ∂Measure.pi fun _ : Fin n ↦ stepLaw L t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hG : Measurable fun p : (Fin (n + 1) → ℝ) × ℝ ↦
        F (Fin.snoc p.1 (p.1 (Fin.last n) + p.2)) := by fun_prop
    rw [lintegral_lintegral_pathMeasure_succ n (by fun_prop),
      lintegral_pi_partialSum_succ (fun _ ↦ stepLaw L t) hF, ← ih hG.lintegral_prod_right']
    refine lintegral_congr fun ω ↦ lintegral_congr fun x ↦ ?_
    simp only [Fin.snoc_last, weight_add, mul_assoc]
    rw [lintegral_const_mul _ (by fun_prop), stepLaw_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_weight t 1) (by fun_prop)]
    simp only [Pi.mul_apply]

/-- **The many-to-one formula for a random walk.** If `X 0, X 1, …` are independent with the tilted
step law, then the expected weighted sum over generation `n` of a nonnegative function of the
ancestral path is the expectation of that function along the walk `k ↦ X 0 + ⋯ + X (k - 1)`. -/
theorem lintegral_lintegral_weight_mul_pathMeasure_of_iIndepFun [IsProbabilityMeasure L]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : ℝ} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, HasLaw (X j) (stepLaw L t) P) (hind : iIndepFun X P) (n : ℕ)
    {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ x, weight L t n (x (Fin.last n)) * F x ∂pathMeasure n ω ∂fieldLaw L =
      ∫⁻ w, F (fun k ↦ TauCeti.Probability.partialSum X k w) ∂P := by
  have hlaw : HasLaw (fun w (j : Fin n) ↦ X j w) (Measure.pi fun _ : Fin n ↦ stepLaw L t) P :=
    (hind.precomp Fin.val_injective).hasLaw_pi fun j ↦ hX j
  have hsum (w : Ω) : Fin.partialSum (fun j : Fin n ↦ X j w) =
      fun k : Fin (n + 1) ↦ TauCeti.Probability.partialSum X k w :=
    funext fun k ↦ by
      rw [Fin.partialSum_eq_sum_range (X · w), TauCeti.Probability.partialSum_apply]
  rw [lintegral_lintegral_weight_mul_pathMeasure t n hF,
    ← hlaw.lintegral_comp (f := fun y ↦ F (Fin.partialSum y)) (by fun_prop)]
  simp only [hsum]

/-- **The many-to-one formula at the endpoint.** The expected sum over generation `n` of a
nonnegative function of the position, weighted by `wₙ`, is the integral of that function at the
sum of `n` independent steps with the tilted step law. -/
theorem lintegral_lintegral_weight_mul_population [IsProbabilityMeasure L] (t : ℝ) (n : ℕ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, weight L t n x * g x ∂population n ω ∂fieldLaw L =
      ∫⁻ y, g (∑ i, y i) ∂Measure.pi fun _ : Fin n ↦ stepLaw L t := by
  simp_rw [lintegral_population_eq_lintegral_pathMeasure, ← Fin.partialSum_last]
  exact lintegral_lintegral_weight_mul_pathMeasure t n (hg.comp (measurable_pi_apply _))

/-- At an admissible parameter, the total weight `∑_{|u| = n} wₙ(V(u))` of a generation has mean
one. -/
theorem lintegral_lintegral_weight_population [IsProbabilityMeasure L] {t : ℝ}
    (ht : Admissible L t) (n : ℕ) :
    ∫⁻ ω, ∫⁻ x, weight L t n x ∂population n ω ∂fieldLaw L = 1 := by
  have := isProbabilityMeasure_stepLaw ht
  simpa using lintegral_lintegral_weight_mul_population (L := L) t n (g := 1) measurable_one

/-- **The many-to-one formula for unweighted sums.** When `m(t)` is finite, the expected sum over
generation `n` of a nonnegative function of the ancestral path is the integral along the random
walk with the tilted step law of that function divided by the weight `wₙ` of the endpoint. -/
theorem lintegral_lintegral_pathMeasure_eq_lintegral_div_weight [IsProbabilityMeasure L] {t : ℝ}
    (ht : laplace L t ≠ ∞) (n : ℕ) {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ x, F x ∂pathMeasure n ω ∂fieldLaw L =
      ∫⁻ y, F (Fin.partialSum y) / weight L t n (Fin.partialSum y (Fin.last n))
        ∂Measure.pi fun _ : Fin n ↦ stepLaw L t := by
  by_cases hn : n ≠ 0 ∧ laplace L t = 0
  · -- Families are almost surely empty, and both sides vanish.
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.1
    have h0 : intensity L = 0 := laplace_eq_zero_iff.1 hn.2
    have hstep : stepLaw L t = 0 := by simp [stepLaw_def, h0]
    rw [lintegral_lintegral_pathMeasure_succ n hF, Measure.pi_eq_zero_of_eq_zero (k := 0) hstep]
    simp [h0]
  · have hpow : laplace L t ^ n ≠ 0 := by
      rcases n.eq_zero_or_pos with rfl | hpos
      · simp
      · exact pow_ne_zero n fun h ↦ hn ⟨hpos.ne', h⟩
    have htop (x : ℝ) : weight L t n x ≠ ∞ := by
      rw [weight_def]
      exact ENNReal.div_ne_top ENNReal.ofReal_ne_top hpow
    rw [← lintegral_lintegral_weight_mul_pathMeasure t n (F := fun x ↦
      F x / weight L t n (x (Fin.last n))) (by fun_prop)]
    simp_rw [ENNReal.mul_div_cancel (weight_pos ht n _).ne' (htop _)]

/-! ### Exponential moments and generation sizes -/

/-- **Exponential moments of the population.** For every real `t`, admissible or not, the expected
sum of `e^{-tV(u)}` over generation `n` is `m(t)ⁿ`, as an identity in `[0, ∞]`. -/
theorem lintegral_lintegral_exp_population [IsProbabilityMeasure L] (t : ℝ) (n : ℕ) :
    ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (Real.exp (-t * x)) ∂population n ω ∂fieldLaw L =
      laplace L t ^ n := by
  simp_rw [lintegral_population_eq_lintegral_pathMeasure]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lintegral_lintegral_pathMeasure_succ n (by fun_prop), pow_succ, ← ih,
      ← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    rw [laplace_def, ← lintegral_const_mul _ (by fun_prop)]
    simp only [Fin.snoc_last, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- The mean size of generation `n` is the `n`-th power of the mean number of children, as an
identity in `[0, ∞]`. -/
theorem lintegral_encard_generation [IsProbabilityMeasure L] (n : ℕ) :
    ∫⁻ ω, ((generation n ω).encard : ℝ≥0∞) ∂fieldLaw L =
      (∫⁻ f, (numChildren f : ℝ≥0∞) ∂L) ^ n := by
  rw [← laplace_zero, ← lintegral_lintegral_exp_population]
  refine lintegral_congr fun ω ↦ ?_
  rw [lintegral_population_eq_lintegral_pathMeasure, ← pathMeasure_univ]
  simp

end TauCeti.BranchingRandomWalk
