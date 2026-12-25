/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Mixing
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Composition.Power

/-!
# The Dobrushin coefficient of a Markov kernel

`Kernel.dobrushinCoeff` is the one-step instance of `Kernel.tvBetweenStarts`, a conditional
supremum that is zero for unbounded row distances.
`Kernel.tvBetweenStarts_one_eq_zero_iff` characterizes finite kernels with identical rows.
`Kernel.dobrushinCoeff_eq_one_sub_iInf_sum_min` is the row-overlap formula: on a nonempty finite
state space the coefficient of a Markov kernel is one minus the least overlap
`∑ z, min (κ x {z}) (κ y {z})` of two rows. `Kernel.dobrushinCoeff_one` gives the value `1` of the
identity kernel on at least two states.
Explicit values: with measurable singletons, a deterministic kernel that separates two states has
coefficient `1` (`Kernel.dobrushinCoeff_deterministic_eq_one_of_ne`); and on a space with
measurable singletons and at least two states, a kernel whose row at `x` is `a • δ_x + b • ρ`, for
finite `ρ` and `b`, has coefficient `a.toReal`
(`Kernel.dobrushinCoeff_eq_of_apply_eq_smul_dirac_add_smul`); an example is the lazy kernel
`(1 - ε) δ_x + ε ρ`, with coefficient `1 - ε`.
`Kernel.dobrushinCoeff_le_one_sub_sum_iInf` bounds the coefficient by
one minus the sum of the common singleton masses on a finite state space, and
`Kernel.dobrushinCoeff_eq_one_sub_sum_iInf_of_apply_eq_smul_dirac_add_smul` shows that the lazy
kernels attain this bound.
`Kernel.dobrushinCoeff_eq_iSup` gives the supremum directly in terms of the one-step rows.
`Kernel.dobrushinCoeff_comp_le` bounds the coefficient of `η ∘ₖ κ` by the product of their
coefficients when `κ` is Markov and `η` is finite, on a finite state space with measurable
singletons. `Kernel.dobrushinCoeff_list_prod_le` extends the bound to lists of Markov kernels.
On any measurable space, `Kernel.dobrushinCoeff_le_one_sub_of_le_measureReal_singleton` bounds the
coefficient by `1 - η` when every row gives mass at least `η` to one common state.

**Doeblin's bound** `Kernel.tvToStationary_le_of_minorization`: on a finite state space, if every
row of `κ ^ N` dominates `ε π` for an invariant probability measure `π`, then the distance to
stationarity after `n` steps is at most `(1 - ε) ^ (n / N)`. By the bound on the coefficient of
`κ ^ N` above, the distance between starts after `N` steps is at most `1 - ε`, and it is
submultiplicative. `Kernel.tendsto_tvToStationary_of_minorization` deduces convergence to
stationarity, uniformly in the initial state, when `0 < ε`.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Memorandum UCB/ERL M85/23, University of California, Berkeley, 1985,
  Definition 4.2, p. 17.
* G. Winkler, *Image Analysis, Random Fields and Markov Chain Monte Carlo Methods*, 2nd ed.,
  Springer, 2003, Lemma 4.3.1, p. 84, and Theorem 4.3.1, p. 85.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- The Dobrushin coefficient is the supremum of half the distances between pairs of rows. -/
theorem dobrushinCoeff_eq_iSup (κ : Kernel α α) :
    κ.dobrushinCoeff = ⨆ z : α × α, tvDist (κ z.1) (κ z.2) / 2 := by
  simpa only [pow_one] using κ.tvBetweenStarts_def 1

/-- On a space with at least two points and measurable singletons, the identity kernel has
Dobrushin coefficient `1`: its rows at two distinct points are disjoint point masses. -/
@[simp] theorem dobrushinCoeff_one [Nontrivial α] [MeasurableSingletonClass α] :
    (1 : Kernel α α).dobrushinCoeff = 1 := by
  simpa using ((1 : Kernel α α).tvBetweenStarts_eq_dobrushinCoeff_pow 0).symm.trans
    (tvBetweenStarts_zero _)

/-- **The row-overlap formula** (Mitra–Romeo–Sangiovanni-Vincentelli, Definition 4.2). On a
nonempty finite space with measurable singletons, the Dobrushin coefficient of a Markov kernel is
one minus the least overlap `∑ z, min (κ x {z}) (κ y {z})` of two of its rows. -/
theorem dobrushinCoeff_eq_one_sub_iInf_sum_min [Fintype α] [Nonempty α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] :
    κ.dobrushinCoeff = 1 - ⨅ p : α × α, ∑ z, min ((κ p.1).real {z}) ((κ p.2).real {z}) := by
  set s : α × α → ℝ := fun p ↦ ∑ z, min ((κ p.1).real {z}) ((κ p.2).real {z})
  have hrow (p : α × α) : tvDist (κ p.1) (κ p.2) / 2 = 1 - s p := by
    rw [tvDist_eq_measureReal_univ_add_sub_two_mul_tsum_min, tsum_fintype, probReal_univ,
      probReal_univ]
    ring
  simp only [dobrushinCoeff_eq_iSup, hrow]
  -- The antitone continuous map `1 - ·` sends the infimum of `s` to the supremum of `1 - s`.
  exact (Antitone.map_ciInf_of_continuousAt (f := fun r : ℝ ↦ 1 - r) (by fun_prop)
    (fun _ _ h ↦ sub_le_sub_left h 1) (Set.finite_range s).bddBelow).symm

/-- With measurable singletons, a deterministic kernel that sends two states to distinct states
has Dobrushin coefficient one: the two rows are point masses at distinct states. -/
theorem dobrushinCoeff_deterministic_eq_one_of_ne [MeasurableSingletonClass α] {f : α → α}
    (hf : Measurable f) {x y : α} (hxy : f x ≠ f y) :
    (Kernel.deterministic f hf).dobrushinCoeff = 1 := by
  refine le_antisymm tvBetweenStarts_le_one (le_trans ?_
    ((deterministic f hf).tvDist_pow_apply_div_two_le_tvBetweenStarts_of_isFiniteKernel x y))
  rw [pow_one, deterministic_apply, deterministic_apply, tvDist_dirac_left,
    Measure.dirac_real_apply, Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hxy.symm)]
  norm_num

/-- With measurable singletons and at least two states, a kernel that stays put with weight `a`
and otherwise moves to the finite law `ρ` with finite weight `b`, that is whose row at `x` is
`a • δ_x + b • ρ`, has Dobrushin coefficient `a.toReal`. For finite `a`, the rows at `x ≠ y` differ
by `a • (δ_x - δ_y)`; for `a = ∞` the coefficient is `0`, because the rows are infinite measures.
For `a = 1 - ε` and `b = ε` with `0 ≤ ε ≤ 1` and a probability measure `ρ`,
this is the lazy kernel `(1 - ε) δ_x + ε ρ`, with coefficient `1 - ε`. -/
theorem dobrushinCoeff_eq_of_apply_eq_smul_dirac_add_smul [MeasurableSingletonClass α]
    [Nontrivial α] {κ : Kernel α α} {a b : ℝ≥0∞} {ρ : Measure α} [IsFiniteMeasure ρ]
    (hb : b ≠ ∞) (hκ : ∀ x, κ x = a • Measure.dirac x + b • ρ) :
    κ.dobrushinCoeff = a.toReal := by
  have := ρ.smul_finite hb
  -- Two distinct rows differ by `a • (δ_x - δ_y)`, at total variation distance `2 a`.
  have hrow {x y : α} (hxy : x ≠ y) : tvDist (κ x) (κ y) / 2 = a.toReal := by
    rw [hκ, hκ, tvDist_add_right, tvDist_smul, tvDist_dirac_left, Measure.dirac_real_apply,
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hxy.symm)]
    ring
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  refine le_antisymm ?_ ?_
  · rw [dobrushinCoeff_eq_iSup]
    refine Real.iSup_le (fun z ↦ ?_) ENNReal.toReal_nonneg
    rcases eq_or_ne z.1 z.2 with h | h
    · simp [h]
    · exact (hrow h).le
  · rcases eq_or_ne a ∞ with rfl | ha
    · exact ENNReal.toReal_top ▸ tvBetweenStarts_nonneg
    -- Every row has total mass `a + b * ρ univ`.
    have : IsFiniteKernel κ := ⟨⟨a + b * ρ Set.univ, by finiteness, fun x ↦ by simp [hκ x]⟩⟩
    simpa only [hrow hxy, pow_one] using
      κ.tvDist_pow_apply_div_two_le_tvBetweenStarts_of_isFiniteKernel (t := 1) x y

/-- On a finite space with measurable singletons, if each row has mass at most one, the
Dobrushin coefficient is at most one minus the sum of the least singleton mass in each column. -/
theorem dobrushinCoeff_le_one_sub_sum_iInf [Fintype α] [MeasurableSingletonClass α]
    (κ : Kernel α α) (hκ : ∀ x, κ x Set.univ ≤ 1) :
    κ.dobrushinCoeff ≤ 1 - ∑ z : α, ⨅ x : α, (κ x).real {z} := by
  have (x : α) : IsFiniteMeasure (κ x) := ⟨(hκ x).trans_lt ENNReal.one_lt_top⟩
  have hmin (z x : α) : (⨅ a : α, (κ a).real {z}) ≤ (κ x).real {z} :=
    ciInf_le (Set.finite_range _).bddBelow x
  have hsum (x : α) : ∑ z : α, (κ x).real {z} ≤ 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ]
    exact (ENNReal.toReal_le_toReal (measure_ne_top (κ x) _) ENNReal.one_ne_top).2 (hκ x)
  rw [dobrushinCoeff_eq_iSup]
  refine Real.iSup_le (fun ⟨x, y⟩ ↦ ?_) ?_
  · have hrow :
        (∑ z : α, |(κ x).real {z} - (κ y).real {z}|) ≤
          ∑ z : α, ((κ x).real {z} + (κ y).real {z} - 2 * ⨅ a : α, (κ a).real {z}) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      exact abs_le.mpr ⟨by linarith [hmin z x], by linarith [hmin z y]⟩
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hrow
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
    linarith [hsum x, hsum y]
  · rcases isEmpty_or_nonempty α with h | ⟨⟨x⟩⟩
    · simp
    · exact sub_nonneg.mpr ((Finset.sum_le_sum fun z _ ↦ hmin z x).trans (hsum x))

/-- If every row of `κ` gives mass at least `η` to one common state `z`, and each row has mass at
most one, then the Dobrushin coefficient of `κ` is at most `1 - η`. The state space is an arbitrary
measurable space. -/
theorem dobrushinCoeff_le_one_sub_of_le_measureReal_singleton (κ : Kernel α α)
    (hκ : ∀ x, κ x Set.univ ≤ 1) {z : α} {η : ℝ} (hη : ∀ x, η ≤ (κ x).real {z}) :
    κ.dobrushinCoeff ≤ 1 - η := by
  have (x : α) : IsFiniteMeasure (κ x) := ⟨(hκ x).trans_lt ENNReal.one_lt_top⟩
  have : Nonempty α := ⟨z⟩
  rw [dobrushinCoeff_eq_iSup]
  refine ciSup_le fun ⟨x, y⟩ ↦ ?_
  -- On each side of a Hahn decomposition only one row exceeds the other, and `z` lies on one side.
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition (κ x) (κ y)
  have hmass (w : α) : (κ w).real s + (κ w).real sᶜ ≤ 1 := by
    rw [measureReal_add_measureReal_compl hs.measurableSet]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hκ w)
  have hz {t : Set α} (ht : z ∈ t) (w : α) : η ≤ (κ w).real t :=
    (hη w).trans (measureReal_mono (Set.singleton_subset_iff.2 ht))
  rw [hs.tvDist_eq]
  by_cases h : z ∈ s
  · linarith [hmass x, hmass y, hz h x, hz h y,
      measureReal_nonneg (μ := κ x) (s := sᶜ), measureReal_nonneg (μ := κ y) (s := sᶜ)]
  · linarith [hmass x, hmass y, hz (Set.mem_compl h) x, hz (Set.mem_compl h) y,
      measureReal_nonneg (μ := κ x) (s := s), measureReal_nonneg (μ := κ y) (s := s)]

/-- On a finite space with measurable singletons and at least two states, the column-minimum bound
`Kernel.dobrushinCoeff_le_one_sub_sum_iInf` is attained by a kernel whose row at `x` is
`a • δ_x + b • ρ`, for weights `a + b = 1` and a probability measure `ρ`: the least entry of column
`z` is `b ρ{z}`, taken at any state other than `z`, so the bound is `1 - b = a`. -/
theorem dobrushinCoeff_eq_one_sub_sum_iInf_of_apply_eq_smul_dirac_add_smul [Fintype α]
    [MeasurableSingletonClass α] [Nontrivial α] {κ : Kernel α α} {a b : ℝ≥0∞} {ρ : Measure α}
    [IsProbabilityMeasure ρ] (hab : a + b = 1) (hκ : ∀ x, κ x = a • Measure.dirac x + b • ρ) :
    κ.dobrushinCoeff = 1 - ∑ z : α, ⨅ x : α, (κ x).real {z} := by
  have ha : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  have hcol (z : α) : ⨅ x : α, (κ x).real {z} = b.toReal * ρ.real {z} := by
    have hval (x : α) :
        (κ x).real {z} = a.toReal * (Measure.dirac x).real {z} + b.toReal * ρ.real {z} := by
      have := ρ.smul_finite hb
      have := (Measure.dirac x).smul_finite ha
      rw [hκ, measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
        measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
    obtain ⟨y, hy⟩ := exists_ne z
    refine le_antisymm ((ciInf_le (Set.finite_range _).bddBelow y).trans_eq ?_)
      (le_ciInf fun x ↦ ?_)
    · rw [hval, Measure.dirac_real_apply, Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hy),
        mul_zero, zero_add]
    · rw [hval]
      exact le_add_of_nonneg_left (mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg)
  have hab' : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha hb, hab, ENNReal.toReal_one]
  rw [Finset.sum_congr rfl fun z _ ↦ hcol z, ← Finset.mul_sum, sum_measureReal_singleton,
    Finset.coe_univ, probReal_univ, mul_one,
    dobrushinCoeff_eq_of_apply_eq_smul_dirac_add_smul hb hκ]
  linarith

/-- On a finite state space with measurable singletons, the Dobrushin coefficient of the
product of a list of Markov kernels is at most the product of their coefficients.
In the kernel product, the last entry acts first. -/
theorem dobrushinCoeff_list_prod_le [Finite α] [MeasurableSingletonClass α]
    {ks : List (Kernel α α)} (hks : ∀ κ ∈ ks, IsMarkovKernel κ) :
    ks.prod.dobrushinCoeff ≤ (ks.map dobrushinCoeff).prod := by
  induction ks with
  | nil =>
    simp only [List.prod_nil, List.map_nil]
    have : IsMarkovKernel (1 : Kernel α α) :=
      mem_markovSubmonoid.mp (markovSubmonoid α).one_mem
    exact tvBetweenStarts_le_one
  | cons η ks ih =>
    have : IsMarkovKernel η := hks η List.mem_cons_self
    have htail : ∀ κ ∈ ks, IsMarkovKernel κ := fun κ hκ ↦ hks κ (List.mem_cons_of_mem _ hκ)
    have : IsMarkovKernel ks.prod := mem_markovSubmonoid.mp
      (Submonoid.list_prod_mem (s := markovSubmonoid α) fun κ hκ ↦
        mem_markovSubmonoid.mpr (htail κ hκ))
    simp only [List.prod_cons, List.map_cons]
    rw [mul_def, mul_comm η.dobrushinCoeff]
    exact (ks.prod.dobrushinCoeff_comp_le η).trans
      (mul_le_mul_of_nonneg_right (ih htail) tvBetweenStarts_nonneg)

section Doeblin

variable [Finite α] [MeasurableSingletonClass α] {κ : Kernel α α} [IsMarkovKernel κ]
  {π : Measure α} [IsProbabilityMeasure π] {N : ℕ} {ε : ℝ}

/-- Under the minorization `ε π ≤ (κ ^ N) x` of every row, the distance between starts after
`N` steps is at most `1 - ε`: all rows share the common part `ε π`. -/
theorem tvBetweenStarts_le_one_sub_of_minorization
    (hmin : ∀ x y, ε * π.real {y} ≤ ((κ ^ N) x).real {y}) : κ.tvBetweenStarts N ≤ 1 - ε := by
  have := Fintype.ofFinite α
  have : Nonempty α := nonempty_of_isProbabilityMeasure π
  have hsum : ε ≤ ∑ z : α, ⨅ x : α, ((κ ^ N) x).real {z} := by
    calc ε = ∑ z : α, ε * π.real {z} := by
          rw [← Finset.mul_sum, sum_measureReal_singleton, Finset.coe_univ, probReal_univ,
            mul_one]
      _ ≤ _ := Finset.sum_le_sum fun z _ ↦ le_ciInf fun x ↦ hmin x z
  rw [tvBetweenStarts_eq_dobrushinCoeff_pow]
  linarith [(κ ^ N).dobrushinCoeff_le_one_sub_sum_iInf fun x ↦ prob_le_one]

/-- **Doeblin's bound** (Winkler, Lemma 4.3.1 and Theorem 4.3.1). Let `π` be an invariant
probability measure of a Markov kernel `κ` on a finite state space. If every row of `κ ^ N`
dominates `ε π`, then the distance to stationarity after `n` steps is at most
`(1 - ε) ^ (n / N)`. For `N = 0` (where `n / 0 = 0`) and for `ε ≤ 0` the bound is at least `1`,
and the minorization forces `ε ≤ 1`. -/
theorem tvToStationary_le_of_minorization (hπ : κ.Invariant π)
    (hmin : ∀ x y, ε * π.real {y} ≤ ((κ ^ N) x).real {y}) (n : ℕ) :
    κ.tvToStationary π n ≤ (1 - ε) ^ (n / N) :=
  calc κ.tvToStationary π n ≤ κ.tvBetweenStarts n := tvToStationary_le_tvBetweenStarts κ hπ
    _ ≤ κ.tvBetweenStarts (n / N * N) := tvBetweenStarts_antitone (Nat.div_mul_le_self n N)
    _ ≤ κ.tvBetweenStarts N ^ (n / N) := tvBetweenStarts_mul_le _
    _ ≤ (1 - ε) ^ (n / N) := pow_le_pow_left₀ tvBetweenStarts_nonneg
          (tvBetweenStarts_le_one_sub_of_minorization hmin) _

/-- **Convergence under a minorization.** Let `π` be an invariant probability measure of a Markov
kernel `κ` on a finite state space. If for some `N` and `0 < ε` every row of `κ ^ N` dominates
`ε π`, then the distance to stationarity tends to zero: the laws of the chain converge to `π` in
total variation, uniformly in the initial state. -/
theorem tendsto_tvToStationary_of_minorization (hπ : κ.Invariant π) (hε : 0 < ε)
    (hmin : ∀ x y, ε * π.real {y} ≤ ((κ ^ N) x).real {y}) :
    Tendsto (κ.tvToStationary π) atTop (𝓝 0) := by
  have hD := tvBetweenStarts_le_one_sub_of_minorization hmin
  rcases eq_or_ne N 0 with rfl | hN
  · -- For `N = 0` the distance between distinct starts is `1 > 1 - ε`, so there is one state.
    have : Subsingleton α := not_nontrivial_iff_subsingleton.1 fun _ ↦ by
      rw [tvBetweenStarts_zero] at hD
      linarith
    have h0 : κ.tvToStationary π = fun _ ↦ 0 := funext (tvToStationary_of_subsingleton κ π)
    exact h0 ▸ tendsto_const_nhds
  -- The common part `ε π` of the rows has mass at most one.
  have hε₁ : ε ≤ 1 := by linarith [tvBetweenStarts_nonneg (κ := κ) (t := N)]
  have hpow : Tendsto (fun n : ℕ ↦ (1 - ε) ^ (n / N)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (Nat.tendsto_div_const_atTop hN)
  exact squeeze_zero (fun _ ↦ tvToStationary_nonneg)
    (tvToStationary_le_of_minorization hπ hmin) hpow

end Doeblin

end ProbabilityTheory.Kernel
