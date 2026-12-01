/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Probability.MarkovChain.Period
import TauCeti.Probability.MarkovChain.Convergence
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Invariant

/-!
# The lazy symmetric walk on the integers

`lazyIntegerWalk` stays at `x` with probability `1 / 2` and moves to each of `x - 1` and `x + 1`
with probability `1 / 4`. Its step is `B - 1` for a binomial variable `B` with two trials of
success probability `1 / 2`, so its time-`n` transition law is the image of the binomial law with
`2 * n` trials under `k ↦ x + k - n`:

```text
(lazyIntegerWalk ^ n) x {x + k - n} = C(2n, k) / 4 ^ n.
```

Unlike the symmetric nearest-neighbour walk `integerWalk`, which has period two, the lazy walk
is aperiodic, since it stays put with positive probability. It is irreducible, and it has no
invariant probability: its row is the average of the point mass and the row of the symmetric
walk, so a finite invariant measure of the lazy walk is invariant for the symmetric walk, hence
zero. It is therefore an irreducible aperiodic chain without an invariant probability, and by
`ProbabilityTheory.Kernel.tendsto_pow_comp_apply_singleton_of_not_exists_invariant` the mass
`((lazyIntegerWalk ^ n) ∘ₘ ν) {y}` tends to zero for every initial probability `ν` and every `y`
(`TauCeti.Probability.tendsto_lazyIntegerWalk_pow_comp_apply_singleton`). The time-`n` laws are
probability measures, so this pointwise decay is not convergence in total variation to the zero
measure: their total variation distance to it is always one
(`TauCeti.Probability.tvDist_lazyIntegerWalk_pow_comp_zero`).

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §§1.6–1.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace TauCeti.Probability

/-- The lazy symmetric walk on `ℤ`: from `x` it stays at `x` with probability `1 / 2` and moves
to each of `x - 1` and `x + 1` with probability `1 / 4`. -/
def lazyIntegerWalk : Kernel ℤ ℤ :=
  Kernel.ofFunOfCountable fun x =>
    (4 : ℝ≥0∞)⁻¹ • Measure.dirac (x - 1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac (x + 1)

/-- A row of the lazy walk, as a combination of three point masses. -/
theorem lazyIntegerWalk_apply (x : ℤ) :
    lazyIntegerWalk x = (4 : ℝ≥0∞)⁻¹ • Measure.dirac (x - 1) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac x + (4 : ℝ≥0∞)⁻¹ • Measure.dirac (x + 1) := (rfl)

/-- The step of the lazy walk is `B - 1` for a binomial variable `B` with two trials of success
probability `1 / 2`. -/
theorem lazyIntegerWalk_apply_eq_map_binomial (x : ℤ) :
    lazyIntegerWalk x =
      (binomial 2 ⟨1 / 2, by norm_num, by norm_num⟩).map (fun k : ℕ => x + k - 1) := by
  rw [binomial_eq_sum_dirac, Measure.map_finset_sum .of_discrete,
    show Finset.Iic 2 = {0, 1, 2} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Measure.map_smul _ AEMeasurable.of_discrete,
    Measure.map_dirac' Measurable.of_discrete]
  norm_num [ENNReal.ofReal_div_of_pos, lazyIntegerWalk_apply, add_assoc,
    show x + 2 - 1 = x + 1 by ring]

instance : IsMarkovKernel lazyIntegerWalk :=
  ⟨fun x => by rw [lazyIntegerWalk_apply_eq_map_binomial]; infer_instance⟩

/-- The lazy walk stays put with probability `1 / 2`. -/
@[simp]
theorem lazyIntegerWalk_apply_self (x : ℤ) : lazyIntegerWalk x {x} = 2⁻¹ := by
  simp [lazyIntegerWalk_apply]

/-- The lazy walk moves right with probability `1 / 4`. -/
@[simp]
theorem lazyIntegerWalk_apply_add_one (x : ℤ) : lazyIntegerWalk x {x + 1} = 4⁻¹ := by
  simp [lazyIntegerWalk_apply]
  omega

/-- The lazy walk moves left with probability `1 / 4`. -/
@[simp]
theorem lazyIntegerWalk_apply_sub_one (x : ℤ) : lazyIntegerWalk x {x - 1} = 4⁻¹ := by
  simp [lazyIntegerWalk_apply]
  omega

/-- A row of the lazy walk is the average of the point mass at `x` and the row of the symmetric
nearest-neighbour walk: with probability `1 / 2` the lazy walk stays put, and otherwise it takes
a step of the symmetric walk. -/
theorem lazyIntegerWalk_apply_eq_add_integerWalk (x : ℤ) :
    lazyIntegerWalk x = (2 : ℝ≥0∞)⁻¹ • Measure.dirac x +
      (2 : ℝ≥0∞)⁻¹ • integerWalk ⟨1 / 2, by norm_num, by norm_num⟩ x := by
  have hp : unitInterval.toNNReal ⟨1 / 2, by norm_num, by norm_num⟩ = 2⁻¹ := by
    ext; simp
  have hq : unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num, by norm_num⟩) =
      2⁻¹ := by
    ext; norm_num
  have h4 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  simp only [lazyIntegerWalk_apply, integerWalk_apply, bernoulliMeasure_def, hp, hq,
    ENNReal.smul_def, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, smul_add, smul_smul, h4]
  abel

/-- After `n` steps from `x`, the position of the lazy walk is distributed as `x + B - n`, where
`B` is binomial with `2 * n` trials of success probability `1 / 2`. -/
theorem lazyIntegerWalk_pow_apply (n : ℕ) (x : ℤ) :
    (lazyIntegerWalk ^ n) x =
      (binomial (2 * n) ⟨1 / 2, by norm_num, by norm_num⟩).map
        (fun k : ℕ => x + k - n) := by
  induction n generalizing x with
  | zero => simp [Kernel.one_def, Kernel.id_apply, binomial_zero]
  | succ n ih =>
    -- Chapman–Kolmogorov adds one step, just as convolution adds two binomial trials.
    rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply, ih, Nat.add_comm 1 n,
      show 2 * (n + 1) = 2 * n + 2 by ring]
    apply Measure.ext_of_lintegral
    intro f hf
    rw [Measure.lintegral_bind lazyIntegerWalk.aemeasurable hf.aemeasurable,
      lintegral_map (by fun_prop) Measurable.of_discrete,
      ← binomial_conv_binomial (2 * n) 2,
      lintegral_map hf Measurable.of_discrete,
      Measure.lintegral_conv Measurable.of_discrete]
    refine lintegral_congr fun k => ?_
    rw [lazyIntegerWalk_apply_eq_map_binomial, lintegral_map hf Measurable.of_discrete]
    refine lintegral_congr fun j => ?_
    congr 1
    push_cast
    ring

/-- A transition of the lazy walk to `x + k - n` in `n` steps has probability
`C(2n, k) / 4 ^ n`. This also covers `k > 2 * n`, when the binomial coefficient vanishes. -/
theorem lazyIntegerWalk_pow_apply_singleton (n k : ℕ) (x : ℤ) :
    (lazyIntegerWalk ^ n) x {x + k - n} =
      ENNReal.ofReal (((2 * n).choose k : ℝ) / 4 ^ n) := by
  rw [lazyIntegerWalk_pow_apply, Measure.map_apply Measurable.of_discrete
    (measurableSet_singleton _)]
  have hpre : (fun j : ℕ => x + (j : ℤ) - n) ⁻¹' {x + (k : ℤ) - n} = {k} := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [hpre, binomial_singleton]
  congr 1
  rcases le_or_gt k (2 * n) with hk | hk
  · dsimp only
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk,
      one_div_pow, pow_mul]
    norm_num [div_eq_mul_inv]
  · simp [Nat.choose_eq_zero_of_lt hk]

/-- A state not of the form `x + k - n`, with `0 ≤ k ≤ 2 * n`, has zero transition mass: in `n`
steps the lazy walk moves by at most `n` in either direction. -/
theorem lazyIntegerWalk_pow_apply_singleton_eq_zero (n : ℕ) (x y : ℤ)
    (hy : ¬ ∃ k : ℕ, k ≤ 2 * n ∧ y = x + k - n) :
    (lazyIntegerWalk ^ n) x {y} = 0 := by
  rw [lazyIntegerWalk_pow_apply, Measure.map_apply Measurable.of_discrete
    (measurableSet_singleton y)]
  apply measure_mono_null (t := {k : ℕ | 2 * n < k})
  · intro k hk
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
    exact lt_of_not_ge fun hkn => hy ⟨k, hkn, hk.symm⟩
  · have h := ae_le_of_hasLaw_binomial
      (HasLaw.id (μ := binomial (2 * n) ⟨1 / 2, by norm_num, by norm_num⟩))
    simpa only [ae_iff, Set.compl_ofPred, id_eq, not_le] using h

/-- The lazy walk is irreducible: it reaches `y` from `x` in `|y - x|` steps. -/
instance : Kernel.IsIrreducible Measure.count lazyIntegerWalk := by
  refine Kernel.isIrreducible_count_iff_forall_reaches.mpr fun x y => ?_
  obtain ⟨n, k, hk, rfl⟩ : ∃ n k : ℕ, k ≤ 2 * n ∧ y = x + k - n := by
    rcases le_total x y with hxy | hxy
    · exact ⟨(y - x).toNat, 2 * (y - x).toNat, le_rfl, by omega⟩
    · exact ⟨(x - y).toNat, 0, Nat.zero_le _, by omega⟩
  refine (Kernel.reaches_def _ _).mpr ⟨n, ?_⟩
  rw [lazyIntegerWalk_pow_apply_singleton]
  exact ENNReal.ofReal_pos.mpr (div_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (by positivity))

/-- The lazy walk is aperiodic, since it stays put with positive probability. -/
theorem lazyIntegerWalk_isAperiodic : lazyIntegerWalk.IsAperiodic :=
  Kernel.isAperiodic_iff.mpr fun x => Kernel.period_eq_one_of_pos_apply (by simp)

end TauCeti.Probability

namespace ProbabilityTheory.Kernel.Invariant

open TauCeti.Probability

/-- Every finite invariant measure of the lazy walk is zero. Such a measure is invariant for the
symmetric nearest-neighbour walk, whose finite invariant measures vanish. -/
theorem eq_zero_of_lazyIntegerWalk {μ : Measure ℤ} [IsFiniteMeasure μ]
    (hμ : lazyIntegerWalk.Invariant μ) : μ = 0 := by
  refine eq_zero_of_integerWalk (p := ⟨1 / 2, by norm_num, by norm_num⟩) ?_
  ext s hs
  have h := congrArg (· s) hμ.def
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)] at h ⊢
  simp_rw [lazyIntegerWalk_apply_eq_add_integerWalk, add_apply, smul_apply,
    smul_eq_mul] at h
  rw [lintegral_add_left (measurable_of_countable _), lintegral_const_mul _
    (measurable_of_countable _), lintegral_const_mul _ (measurable_of_countable _)] at h
  rw [← Measure.bind_apply hs (measurable_of_countable _).aemeasurable, Measure.bind_dirac] at h
  -- `h` reads `2⁻¹ * μ s + 2⁻¹ * ∫⁻ x, W x s ∂μ = μ s`; cancel the finite mass `2⁻¹ * μ s`.
  have hfin : 2⁻¹ * μ s ≠ ⊤ := ENNReal.mul_ne_top (by simp) (measure_ne_top μ s)
  conv_rhs at h => rw [← one_mul (μ s), ← ENNReal.inv_two_add_inv_two, add_mul]
  exact (ENNReal.mul_right_inj (by simp) (by simp)).mp ((ENNReal.add_right_inj hfin).mp h)

end ProbabilityTheory.Kernel.Invariant

namespace TauCeti.Probability

/-- The lazy walk admits no invariant probability measure. -/
theorem lazyIntegerWalk_not_invariant_of_isProbabilityMeasure (μ : Measure ℤ)
    [IsProbabilityMeasure μ] : ¬ lazyIntegerWalk.Invariant μ := fun hμ =>
  IsProbabilityMeasure.ne_zero μ hμ.eq_zero_of_lazyIntegerWalk

/-- **Decay of the lazy walk.** From every initial probability, the probability that the lazy
walk is at a fixed state at time `n` tends to zero. The lazy walk is irreducible and aperiodic
with no invariant probability. -/
theorem tendsto_lazyIntegerWalk_pow_comp_apply_singleton (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (y : ℤ) : Tendsto (fun n : ℕ => ((lazyIntegerWalk ^ n) ∘ₘ ν) {y}) atTop (𝓝 0) :=
  lazyIntegerWalk.tendsto_pow_comp_apply_singleton_of_not_exists_invariant
    lazyIntegerWalk_isAperiodic
    (fun ⟨π, _, hπ⟩ => lazyIntegerWalk_not_invariant_of_isProbabilityMeasure π hπ) ν y

/-- The time-`n` laws of the lazy walk stay at total variation distance one from the zero measure,
so the pointwise decay of `tendsto_lazyIntegerWalk_pow_comp_apply_singleton` is not convergence
in total variation. -/
theorem tvDist_lazyIntegerWalk_pow_comp_zero (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    tvDist ((lazyIntegerWalk ^ n) ∘ₘ ν) 0 = 1 := by
  simp [tvDist_zero_right]

end TauCeti.Probability
