/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.RandomWalk.DomainOfAttraction
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LevyProcesses.Cauchy
import TauCeti.Probability.LevyProcesses.FirstPassage
import TauCeti.Probability.Process.SkorokhodSpace.Tight

/-!
# Examples of random walks in a domain of attraction

The step paths of random walks converge in distribution to Lévy processes, by
`ProbabilityTheory.iIndepFun.tendstoInDistribution_stepPath_levy`. This file gives

* the statement for a walk on its canonical space, with the hypothesis on the product spaces `ℝⁿ`;
* the walk with standard Cauchy steps, whose paths converge to the Cauchy process with no
  centering;
* the convergence in distribution of the first-passage times of this walk to those of the Cauchy
  process, above every real level, including `0`;
* a walk for which `0` is an exceptional level: the paths `t ↦ ⌊n t⌋ / (n (n + 1))` converge to the
  zero path, but they pass `0` at time `1 / n`, while the zero path never does;
* the need to center the path at time `t` by `⌊n t⌋ b n / n`: if `a n = √n` and `b n = n m` with
  `m ≠ 0`, the paths centered by `b n` at all times differ at time `1 / 2` from the correctly
  centered ones by an amount which tends to `-∞` for `m > 0` and to `+∞` for `m < 0`, and their laws
  are not tight.
-/

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Cadlag
open scoped ENNReal NNReal Topology

public section

namespace TauCeti.Examples.RandomWalkDomainOfAttraction

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : Ω' → Cadlag ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Let `μ` be a law on `ℝ` such that `(x 0 + ⋯ + x (n - 1) - b n) / a n` converges in distribution
to `ν` when `x : Fin n → ℝ` has independent coordinates of law `μ`. Then the step paths of the
random walk on `ℕ → ℝ` whose steps are the coordinates, which are independent with law `μ`, converge
in distribution to a Lévy process with law `ν` at time `1`. -/
example {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b : ℕ → ℝ}
    (h : TendstoInDistribution (fun n (x : Fin n → ℝ) ↦ (∑ i, x i - b n) / a n) atTop id
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) ν) :
    ∃ (Q : Measure (Cadlag ℝ)) (_ : IsProbabilityMeasure Q),
      IsLevyProcess (fun t (x : Cadlag ℝ) ↦ x t) Q ∧ Q.map (fun x ↦ x 1) = ν ∧
        TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) ↦ stepPath n fun j ↦
          (∑ i ∈ range j, ω i - j * b n / n) / a n) atTop id
          (fun _ ↦ Measure.infinitePi fun _ ↦ μ) Q :=
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  hiid.iIndepFun.exists_isLevyProcess_tendstoInDistribution_stepPath (hiid.identDistrib · 0)
    ((hiid.iIndepFun.tendstoInDistribution_pi_sum_sub_div_iff hiid.hasLaw).1 h)

/-! ### Cauchy steps -/

/-- **Cauchy steps.** The path `t ↦ S ⌊n t⌋ / n` of the random walk `S` with independent standard
Cauchy steps converges in distribution to the Cauchy process `Y`. Here `S n / n` is standard Cauchy
for every `n ≠ 0`. -/
example (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P')
    (hY1 : P'.map (fun ω ↦ Y ω 1) = cauchyMeasure 0 1) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) ↦ stepPath n fun j ↦ (∑ i ∈ range j, ω i) / n)
      atTop Y (fun _ ↦ Measure.infinitePi fun _ ↦ cauchyMeasure 0 1) P' := by
  have hiid := (cauchyMeasure 0 1).isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have h : TendstoInDistribution (fun n (ω : ℕ → ℝ) ↦ (∑ i ∈ range n, ω i - 0) / n) atTop id
      (fun _ ↦ Measure.infinitePi fun _ ↦ cauchyMeasure 0 1) (cauchyMeasure 0 1) := by
    simpa using hiid.iIndepFun.tendstoInDistribution_of_hasLaw_cauchyMeasure hiid.hasLaw
  simpa using hiid.iIndepFun.tendstoInDistribution_stepPath_levy (hiid.identDistrib · 0) h hY hY1

/-- **First-passage times of the Cauchy walk.** The first `j` with `S j / n > u`, divided by `n`,
is a time in `[0, ∞]`, equal to `∞` if there is no such `j`. It converges in distribution to the
first-passage time of the Cauchy process above `u`, for every real level `u`. For `u ≤ 0` the limit
is almost surely `0`. -/
example (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P')
    (hY1 : P'.map (fun ω ↦ Y ω 1) = cauchyMeasure 0 1) (u : ℝ) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) ↦
        ⨅ (j : ℕ) (_ : u < (∑ i ∈ range j, ω i) / n), (j / n : ℝ≥0∞))
      atTop (fun ω ↦ (Y ω).firstPassage u) (fun _ ↦ Measure.infinitePi fun _ ↦ cauchyMeasure 0 1)
      P' := by
  have hiid := (cauchyMeasure 0 1).isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have h : TendstoInDistribution (fun n (ω : ℕ → ℝ) ↦ (∑ i ∈ range n, ω i - 0) / n) atTop id
      (fun _ ↦ Measure.infinitePi fun _ ↦ cauchyMeasure 0 1) (cauchyMeasure 0 1) := by
    simpa using hiid.iIndepFun.tendstoInDistribution_of_hasLaw_cauchyMeasure hiid.hasLaw
  have hu := hY.ae_continuousAt_firstPassage
    (hY.ae_firstPassage_zero_eq_zero_of_map_eq_cauchyMeasure one_ne_zero hY1) u
  simpa [Function.comp_def] using
    (hiid.iIndepFun.tendstoInDistribution_firstPassage_pi_levy (hiid.identDistrib · 0) h hY hY1
      (u := fun _ : Unit ↦ u) fun _ ↦ hu).continuous_comp (continuous_apply ())

/-! ### An exceptional level for the first-passage times -/

/-- Let all steps be `0`, with `a n = 1` and `b n = -1 / (n + 1)`. The centered sums `1 / (n + 1)`
converge to `0`, so the limiting Lévy process is the zero path, which never passes `0`. But the
centered walk `j / (n (n + 1))` passes `0` at `j = 1`, and `1 / n` does not tend to `∞`. So `0` is
an exceptional level in
`ProbabilityTheory.iIndepFun.countable_setOf_not_tendstoInDistribution_firstPassage_levy`. -/
example :
    let b (n : ℕ) : ℝ := -1 / (n + 1)
    TendstoInDistribution (fun n (_ : Unit) ↦ (∑ _i ∈ range n, (0 : ℝ) - b n) / 1) atTop id
        (fun _ ↦ Measure.dirac ()) (Measure.dirac 0) ∧
      IsLevyProcess (fun t (_ : Unit) ↦ const (0 : ℝ) t) (Measure.dirac ()) ∧
      (Measure.dirac ()).map (fun _ : Unit ↦ const (0 : ℝ) 1) = Measure.dirac 0 ∧
      ¬TendstoInDistribution (fun (n : ℕ) (_ : Unit) ↦
          ⨅ (j : ℕ) (_ : 0 < (∑ _i ∈ range j, (0 : ℝ) - j * b n / n) / 1), (j / n : ℝ≥0∞)) atTop
        (fun _ ↦ (const (0 : ℝ)).firstPassage 0) (fun _ ↦ Measure.dirac ())
        (Measure.dirac ()) := by
  intro b
  have hb : Tendsto (fun n ↦ (0 - b n) / 1) atTop (𝓝 0) := by
    simpa [b, neg_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsum : TendstoInDistribution (fun n (_ : Unit) ↦ (∑ _i ∈ range n, (0 : ℝ) - b n) / 1) atTop
      (fun _ : Unit ↦ (0 : ℝ)) (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
    simpa only [sum_const_zero] using tendstoInDistribution_const_iff.2 hb
  refine ⟨hsum.congr_map hsum.forall_aemeasurable (by fun_prop) (.of_forall fun _ ↦ rfl) (by simp),
    by simpa using IsLevyProcess.drift 0, by simp, fun h ↦ ?_⟩
  have hwalk (n j : ℕ) (hn : n ≠ 0) :
      (∑ _i ∈ range j, (0 : ℝ) - j * b n / n) / 1 = j * (1 / ((n + 1) * n)) := by
    simp only [b, sum_const_zero]
    field_simp
    ring
  -- The walk passes `0` at its first step.
  have hpass (n : ℕ) (hn : n ≠ 0) :
      ⨅ (j : ℕ) (_ : 0 < (∑ _i ∈ range j, (0 : ℝ) - j * b n / n) / 1), (j / n : ℝ≥0∞) =
        (n : ℝ≥0∞)⁻¹ := by
    have hfirst := firstPassage_stepPath_eq_div (c := n) (a := 0) (j := 1)
      (s := fun j ↦ (∑ _i ∈ range j, (0 : ℝ) - j * b n / n) / 1)
      (by rw [hwalk n 1 hn]; positivity)
      fun i hi ↦ by rw [hwalk n i hn, Nat.lt_one_iff.1 hi]; simp
    simpa only [firstPassage_stepPath, ENNReal.coe_natCast, Nat.cast_one, one_div] using hfirst
  rw [tendstoInDistribution_const_iff] at h
  have h0 := ENNReal.tendsto_inv_nat_nhds_zero.congr' <| by
    filter_upwards [eventually_ne_atTop 0] with n hn using (hpass n hn).symm
  simpa using tendsto_nhds_unique h h0

/-! ### Centering by `b n` at all times

For square-integrable steps of mean `m`, the normalization of the central limit theorem is
`a n = √n` and `b n = n m`. We compare the path `t ↦ (S ⌊n t⌋ - n m) / √n`, centered by `b n` at all
times, with the path `t ↦ (S ⌊n t⌋ - ⌊n t⌋ (n m) / n) / √n`, for the partial sums `S` of a sequence.
-/

/-- Whatever the sequence is, the difference of the two paths at time `1 / 2` tends to `-∞` for
`m > 0` and to `+∞` for `m < 0`. It is `-(n - ⌊n / 2⌋) m / √n`. -/
example (x : ℕ → ℝ) (m : ℝ) :
    let d (n : ℕ) : ℝ := stepPath n (fun j ↦ (∑ i ∈ range j, x i - n * m) / √n) 2⁻¹ -
      stepPath n (fun j ↦ (∑ i ∈ range j, x i - j * (n * m) / n) / √n) 2⁻¹
    (0 < m → Tendsto d atTop atBot) ∧ (m < 0 → Tendsto d atTop atTop) := by
  intro d
  let r (n : ℕ) : ℝ := (n - (⌊(n : ℝ≥0) * 2⁻¹⌋₊ : ℝ)) / √n
  have hd (n : ℕ) : d n = r n * -m := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [d, r]
    simp only [d, r, stepPath_apply]
    field_simp
    ring
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos)
    have hfloor : (⌊(n : ℝ≥0) * 2⁻¹⌋₊ : ℝ) ≤ n * 2⁻¹ := by
      exact_mod_cast Nat.floor_le (zero_le (a := (n : ℝ≥0) * 2⁻¹))
    calc √n / 2 = n / 2 / √n := by rw [div_right_comm, Real.div_sqrt]
      _ ≤ r n := by simp only [r]; gcongr; linarith
  rw [funext hd]
  exact ⟨fun hm ↦ hr.atTop_mul_const_of_neg (neg_neg_of_pos hm),
    fun hm ↦ hr.atTop_mul_const (neg_pos.2 hm)⟩

/-- For `m ≠ 0`, the paths `t ↦ (S ⌊n t⌋ - n m) / √n` of a random walk do not have tight laws, since
they start from `-√n m`. So they do not converge in distribution, whatever the law `μ` of the steps
is. -/
example {m : ℝ} (hm : m ≠ 0) :
    ¬IsTightMeasureSet (Set.range fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ ↦ μ).map fun ω ↦
      stepPath n fun j ↦ (∑ i ∈ range j, ω i - n * m) / √n) := by
  intro h
  have h0 (n : ℕ) : ((Measure.infinitePi fun _ : ℕ ↦ μ).map fun ω ↦
      stepPath n fun j ↦ (∑ i ∈ range j, ω i - n * m) / √n).map (fun x ↦ x 0) =
        Measure.dirac (-(√n * m)) := by
    have hpath : Measurable fun ω : ℕ → ℝ ↦
        stepPath n fun j ↦ (∑ i ∈ range j, ω i - n * m) / √n :=
      (measurable_stepPath n).comp (by fun_prop)
    rw [Measure.map_map (measurable_eval 0) hpath]
    simp [Function.comp_def, neg_div, mul_div_right_comm]
  have hdirac := h.cadlag_map_eval 0
  simp only [← Set.range_comp, Function.comp_def, h0] at hdirac
  obtain ⟨K, hK, hKmem⟩ := isTightMeasureSet_range_dirac_iff.1 hdirac
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have hlim : Tendsto (fun n : ℕ ↦ √n * |m|) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (abs_pos.2 hm)
  obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop C).exists
  refine hn.not_ge ?_
  simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hC _ (hKmem n)

end TauCeti.Examples.RandomWalkDomainOfAttraction
