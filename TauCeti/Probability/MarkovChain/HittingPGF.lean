/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Process.HittingTime.Basic
public import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Generating functions of the hitting times of a Markov chain

For a Markov kernel `κ`, an initial law `ν` and a set `A` of states, let `τ_A` be the first time,
counting time zero, at which the chain is in `A`. Its generating function is
`E_ν [s ^ τ_A; τ_A < ∞]`, the mean of `s ^ τ_A` over the paths that enter `A`
(`ProbabilityTheory.Kernel.hittingPGF`). The paths that never enter `A` count as `0`, which is the
value of `s ^ ∞` for `|s| < 1`.

As a function of the starting state it is `1` on `A`, and off `A` it is `s` times its average over
the first step. For `|s| < 1` it is the only bounded measurable function with these two properties
(`ProbabilityTheory.Kernel.eq_hittingPGF_dirac`): the difference of two such functions is
multiplied by at most `|s|` at every step. So the generating function of a hitting time is computed
by solving a linear system, and no finiteness of `τ_A` has to be known beforehand.

The generating function determines the law of `τ_A`. If it is that of a probability measure `ρ` on
`ℕ` for `|s| < 1`, then `τ_A` is almost surely finite and has law `ρ`
(`ProbabilityTheory.Kernel.map_hittingAfter_eq_map_natCast_iff`).

## Main definitions

* `ProbabilityTheory.Kernel.hittingPGF`: the generating function of a hitting time.

## Main results

* `ProbabilityTheory.Kernel.hittingPGF_dirac_of_mem`,
  `ProbabilityTheory.Kernel.hittingPGF_dirac_of_notMem`: the value on `A` and the first-step
  equation off `A`.
* `ProbabilityTheory.Kernel.eq_hittingPGF_dirac`: the bounded solution of these equations is
  unique.
* `ProbabilityTheory.Kernel.map_hittingAfter_eq_map_natCast_iff`: identification of the law of a
  hitting time by its generating function.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.4, Example 1.4.3.
* W. Feller, *An introduction to probability theory and its applications*, vol. 1, third edition,
  Wiley, 1968, Chapter XI.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- **The generating function of a hitting time**: the mean `E_ν [s ^ τ_A; τ_A < ∞]` of `s ^ τ_A`
over the paths that enter `A`, where `τ_A` is the first entrance time of `A`, counting time zero,
for the Markov chain with initial law `ν` and transition kernel `κ`. -/
noncomputable def hittingPGF (ν : Measure S) (A : Set S) (s : ℝ) : ℝ :=
  ∫ ω, ((Function.hittingAfter ω A 0).map (s ^ ·)).untopD 0
    ∂markovChainLaw ν κ

theorem hittingPGF_def (ν : Measure S) (A : Set S) (s : ℝ) :
    κ.hittingPGF ν A s =
      ∫ ω, ((Function.hittingAfter ω A 0).map (s ^ ·)).untopD 0
        ∂markovChainLaw ν κ :=
  (rfl)

variable {κ} {A : Set S} {s : ℝ}

private theorem untopD_map_pow_natCast (s : ℝ) (k : ℕ) :
    ((k : WithTop ℕ).map (s ^ ·)).untopD 0 = s ^ k :=
  rfl

/-- For `|s| ≤ 1` the values of `s ^ t`, read as `0` at `t = ∞`, are at most `1` in absolute
value. -/
private theorem norm_untopD_map_pow_le (hs : |s| ≤ 1) (t : WithTop ℕ) :
    ‖(t.map (s ^ ·)).untopD 0‖ ≤ 1 := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    rw [← Nat.cast_withTop, untopD_map_pow_natCast, norm_pow]
    exact pow_le_one₀ (abs_nonneg s) hs

private theorem measurable_untopD_map_pow_hittingAfter (hA : MeasurableSet A) (s : ℝ) :
    Measurable fun ω : ℕ → S ↦
      ((Function.hittingAfter ω A 0).map (s ^ ·)).untopD 0 :=
  (measurable_of_countable fun t : WithTop ℕ ↦ (t.map (s ^ ·)).untopD 0).comp
    (measurable_hittingAfter_coord hA 0)

private theorem integrable_untopD_map_pow_hittingAfter (hA : MeasurableSet A) (hs : |s| ≤ 1)
    (μ : Measure (ℕ → S)) [IsFiniteMeasure μ] :
    Integrable (fun ω : ℕ → S ↦
      ((Function.hittingAfter ω A 0).map (s ^ ·)).untopD 0) μ :=
  .of_bound (measurable_untopD_map_pow_hittingAfter hA s).aestronglyMeasurable 1
    (.of_forall fun _ ↦ norm_untopD_map_pow_le hs _)

/-- The generating function of a hitting time is at most `1` in absolute value on `[-1, 1]`. -/
theorem abs_hittingPGF_le_one (ν : Measure S) [IsProbabilityMeasure ν] (A : Set S)
    (hs : |s| ≤ 1) : |κ.hittingPGF ν A s| ≤ 1 := by
  simpa [hittingPGF_def] using
    norm_integral_le_of_norm_le_const (μ := markovChainLaw ν κ)
      (.of_forall fun ω ↦ norm_untopD_map_pow_le hs (Function.hittingAfter ω A 0))

/-- The generating function of a hitting time depends measurably on the starting state. -/
theorem measurable_hittingPGF_dirac (hA : MeasurableSet A) (s : ℝ) :
    Measurable fun x ↦ κ.hittingPGF (Measure.dirac x) A s := by
  simp_rw [hittingPGF_def, ← markovChainKernel_apply]
  exact (measurable_untopD_map_pow_hittingAfter hA s).stronglyMeasurable.integral_kernel.measurable

/-- Started in `A`, the chain enters `A` at time zero, so the generating function is `1`. -/
@[simp]
theorem hittingPGF_dirac_of_mem (hA : MeasurableSet A) {x : S} (hx : x ∈ A) (s : ℝ) :
    κ.hittingPGF (Measure.dirac x) A s = 1 := by
  rw [hittingPGF_def]
  refine integral_eq_const ?_
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω
  have h0 : Function.hittingAfter ω A 0 = ((0 : ℕ) : WithTop ℕ) :=
    nonpos_iff_eq_zero.1 (Function.hittingAfter_le_of_mem le_rfl (hω.2 hx))
  rw [h0, untopD_map_pow_natCast, pow_zero]

/-- **First-step analysis of the generating function of a hitting time.** Started outside `A`, the
chain enters `A` one step later than from the state it moves to first, so the generating function
is `s` times its average over the first step. -/
theorem hittingPGF_dirac_of_notMem (hA : MeasurableSet A) {x : S} (hx : x ∉ A) (hs : |s| ≤ 1) :
    κ.hittingPGF (Measure.dirac x) A s =
      s * ∫ y, κ.hittingPGF (Measure.dirac y) A s ∂κ x := by
  have hadd (t : WithTop ℕ) : ((t + 1).map (s ^ ·)).untopD 0 =
      s * (t.map (s ^ ·)).untopD 0 := by
    induction t using WithTop.recTopCoe with
    | top => simp
    | coe k =>
      rw [← Nat.cast_withTop, ← Nat.cast_succ, untopD_map_pow_natCast, untopD_map_pow_natCast,
        pow_succ']
  have hstep := integral_markovChainLaw_dirac_comp_shift_iterate (κ := κ) 1 x
    (integrable_untopD_map_pow_hittingAfter hA hs _)
  rw [pow_one, Function.iterate_one] at hstep
  simp_rw [hittingPGF_def]
  rw [← hstep, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω
  rw [← hadd, ← hittingAfter_coord_succ A 0,
    ← hittingAfter_succ_of_notMem (u := fun n (ω : ℕ → S) ↦ ω n) ((not_congr hω).2 hx)]

/-- **Uniqueness for the first-step equations.** For `|s| < 1`, a bounded measurable function that
is `1` on `A` and off `A` equals `s` times its average over one step of the chain is the
generating function of the hitting time of `A`, as a function of the starting state. -/
theorem eq_hittingPGF_dirac (hA : MeasurableSet A) (hs : |s| < 1) {f : S → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hfA : ∀ x ∈ A, f x = 1)
    (hstep : ∀ x ∉ A, f x = s * ∫ y, f y ∂κ x) (x : S) :
    f x = κ.hittingPGF (Measure.dirac x) A s := by
  have hg := measurable_hittingPGF_dirac (κ := κ) hA s
  have hg1 (y : S) := abs_hittingPGF_le_one (κ := κ) (Measure.dirac y) A hs.le
  -- The difference of the two functions is multiplied by at most `|s|` at every step.
  have key (n : ℕ) : ∀ x, |f x - κ.hittingPGF (Measure.dirac x) A s| ≤ (C + 1) * |s| ^ n := by
    induction n with
    | zero => exact fun x ↦ by simpa using (abs_sub _ _).trans (add_le_add (hC x) (hg1 x))
    | succ n ih =>
      intro x
      by_cases hx : x ∈ A
      · have := (abs_nonneg _).trans (hC x)
        rw [hfA x hx, hittingPGF_dirac_of_mem hA hx, sub_self, abs_zero]
        positivity
      · rw [hstep x hx, hittingPGF_dirac_of_notMem hA hx hs.le, ← mul_sub,
          ← integral_sub (.of_bound hf.aestronglyMeasurable C (.of_forall hC))
            (.of_bound hg.aestronglyMeasurable 1 (.of_forall hg1)), abs_mul, pow_succ',
          mul_left_comm]
        gcongr
        simpa using norm_integral_le_of_norm_le_const (μ := κ x)
          (f := fun y ↦ f y - κ.hittingPGF (Measure.dirac y) A s) (.of_forall ih)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (C + 1) * |s| ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg s) hs).const_mul (C + 1)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hlim fun n ↦ key n x))

/-- **The law of a hitting time from its generating function.** The hitting time of `A` is almost
surely finite with law `ρ`, a probability measure on `ℕ`, exactly when its generating function is
that of `ρ` on `(-1, 1)`. -/
theorem map_hittingAfter_eq_map_natCast_iff (hA : MeasurableSet A) (ν : Measure S)
    [IsProbabilityMeasure ν] (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    (markovChainLaw ν κ).map (Function.hittingAfter · A 0) =
        ρ.map (Nat.cast : ℕ → WithTop ℕ) ↔
      ∀ s : ℝ, |s| < 1 → κ.hittingPGF ν A s = pgf id ρ s := by
  have hτ := measurable_hittingAfter_coord hA 0
  have hc : MeasurableEmbedding (Nat.cast : ℕ → WithTop ℕ) :=
    ⟨fun _ _ h ↦ WithTop.coe_injective h, measurable_of_countable _,
      fun _ _ ↦ (Set.to_countable _).measurableSet⟩
  set μ := (markovChainLaw ν κ).map (Function.hittingAfter · A 0) with hμ
  have : IsProbabilityMeasure μ := inferInstance
  have hpgf (s : ℝ) : κ.hittingPGF ν A s =
      ∫ t, (t.map (s ^ ·)).untopD 0 ∂μ := by
    rw [hittingPGF_def, hμ, integral_map hτ.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  refine ⟨fun h s _ ↦ ?_, fun h ↦ ?_⟩
  · simp only [hpgf, h, hc.integral_map, untopD_map_pow_natCast, pgf_def, id_eq]
  · -- `μ` restricted to the finite times is the image of a measure on `ℕ`, which is `ρ`.
    have hρ : μ.comap (Nat.cast : ℕ → WithTop ℕ) = ρ := by
      refine measure_eq_of_pgf_eqOn fun s hs ↦ ?_
      rw [← h s (abs_lt.2 hs), hpgf, pgf_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Set.range (Nat.cast : ℕ → WithTop ℕ)), ← hc.map_comap, hc.integral_map]
      · simp only [untopD_map_pow_natCast, id_eq]
      · intro t ht
        induction t using WithTop.recTopCoe with
        | top => rfl
        | coe k => exact absurd ⟨k, rfl⟩ ht
    have hrange : μ (Set.range (Nat.cast : ℕ → WithTop ℕ)) = 1 := by
      rw [← Set.image_univ, ← hc.comap_apply, hρ, measure_univ]
    rw [← hρ, hc.map_comap, Measure.restrict_eq_self_of_ae_mem]
    exact (prob_compl_eq_zero_iff hc.measurableSet_range).2 hrange

end ProbabilityTheory.Kernel
