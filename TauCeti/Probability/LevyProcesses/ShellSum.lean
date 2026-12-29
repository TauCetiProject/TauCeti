/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.InfinitelyDivisible.Exponent
import TauCeti.Probability.LevyProcesses.LargeJumpSum
import TauCeti.Probability.PointProcess.Poisson.CharacteristicFunctional
import TauCeti.Probability.PointProcess.Poisson.Intensity
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Shell sums and the compensated sum of small marks

Let `N` be a random measure on `ℝ≥0 × ℝ`, read as a family of points `(s, r)` at times `s` with
marks `r`, and let `ν` be a measure on `ℝ`. For `n : ℕ` the shell
`S_n = {r : (n + 1)⁻¹ < |r| ≤ 1}` collects the marks of size at most `1` that stay away from `0`,
and the shell sum is

`M^n_t = ∫_{(0,t] × S_n} r N(ds, dr) - t ∫_{S_n} r ν(dr)`.

The compensated sum of the small marks `M_t` is the limit of `M^n_t` as `n → ∞` at the outcomes
where it exists, and `0` at the others. For the jump measure of a Lévy process these are the
compensated small-jump sums of the Lévy–Itô decomposition: `M` is the part of the process made of
its jumps of size at most `1`.

This file defines the shells, the shell sums and their limit, and proves the facts about them
that need only one shell at a time. For a Poisson random measure of intensity `Leb ⊗ ν`, the shell
sum `M^n` is a Lévy process, and `M^n_t` has mean `0` and characteristic function
`exp (t ∫_{S_n} (e^{iur} - 1 - iur) dν)`, whenever `ν (S_n) < ∞`. When `∫_{|r| ≤ 1} r² dν < ∞`,
every shell has finite measure, the exponents converge to `t ∫_{|r| ≤ 1} (e^{iur} - 1 - iur) dν`,
so the characteristic functions of the shell sums converge to
`exp (t ∫_{|r| ≤ 1} (e^{iur} - 1 - iur) dν)`.

## Main definitions

* `TauCeti.Probability.smallJumpShell`: the shell `S_n`.
* `TauCeti.Probability.compensatedShellSum`: the shell sum `M^n_t`.
* `TauCeti.Probability.compensatedSmallJumps`: the compensated sum of the small marks `M_t`.

## Main results

* `TauCeti.Probability.measure_smallJumpShell_lt_top`: `ν (S_n) < ∞` when
  `∫_{|r| ≤ 1} r² dν < ∞`.
* `TauCeti.Probability.integrableOn_id_smallJumpShell`: the mark is integrable on a shell of finite
  measure.
* `TauCeti.Probability.compensatedShellSum_eq_integral_indicator_sub`: `M^n_t` is the compensated
  integral of the marks in the shell `S_n` of the points with times in `(0, t]`.
* `TauCeti.Probability.memLp_two_indicator_snd_Ioc_prod`: the marks in a set `B` of the points with
  times in `(0, t]` are square integrable against `Leb ⊗ ν` when `∫_B r² dν < ∞`.
* `TauCeti.Probability.tendsto_eLpNorm_indicator_snd_Ioc_prod_smallJumpShell_sub`: the marks in the
  shells `S_n` converge in `L²(Leb ⊗ ν)` to the marks of size at most `1`.
* `TauCeti.Probability.measurable_compensatedSmallJumps`: `M_t` is measurable when `N` is.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_compensatedSmallJumps_eq_zero`: if `ν` gives no
  mass to the marks `r ≠ 0` with `|r| ≤ 1`, then almost surely `M_t = 0` for all `t`.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_forall_compensatedShellSum_smul_dirac_eq` and
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_forall_compensatedSmallJumps_smul_dirac_eq`: for
  intensity `Leb ⊗ r δ_a`, almost surely `M^n_t = a (N((0, t] × ℝ) - r t)` when `a ∈ S_n` and `0`
  otherwise, and `M_t = a (N((0, t] × ℝ) - r t)` when `|a| ≤ 1`, for all `n` and `t`.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_compensatedShellSum`: `E M^n_t = 0`.
* `TauCeti.Probability.IsPoissonRandomMeasure.charFun_map_compensatedShellSum`: the
  characteristic function of `M^n_t`.
* `TauCeti.Probability.IsPoissonRandomMeasure.isLevyProcess_compensatedShellSum`: `M^n` is a Lévy
  process.
* `TauCeti.Probability.tendsto_setIntegral_smallJumpShell`: integrals over the shells tend to the
  integral over `{|r| ≤ 1}` for an integrand vanishing at `0`.
* `TauCeti.Probability.IsPoissonRandomMeasure.tendsto_charFun_map_compensatedShellSum`: the
  characteristic functions of the shell sums `M^n_t` tend to
  `exp (t ∫_{|r| ≤ 1} (e^{iur} - 1 - iur) dν)`.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2,
  Corollaries 9.10 and 9.11 and the proof of Theorem 9.12.
-/

public section

open Function MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-! ### The shells -/

/-- The shell `S_n = {r : (n + 1)⁻¹ < |r| ≤ 1}` of marks of size at most `1` and larger than
`(n + 1)⁻¹`. The shells increase to `{r : r ≠ 0, |r| ≤ 1}`, and `S_0` is empty. -/
def smallJumpShell (n : ℕ) : Set ℝ :=
  {r | ((n : ℝ) + 1)⁻¹ < |r| ∧ |r| ≤ 1}

/-- Membership in the shell `S_n`. -/
@[simp]
theorem mem_smallJumpShell {n : ℕ} {r : ℝ} :
    r ∈ smallJumpShell n ↔ ((n : ℝ) + 1)⁻¹ < |r| ∧ |r| ≤ 1 :=
  Iff.rfl

/-- The shells are Borel sets. -/
@[measurability]
theorem measurableSet_smallJumpShell (n : ℕ) : MeasurableSet (smallJumpShell n) :=
  (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

/-- Every shell consists of marks of size at most `1`. -/
theorem smallJumpShell_subset (n : ℕ) : smallJumpShell n ⊆ {r : ℝ | |r| ≤ 1} :=
  fun _ hr ↦ hr.2

/-- The shell `S_0 = {r : 1 < |r| ≤ 1}` is empty. -/
@[simp]
theorem smallJumpShell_zero : smallJumpShell 0 = ∅ := by
  ext r
  simp only [mem_smallJumpShell, Nat.cast_zero, zero_add, inv_one, mem_empty_iff_false,
    iff_false, not_and, not_le]
  exact id

/-- The shells increase with `n`. -/
theorem monotone_smallJumpShell : Monotone smallJumpShell := by
  intro m n hmn r hr
  refine ⟨lt_of_le_of_lt ?_ hr.1, hr.2⟩
  gcongr

/-- The shells exhaust the nonzero marks of size at most `1`. -/
theorem iUnion_smallJumpShell : ⋃ n, smallJumpShell n = {r : ℝ | r ≠ 0 ∧ |r| ≤ 1} := by
  ext r
  simp only [mem_iUnion, mem_smallJumpShell]
  constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨abs_pos.mp ((by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹).trans h1), h2⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr h0)
    exact ⟨n, by simpa only [one_div] using hn, h1⟩

/-- On the shell `S_n`, `1 ≤ (n + 1)² r²`. -/
private theorem one_le_sq_mul_sq_of_mem_smallJumpShell {n : ℕ} {r : ℝ}
    (hr : r ∈ smallJumpShell n) : 1 ≤ ((n : ℝ) + 1) ^ 2 * r ^ 2 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 < ((n : ℝ) + 1) * |r| := by
    have := mul_lt_mul_of_pos_left hr.1 hpos
    rwa [mul_inv_cancel₀ hpos.ne'] at this
  rw [← sq_abs r, ← mul_pow]
  exact one_le_pow₀ h1.le

/-- Every shell has finite measure for a measure `ν` with `∫_{|r| ≤ 1} r² dν < ∞`: indeed
`ν (S_n) ≤ (n + 1)² ∫_{S_n} r² dν`. -/
theorem measure_smallJumpShell_lt_top {ν : Measure ℝ}
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (n : ℕ) :
    ν (smallJumpShell n) < ∞ := by
  rw [← Measure.restrict_eq_self _ (smallJumpShell_subset n)]
  refine (meas_le_lintegral₀ (f := fun r ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ 2) *
    ENNReal.ofReal (r ^ 2)) (by fun_prop) fun r hr ↦ ?_).trans_lt ?_
  · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_sq_mul_sq_of_mem_smallJumpShell hr)
  · rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν

/-- The mark is integrable against `ν` on a shell `S_n` with `ν (S_n) < ∞`. -/
theorem integrableOn_id_smallJumpShell {ν : Measure ℝ} {n : ℕ} (hn : ν (smallJumpShell n) < ∞) :
    IntegrableOn (fun r ↦ r) (smallJumpShell n) ν :=
  IntegrableOn.of_bound hn measurable_id.aestronglyMeasurable 1
    ((ae_restrict_iff' (measurableSet_smallJumpShell n)).2 (ae_of_all _ fun _ hr ↦ hr.2))

/-- **Integrals over the shells.** For `g` integrable on `{|r| ≤ 1}` with `g 0 = 0`, the
integrals of `g` over the shells `S_n` tend to its integral over `{|r| ≤ 1}`. -/
theorem tendsto_setIntegral_smallJumpShell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure ℝ} {g : ℝ → E} (hg : IntegrableOn g {r : ℝ | |r| ≤ 1} ν) (hg0 : g 0 = 0) :
    Tendsto (fun n ↦ ∫ r in smallJumpShell n, g r ∂ν) atTop
      (𝓝 (∫ r in {r : ℝ | |r| ≤ 1}, g r ∂ν)) := by
  have hm : MeasurableSet {r : ℝ | |r| ≤ 1} := measurableSet_le measurable_norm measurable_const
  -- `g` vanishes off the union of the shells inside `{|r| ≤ 1}`, which is only the point `0`.
  have hunion : ∫ r in {r : ℝ | |r| ≤ 1}, g r ∂ν = ∫ r in ⋃ n, smallJumpShell n, g r ∂ν :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm (iUnion_subset smallJumpShell_subset)
      fun r hr ↦ by
        rw [iUnion_smallJumpShell] at hr
        obtain rfl : r = 0 := not_not.1 fun h ↦ hr.2 ⟨h, hr.1⟩
        exact hg0
  rw [hunion]
  exact tendsto_setIntegral_of_monotone measurableSet_smallJumpShell
    monotone_smallJumpShell (hg.mono_set (iUnion_subset smallJumpShell_subset))

/-! ### The shell sums -/

variable {Ω : Type*} {N : Ω → Measure (ℝ≥0 × ℝ)} {ν : Measure ℝ}

/-- The shell sum `M^n_t = ∫_{(0,t] × S_n} r N(ds, dr) - t ∫_{S_n} r ν(dr)`: the sum of the marks
in the shell `S_n` of the points of `N` up to time `t`, compensated by `t ∫_{S_n} r ν(dr)`, which is
its mean when `N` is a Poisson random measure of intensity `Leb ⊗ ν`. -/
noncomputable def compensatedShellSum (N : Ω → Measure (ℝ≥0 × ℝ)) (ν : Measure ℝ) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ p in Ioc 0 t ×ˢ smallJumpShell n, p.2 ∂N ω) - t * ∫ r in smallJumpShell n, r ∂ν

/-- The defining formula of the shell sum. -/
theorem compensatedShellSum_def (N : Ω → Measure (ℝ≥0 × ℝ)) (ν : Measure ℝ) (n : ℕ) (t : ℝ≥0)
    (ω : Ω) : compensatedShellSum N ν n t ω =
      (∫ p in Ioc 0 t ×ˢ smallJumpShell n, p.2 ∂N ω) - t * ∫ r in smallJumpShell n, r ∂ν :=
  (rfl)

/-- The shell sums vanish at time `0`. -/
@[simp]
theorem compensatedShellSum_time_zero (N : Ω → Measure (ℝ≥0 × ℝ)) (ν : Measure ℝ) (n : ℕ) :
    compensatedShellSum N ν n 0 = 0 := by
  ext ω
  simp [compensatedShellSum_def]

/-- The shell `S_0` is empty, so the shell sum `M^0` vanishes. -/
@[simp]
theorem compensatedShellSum_shell_zero (N : Ω → Measure (ℝ≥0 × ℝ)) (ν : Measure ℝ) :
    compensatedShellSum N ν 0 = 0 := by
  ext t ω
  simp [compensatedShellSum_def]

section Measurable

variable [MeasurableSpace Ω]

/-- The shell sums are measurable when the random measure is. -/
@[fun_prop]
theorem measurable_compensatedShellSum (hN : Measurable N) (ν : Measure ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (compensatedShellSum N ν n t) := by
  simp_rw [funext (compensatedShellSum_def N ν n t)]
  exact (measurable_snd.stronglyMeasurable.setIntegral_measure hN
    (measurableSet_Ioc.prod (measurableSet_smallJumpShell n))).measurable.sub_const _

end Measurable

section Poisson

variable [MeasurableSpace Ω] {P : Measure Ω} [SFinite ν] {n : ℕ}

/-- The rectangle `(0, t] × S_n` has finite intensity when `ν (S_n) < ∞`. -/
private theorem nnvolume_prod_Ioc_smallJumpShell_lt_top (hn : ν (smallJumpShell n) < ∞)
    (t : ℝ≥0) : nnvolume.prod ν (Ioc 0 t ×ˢ smallJumpShell n) < ∞ := by
  rw [Measure.nnvolume_prod_Ioc]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hn

/-- The mark is integrable against `Leb ⊗ ν` on `(0, t] × S_n` when `ν (S_n) < ∞`. -/
theorem integrableOn_snd_Ioc_prod_smallJumpShell (hn : ν (smallJumpShell n) < ∞)
    (t : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × ℝ ↦ p.2) (Ioc 0 t ×ˢ smallJumpShell n) (nnvolume.prod ν) := by
  refine IntegrableOn.of_bound (nnvolume_prod_Ioc_smallJumpShell_lt_top hn t)
    measurable_snd.aestronglyMeasurable 1 ?_
  refine (ae_restrict_iff' (measurableSet_Ioc.prod (measurableSet_smallJumpShell n))).2
    (ae_of_all _ fun p hp ↦ ?_)
  simpa only [Real.norm_eq_abs] using hp.2.2

omit [MeasurableSpace Ω] in
/-- The shell sum is the integral of the marks over `(0, t] × S_n` against `N`, compensated by
the integral against the intensity `Leb ⊗ ν`. -/
theorem compensatedShellSum_eq_sub_setIntegral (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    compensatedShellSum N ν n t ω = ∫ p in Ioc 0 t ×ˢ smallJumpShell n, p.2 ∂N ω -
      ∫ p in Ioc 0 t ×ˢ smallJumpShell n, p.2 ∂(nnvolume.prod ν) := by
  rw [compensatedShellSum_def, Measure.setIntegral_nnvolume_prod_Ioc_fun_snd ν (fun r ↦ r),
    tsub_zero, smul_eq_mul]

omit [MeasurableSpace Ω] in
/-- The shell sum is the compensated integral of the mark, restricted to `(0, t] × S_n` and extended
by `0`. -/
theorem compensatedShellSum_eq_integral_indicator_sub (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    compensatedShellSum N ν n t ω = ∫ p, (Ioc 0 t ×ˢ smallJumpShell n).indicator Prod.snd p ∂N ω -
      ∫ p, (Ioc 0 t ×ˢ smallJumpShell n).indicator Prod.snd p ∂(nnvolume.prod ν) := by
  have hA := measurableSet_Ioc.prod (measurableSet_smallJumpShell n) (s := Ioc 0 t)
  rw [compensatedShellSum_eq_sub_setIntegral, integral_indicator hA, integral_indicator hA]

/-- The mark, restricted to `(0, t] × S_n` and extended by `0`, is integrable against `Leb ⊗ ν` when
`ν (S_n) < ∞`. -/
theorem integrable_indicator_snd_Ioc_prod_smallJumpShell (hn : ν (smallJumpShell n) < ∞)
    (t : ℝ≥0) :
    Integrable ((Ioc 0 t ×ˢ smallJumpShell n).indicator Prod.snd) (nnvolume.prod ν) :=
  (integrable_indicator_iff (measurableSet_Ioc.prod (measurableSet_smallJumpShell n))).2
    (integrableOn_snd_Ioc_prod_smallJumpShell hn t)

/-- The mark, restricted to `(0, t] × B` and extended by `0`, is square integrable against `Leb ⊗ ν`
when `∫_B r² dν < ∞`. This applies to every measurable `B ⊆ {|r| ≤ 1}` when
`∫_{|r| ≤ 1} r² dν < ∞`. -/
theorem memLp_two_indicator_snd_Ioc_prod {B : Set ℝ} (hB : MeasurableSet B)
    (hν : ∫⁻ r in B, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    MemLp ((Ioc 0 t ×ˢ B).indicator Prod.snd) 2 (nnvolume.prod ν) := by
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) := ⟨by simp⟩
  have hsq : MemLp (fun r : ℝ ↦ r) 2 (ν.restrict B) :=
    aemeasurable_id.memLp_two_iff_lintegral_ofReal_sq_ne_top.2 hν.ne
  rw [memLp_indicator_iff_restrict (measurableSet_Ioc.prod hB).nullMeasurableSet,
    ← Measure.prod_restrict]
  exact hsq.comp_snd _

/-- The mark, restricted to `(0, t] × S_n` and extended by `0`, is square integrable against
`Leb ⊗ ν` when `∫_{|r| ≤ 1} r² dν < ∞`. -/
theorem memLp_two_indicator_snd_Ioc_prod_smallJumpShell
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (n : ℕ) (t : ℝ≥0) :
    MemLp ((Ioc 0 t ×ˢ smallJumpShell n).indicator Prod.snd) 2 (nnvolume.prod ν) :=
  memLp_two_indicator_snd_Ioc_prod (measurableSet_smallJumpShell n)
    ((lintegral_mono_set (smallJumpShell_subset n)).trans_lt hν) t

/-- The marks in the shell `S_n` of the points with times in `(0, t]` converge, as `n → ∞`, to the
marks of size at most `1`, in `L²(Leb ⊗ ν)`, when `∫_{|r| ≤ 1} r² dν < ∞`. -/
theorem tendsto_eLpNorm_indicator_snd_Ioc_prod_smallJumpShell_sub
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    Tendsto (fun n ↦ eLpNorm ((Ioc 0 t ×ˢ smallJumpShell n).indicator Prod.snd -
      (Ioc 0 t ×ˢ {r : ℝ | |r| ≤ 1}).indicator Prod.snd) 2 (nnvolume.prod ν)) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le ENNReal.ofNat_ne_top
    (.of_forall fun n ↦ (measurable_snd.indicator
      (measurableSet_Ioc.prod (measurableSet_smallJumpShell n))).aestronglyMeasurable)
    (memLp_two_indicator_snd_Ioc_prod (measurableSet_le measurable_norm measurable_const) hν
      t).eNorm (.of_forall fun n ↦ ae_of_all _
      (eNorm_indicator_le_of_subset (prod_mono subset_rfl (smallJumpShell_subset n)) _))
    (ae_of_all _ fun p ↦ ?_)
  have hmono : Monotone fun n ↦ Ioc 0 t ×ˢ smallJumpShell n :=
    fun _ _ h ↦ prod_mono subset_rfl (monotone_smallJumpShell h)
  -- The shells exhaust the marks of size at most `1` except for `0`, where both sides vanish.
  have hp : (Ioc 0 t ×ˢ {r : ℝ | |r| ≤ 1}).indicator Prod.snd p =
      (⋃ n, Ioc 0 t ×ˢ smallJumpShell n).indicator Prod.snd p := by
    classical
    rw [← prod_iUnion, iUnion_smallJumpShell]
    by_cases h0 : p.2 = 0 <;> simp [indicator_apply, h0]
  rw [hp]
  exact (hmono.tendsto_indicator _ Prod.snd p).mono_right (pure_le_nhds _)

/-- For a Poisson random measure of intensity `Leb ⊗ ν` and a shell of finite `ν`-measure, the
shell sum is integrable. -/
theorem IsPoissonRandomMeasure.integrable_compensatedShellSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hn : ν (smallJumpShell n) < ∞)
    (t : ℝ≥0) : Integrable (compensatedShellSum N ν n t) P := by
  have := hN.isProbabilityMeasure
  have hA := measurableSet_Ioc.prod (measurableSet_smallJumpShell n) (s := Ioc 0 t)
  simp_rw [funext (compensatedShellSum_def N ν n t)]
  exact ((hN.restrict hA).integrable_integral (integrableOn_snd_Ioc_prod_smallJumpShell hn t)).sub
    (integrable_const _)

/-- **The shell sums are centred.** For a Poisson random measure `N` of intensity `Leb ⊗ ν` and a
shell `S_n` of finite `ν`-measure, `E M^n_t = 0`. -/
theorem IsPoissonRandomMeasure.integral_compensatedShellSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hn : ν (smallJumpShell n) < ∞)
    (t : ℝ≥0) : ∫ ω, compensatedShellSum N ν n t ω ∂P = 0 := by
  have := hN.isProbabilityMeasure
  have hA := measurableSet_Ioc.prod (measurableSet_smallJumpShell n) (s := Ioc 0 t)
  have hint := integrableOn_snd_Ioc_prod_smallJumpShell hn t
  simp_rw [compensatedShellSum_def]
  rw [integral_sub ((hN.restrict hA).integrable_integral hint) (integrable_const _),
    (hN.restrict hA).integral_integral hint,
    Measure.setIntegral_nnvolume_prod_Ioc_fun_snd ν (fun r ↦ r)]
  simp

/-- **The characteristic function of a shell sum.** For a Poisson random measure `N` of
intensity `Leb ⊗ ν` and a shell `S_n` of finite `ν`-measure,
`E e^{iuM^n_t} = exp (t ∫_{S_n} (e^{iur} - 1 - iur) dν)`. -/
theorem IsPoissonRandomMeasure.charFun_map_compensatedShellSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hn : ν (smallJumpShell n) < ∞)
    (t : ℝ≥0) (u : ℝ) :
    charFun (P.map (compensatedShellSum N ν n t)) u =
      cexp ((t : ℂ) *
        ∫ r in smallJumpShell n, (cexp ((u * r : ℝ) * I) - 1 - (u * r : ℝ) * I) ∂ν) := by
  -- Integrability of the two parts of the exponent on the shell.
  have hS := measurableSet_smallJumpShell n
  have hint₁ : IntegrableOn (fun r : ℝ ↦ cexp ((u * r : ℝ) * I) - 1) (smallJumpShell n) ν :=
    IntegrableOn.of_bound hn (by fun_prop) 2 (ae_of_all _ fun r ↦ by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_exp_ofReal_mul_I, norm_one]
      norm_num)
  have hint₂ : IntegrableOn (fun r : ℝ ↦ ((u * r : ℝ) : ℂ) * I) (smallJumpShell n) ν :=
    IntegrableOn.of_bound hn (by fun_prop) |u| ((ae_restrict_iff' hS).2 (ae_of_all _
      fun r hr ↦ by
        rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg u) hr.2))
  -- The shell sum is the uncompensated sum `Y` translated by the compensator.
  set Y : Ω → ℝ := fun ω ↦ ∫ p in Ioc 0 t ×ˢ smallJumpShell n, p.2 ∂N ω with hYdef
  have hY : Measurable Y := (measurable_snd.stronglyMeasurable.setIntegral_measure
    hN.measurable (measurableSet_Ioc.prod hS)).measurable
  have hmap : P.map (compensatedShellSum N ν n t) =
      (P.map Y).map (· + -((t : ℝ) * ∫ r in smallJumpShell n, r ∂ν)) := by
    rw [Measure.map_map (measurable_add_const _) hY]
    exact congrArg P.map (funext fun ω ↦ by rw [compensatedShellSum_def, sub_eq_add_neg]; rfl)
  rw [hmap, charFun_map_add_const, hYdef, hN.charFun_map_setIntegral
    measurable_snd.aestronglyMeasurable
    (measurableSet_Ioc.prod hS) (nnvolume_prod_Ioc_smallJumpShell_lt_top hn t),
    Measure.setIntegral_nnvolume_prod_Ioc_fun_snd ν (fun r ↦ cexp ((u * r : ℝ) * I) - 1),
    tsub_zero, ← Complex.exp_add, integral_sub hint₁ hint₂]
  congr 1
  have hc : ∫ r in smallJumpShell n, ((u * r : ℝ) : ℂ) * I ∂ν =
      (u : ℂ) * I * ((∫ r in smallJumpShell n, r ∂ν : ℝ) : ℂ) := by
    rw [integral_mul_const, integral_complex_ofReal, integral_const_mul]
    push_cast
    ring
  rw [hc, Complex.real_smul, Real.inner_apply]
  push_cast
  ring

/-- **The shell sums are Lévy processes.** For a Poisson random measure `N` of intensity `Leb ⊗ ν`
and a shell `S_n` of finite `ν`-measure, `M^n` is a Lévy process: the sum of the marks of `N` in
`S_n` with a deterministic drift. -/
theorem IsPoissonRandomMeasure.isLevyProcess_compensatedShellSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hn : ν (smallJumpShell n) < ∞) :
    IsLevyProcess (compensatedShellSum N ν n) P := by
  convert (hN.isLevyProcess_setIntegral_Ioc_prod measurable_id (measurableSet_smallJumpShell n)
    hn).affine (-∫ r in smallJumpShell n, r ∂ν) 1 using 3 with t ω
  rw [compensatedShellSum_def]
  simp only [id_eq]
  ring

end Poisson

/-! ### The compensated sum of the small marks -/

/-- The compensated sum of the small marks `M_t = ∫_{(0,t] × {|r| ≤ 1}} r (N - Leb ⊗ ν)(ds, dr)`:
the limit of the shell sums `M^n_t` as `n → ∞` at the outcomes where it exists, and `0` at the
others. -/
noncomputable def compensatedSmallJumps (N : Ω → Measure (ℝ≥0 × ℝ)) (ν : Measure ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  {ω' | ∃ c, Tendsto (fun n : ℕ ↦ compensatedShellSum N ν n t ω') atTop (𝓝 c)}.indicator
    (fun ω' ↦ limUnder atTop fun n : ℕ ↦ compensatedShellSum N ν n t ω') ω

/-- The defining formula of the compensated sum of the small marks. -/
theorem compensatedSmallJumps_def (N : Ω → Measure (ℝ≥0 × ℝ)) (ν : Measure ℝ) (t : ℝ≥0)
    (ω : Ω) : compensatedSmallJumps N ν t ω =
      {ω' | ∃ c, Tendsto (fun n : ℕ ↦ compensatedShellSum N ν n t ω') atTop (𝓝 c)}.indicator
        (fun ω' ↦ limUnder atTop fun n : ℕ ↦ compensatedShellSum N ν n t ω') ω :=
  (rfl)

variable {t : ℝ≥0} {ω : Ω}

/-- Where the shell sums converge, they converge to `M_t`. -/
theorem tendsto_compensatedShellSum
    (h : ∃ c, Tendsto (fun n : ℕ ↦ compensatedShellSum N ν n t ω) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ compensatedShellSum N ν n t ω) atTop
      (𝓝 (compensatedSmallJumps N ν t ω)) := by
  rw [compensatedSmallJumps_def, indicator_of_mem (by exact h)]
  exact tendsto_nhds_limUnder h

/-- If the shell sums converge to `c` at `ω`, then `M_t(ω) = c`. -/
theorem compensatedSmallJumps_eq_of_tendsto {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ compensatedShellSum N ν n t ω) atTop (𝓝 c)) :
    compensatedSmallJumps N ν t ω = c :=
  tendsto_nhds_unique (tendsto_compensatedShellSum ⟨c, h⟩) h

/-- Where the shell sums diverge, `M_t` is `0` by convention. -/
theorem compensatedSmallJumps_eq_zero_of_not_exists_tendsto
    (h : ¬∃ c, Tendsto (fun n : ℕ ↦ compensatedShellSum N ν n t ω) atTop (𝓝 c)) :
    compensatedSmallJumps N ν t ω = 0 := by
  rw [compensatedSmallJumps_def, indicator_of_notMem (by exact h)]

/-- The compensated sum of the small marks vanishes at time `0`. -/
@[simp]
theorem compensatedSmallJumps_time_zero (N : Ω → Measure (ℝ≥0 × ℝ)) (ν : Measure ℝ) :
    compensatedSmallJumps N ν 0 = 0 := by
  ext ω
  exact compensatedSmallJumps_eq_of_tendsto (by simp)

/-- **No small marks.** If `ν` gives no mass to the marks `r ≠ 0` with `|r| ≤ 1`, then almost surely
the compensated sum of the small marks vanishes at all times. The mass of `ν` at `0` may be
infinite. -/
theorem IsPoissonRandomMeasure.ae_compensatedSmallJumps_eq_zero [SFinite ν] [MeasurableSpace Ω]
    {P : Measure Ω} (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∀ᵐ r ∂ν, |r| ≤ 1 → r = 0) : ∀ᵐ ω ∂P, ∀ t, compensatedSmallJumps N ν t ω = 0 := by
  have hshell : ∀ n, ν (smallJumpShell n) = 0 := by
    rw [← measure_iUnion_null_iff, iUnion_smallJumpShell]
    simpa only [ae_iff, Classical.not_imp, ne_eq, and_comm] using hν
  filter_upwards [ae_all_iff.2 fun n ↦ hN.ae_eq_zero (A := univ ×ˢ smallJumpShell n)
    (by simp [Measure.prod_prod, hshell n])] with ω hω t
  refine compensatedSmallJumps_eq_of_tendsto (tendsto_const_nhds.congr fun n ↦ ?_)
  rw [compensatedShellSum_def, setIntegral_measure_zero _ (hshell n), setIntegral_measure_zero _
    (measure_mono_null (prod_mono_left (subset_univ _)) (hω n)), mul_zero, sub_zero]

/-- **Marks of one size.** For a Poisson random measure `N` of intensity `Leb ⊗ r δ_a`, almost
surely, for all `n` and `t`, the shell sum `M^n_t` is `a (N((0, t] × ℝ) - r t)` if `a ∈ S_n`, and
`0` otherwise. -/
theorem IsPoissonRandomMeasure.ae_forall_compensatedShellSum_smul_dirac_eq [MeasurableSpace Ω]
    {P : Measure Ω} {r : ℝ≥0} {a : ℝ}
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod (r • Measure.dirac a))) :
    ∀ᵐ ω ∂P, ∀ n t, compensatedShellSum N (r • Measure.dirac a) n t ω =
      (smallJumpShell n).indicator (fun x ↦ x * ((N ω).real (Ioc 0 t ×ˢ univ) - r * t)) a := by
  classical
  -- Almost surely, all marks are equal to `a`.
  have h1 : nnvolume.prod (r • Measure.dirac a) (univ ×ˢ {a}ᶜ) = 0 := by
    simp [Measure.prod_prod]
  filter_upwards [hN.ae_eq_zero h1] with ω hω n t
  have hae : ∀ᵐ p ∂N ω, p.2 = a := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hω] with p hp
    simpa using hp
  have hset : (N ω).real (Ioc 0 t ×ˢ smallJumpShell n) =
      (smallJumpShell n).indicator (fun _ ↦ (N ω).real (Ioc 0 t ×ˢ univ)) a := by
    by_cases ha : a ∈ smallJumpShell n
    · rw [indicator_of_mem ha]
      refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hae] with p hp
      simp [mem_prod, hp, ha]
    · rw [indicator_of_notMem ha]
      have h0 : N ω (Ioc 0 t ×ˢ smallJumpShell n) = 0 := by
        refine measure_mono_null ?_ hω
        rintro p ⟨-, hp⟩
        exact ⟨mem_univ _, fun h ↦ ha (h ▸ hp)⟩
      simp [Measure.real, h0]
  rw [compensatedShellSum_def, integral_congr_ae (ae_restrict_of_ae hae), setIntegral_const, hset]
  by_cases ha : a ∈ smallJumpShell n
  · simp [ha, setIntegral_dirac, NNReal.smul_def]
    ring
  · simp [ha]

/-- **Marks of one size at most `1`.** For a Poisson random measure `N` of intensity `Leb ⊗ r δ_a`
with `|a| ≤ 1`, almost surely, for all `t`, the compensated sum of the small marks is
`M_t = a (N((0, t] × ℝ) - r t)`. -/
theorem IsPoissonRandomMeasure.ae_forall_compensatedSmallJumps_smul_dirac_eq [MeasurableSpace Ω]
    {P : Measure Ω} {r : ℝ≥0} {a : ℝ} (ha : |a| ≤ 1)
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod (r • Measure.dirac a))) :
    ∀ᵐ ω ∂P, ∀ t, compensatedSmallJumps N (r • Measure.dirac a) t ω =
      a * ((N ω).real (Ioc 0 t ×ˢ univ) - r * t) := by
  -- From some `n` on, `a ∈ S_n` or `a = 0`, and the shell sums are `a (N((0, t] × ℝ) - r t)`.
  have hev : ∀ᶠ n in atTop, ∀ c : ℝ, (smallJumpShell n).indicator (fun x ↦ x * c) a = a * c := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    obtain ⟨m, hm⟩ := mem_iUnion.1 (iUnion_smallJumpShell.symm ▸ ⟨ha0, ha⟩ :
      a ∈ ⋃ n, smallJumpShell n)
    filter_upwards [eventually_ge_atTop m] with n hn c
    exact indicator_of_mem (monotone_smallJumpShell hn hm) _
  filter_upwards [hN.ae_forall_compensatedShellSum_smul_dirac_eq] with ω hω t
  refine compensatedSmallJumps_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [hev] with n hn
  rw [hω, hn]

/-- The compensated sum of the small marks is measurable when the random measure is. -/
@[fun_prop]
theorem measurable_compensatedSmallJumps [MeasurableSpace Ω] (hN : Measurable N)
    (ν : Measure ℝ) (t : ℝ≥0) :
    Measurable (compensatedSmallJumps N ν t) := by
  have hm (n : ℕ) : StronglyMeasurable (compensatedShellSum N ν n t) :=
    (measurable_compensatedShellSum hN ν n t).stronglyMeasurable
  simp_rw [funext (compensatedSmallJumps_def N ν t)]
  exact (StronglyMeasurable.limUnder hm).measurable.indicator
    (StronglyMeasurable.measurableSet_exists_tendsto hm)

/-- **The limit of the characteristic functions of the shell sums.** For a Poisson random measure
`N` of intensity `Leb ⊗ ν` with `∫_{|r| ≤ 1} r² dν < ∞`, the characteristic functions of the shell
sums `M^n_t` converge to `exp (t ∫_{|r| ≤ 1} (e^{iur} - 1 - iur) dν)` as `n → ∞`. -/
theorem IsPoissonRandomMeasure.tendsto_charFun_map_compensatedShellSum [SFinite ν]
    [MeasurableSpace Ω] {P : Measure Ω} (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) (u : ℝ) :
    Tendsto (fun n ↦ charFun (P.map (compensatedShellSum N ν n t)) u) atTop
      (𝓝 (cexp ((t : ℂ) *
        ∫ r in {r : ℝ | |r| ≤ 1}, (cexp ((u * r : ℝ) * I) - 1 - (u * r : ℝ) * I) ∂ν))) := by
  have hsq : IntegrableOn (fun r : ℝ ↦ r ^ 2) {r : ℝ | |r| ≤ 1} ν :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun r ↦ sq_nonneg r)).1 hν.ne
  simp_rw [hN.charFun_map_compensatedShellSum (measure_smallJumpShell_lt_top hν _) t u]
  exact ((tendsto_setIntegral_smallJumpShell (integrable_cexp_ofReal_mul_I_sub_one_sub hsq u)
    (by simp)).const_mul _).cexp

end TauCeti.Probability
