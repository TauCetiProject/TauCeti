/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.Probability.PointProcess.Poisson.ComplexMGF
import TauCeti.Probability.PointProcess.Poisson.Intensity
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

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
sum `M^n_t` has mean `0` and characteristic function `exp (t ∫_{S_n} (e^{iur} - 1 - iur) dν)`
whenever `ν (S_n) < ∞`. When `∫_{|r| ≤ 1} r² dν < ∞`, every shell has finite measure, the
exponents converge to `t ∫_{|r| ≤ 1} (e^{iur} - 1 - iur) dν`, and so wherever the shell sums
converge almost surely the limit `M_t` has the corresponding characteristic function.

## Main definitions

* `TauCeti.Probability.smallJumpShell`: the shell `S_n`.
* `TauCeti.Probability.compensatedShellSum`: the shell sum `M^n_t`.
* `TauCeti.Probability.compensatedSmallJumps`: the compensated sum of the small marks `M_t`.

## Main results

* `TauCeti.Probability.measure_smallJumpShell_lt_top`: `ν (S_n) < ∞` when
  `∫_{|r| ≤ 1} r² dν < ∞`.
* `TauCeti.Probability.measurable_compensatedSmallJumps`: `M_t` is measurable when `N` is.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_compensatedShellSum`: `E M^n_t = 0`.
* `TauCeti.Probability.IsPoissonRandomMeasure.charFun_map_compensatedShellSum`: the
  characteristic function of `M^n_t`.
* `TauCeti.Probability.tendsto_setIntegral_smallJumpShell`: integrals over the shells tend to the
  integral over `{|r| ≤ 1}` for an integrand vanishing at `0`.
* `TauCeti.Probability.IsPoissonRandomMeasure.charFun_map_compensatedSmallJumps_of_ae_tendsto`:
  the characteristic function `exp (t ∫_{|r| ≤ 1} (e^{iur} - 1 - iur) dν)` of `M_t`, when the
  shell sums converge almost surely.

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
  calc ν (smallJumpShell n) = ∫⁻ _ in smallJumpShell n, 1 ∂ν := (setLIntegral_one _).symm
    _ ≤ ∫⁻ r in smallJumpShell n, ENNReal.ofReal (((n : ℝ) + 1) ^ 2) * ENNReal.ofReal (r ^ 2)
          ∂ν := by
        refine setLIntegral_mono' (measurableSet_smallJumpShell n) fun r hr ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_sq_mul_sq_of_mem_smallJumpShell hr)
    _ = ENNReal.ofReal (((n : ℝ) + 1) ^ 2) * ∫⁻ r in smallJumpShell n, ENNReal.ofReal (r ^ 2) ∂ν :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ 2) *
          ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν := by
        gcongr
        exact smallJumpShell_subset n
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν

/-- **Integrals over the shells.** For `g` integrable on `{|r| ≤ 1}` with `g 0 = 0`, the
integrals of `g` over the shells `S_n` tend to its integral over `{|r| ≤ 1}`. -/
theorem tendsto_setIntegral_smallJumpShell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure ℝ} {g : ℝ → E} (hg : IntegrableOn g {r : ℝ | |r| ≤ 1} ν) (hg0 : g 0 = 0) :
    Tendsto (fun n ↦ ∫ r in smallJumpShell n, g r ∂ν) atTop
      (𝓝 (∫ r in {r : ℝ | |r| ≤ 1}, g r ∂ν)) := by
  have hlim := tendsto_setIntegral_of_monotone measurableSet_smallJumpShell
    monotone_smallJumpShell (hg.mono_set (iUnion_subset smallJumpShell_subset))
  have hind : {r : ℝ | r ≠ 0 ∧ |r| ≤ 1}.indicator g = {r : ℝ | |r| ≤ 1}.indicator g := by
    ext r
    by_cases hr : r = 0
    · simp [hr, hg0]
    · simp [indicator, hr]
  have hm₁ : MeasurableSet {r : ℝ | r ≠ 0 ∧ |r| ≤ 1} :=
    (measurableSet_singleton 0).compl.inter (measurableSet_le measurable_norm measurable_const)
  have hm₂ : MeasurableSet {r : ℝ | |r| ≤ 1} := measurableSet_le measurable_norm measurable_const
  rwa [iUnion_smallJumpShell, ← integral_indicator hm₁, hind, integral_indicator hm₂] at hlim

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

/-- The integral of the mark over a measurable set is measurable in `ω` when `N` is. -/
private theorem measurable_setIntegral_snd (hN : Measurable N) {A : Set (ℝ≥0 × ℝ)}
    (hA : MeasurableSet A) : Measurable fun ω ↦ ∫ p in A, p.2 ∂N ω := by
  simp_rw [← integral_indicator hA]
  exact ((measurable_snd.indicator hA).stronglyMeasurable.integral_kernel
    (κ := ⟨N, hN⟩)).measurable

/-- The shell sums are measurable when the random measure is. -/
theorem measurable_compensatedShellSum (hN : Measurable N) (ν : Measure ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (compensatedShellSum N ν n t) := by
  simp_rw [funext (compensatedShellSum_def N ν n t)]
  exact (measurable_setIntegral_snd hN (measurableSet_Ioc.prod
    (measurableSet_smallJumpShell n))).sub_const _

/-- Over a rectangle `(0, t] × B`, integrating a function of the mark against `Leb ⊗ ν` gives `t`
times its integral over `B`. -/
private theorem setIntegral_Ioc_prod_comp_snd [SFinite ν] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) (t : ℝ≥0) (B : Set ℝ) :
    ∫ p in Ioc 0 t ×ˢ B, g p.2 ∂(nnvolume.prod ν) = (t : ℝ) • ∫ r in B, g r ∂ν := by
  rw [← Measure.prod_restrict, integral_fun_snd]
  simp [measureReal_def]

end Measurable

section Poisson

variable [MeasurableSpace Ω] {P : Measure Ω} [SFinite ν] {n : ℕ}

/-- The rectangle `(0, t] × S_n` has finite intensity when `ν (S_n) < ∞`. -/
private theorem nnvolume_prod_Ioc_smallJumpShell_lt_top (hn : ν (smallJumpShell n) < ∞)
    (t : ℝ≥0) : nnvolume.prod ν (Ioc 0 t ×ˢ smallJumpShell n) < ∞ := by
  rw [Measure.nnvolume_prod_Ioc]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hn

/-- The mark is integrable against `Leb ⊗ ν` on `(0, t] × S_n` when `ν (S_n) < ∞`. -/
private theorem integrableOn_snd_Ioc_prod_smallJumpShell (hn : ν (smallJumpShell n) < ∞)
    (t : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × ℝ ↦ p.2) (Ioc 0 t ×ˢ smallJumpShell n) (nnvolume.prod ν) := by
  refine IntegrableOn.of_bound (nnvolume_prod_Ioc_smallJumpShell_lt_top hn t)
    measurable_snd.aestronglyMeasurable 1 ?_
  refine (ae_restrict_iff' (measurableSet_Ioc.prod (measurableSet_smallJumpShell n))).2
    (ae_of_all _ fun p hp ↦ ?_)
  simpa only [Real.norm_eq_abs] using hp.2.2

/-- For a Poisson random measure of intensity `Leb ⊗ ν` and a shell of finite `ν`-measure, the
shell sum is integrable. -/
theorem IsPoissonRandomMeasure.integrable_compensatedShellSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hn : ν (smallJumpShell n) < ∞)
    (t : ℝ≥0) : Integrable (compensatedShellSum N ν n t) P := by
  have := hN.isProbabilityMeasure
  have hA := measurableSet_Ioc.prod (measurableSet_smallJumpShell n) (s := Ioc 0 t)
  have hY := hN.integrable_integral
    ((integrable_indicator_iff hA).2 (integrableOn_snd_Ioc_prod_smallJumpShell hn t))
  simp_rw [integral_indicator hA] at hY
  simp_rw [funext (compensatedShellSum_def N ν n t)]
  exact hY.sub (integrable_const _)

/-- **The shell sums are centred.** For a Poisson random measure `N` of intensity `Leb ⊗ ν` and a
shell `S_n` of finite `ν`-measure, `E M^n_t = 0`. -/
theorem IsPoissonRandomMeasure.integral_compensatedShellSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hn : ν (smallJumpShell n) < ∞)
    (t : ℝ≥0) : ∫ ω, compensatedShellSum N ν n t ω ∂P = 0 := by
  have := hN.isProbabilityMeasure
  have hA := measurableSet_Ioc.prod (measurableSet_smallJumpShell n) (s := Ioc 0 t)
  have hint := (integrable_indicator_iff hA).2 (integrableOn_snd_Ioc_prod_smallJumpShell hn t)
  have hY := hN.integral_integral hint
  have hYi := hN.integrable_integral hint
  simp_rw [integral_indicator hA] at hY hYi
  simp_rw [compensatedShellSum_def]
  rw [integral_sub hYi (integrable_const _), hY, setIntegral_Ioc_prod_comp_snd (fun r ↦ r)]
  simp

/-- The finite-window formula for the uncompensated shell sum `Y = ∫_{(0,t] × S_n} r dN`:
`E e^{iuY} = exp (t ∫_{S_n} (e^{iur} - 1) dν)`. -/
private theorem IsPoissonRandomMeasure.complexMGF_setIntegral_snd_smallJumpShell
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hn : ν (smallJumpShell n) < ∞)
    (t : ℝ≥0) (u : ℝ) :
    complexMGF (fun ω ↦ ∫ p in Ioc 0 t ×ˢ smallJumpShell n, p.2 ∂N ω) P (u * I) =
      cexp ((t : ℝ) • ∫ r in smallJumpShell n, (cexp ((u * r : ℝ) * I) - 1) ∂ν) := by
  set A := Ioc 0 t ×ˢ smallJumpShell n with hAdef
  have hA : MeasurableSet A := measurableSet_Ioc.prod (measurableSet_smallJumpShell n)
  set f : ℝ≥0 × ℝ → ℝ := A.indicator Prod.snd with hfdef
  have hfC (p : ℝ≥0 × ℝ) : |f p| ≤ 1 := by
    by_cases hp : p ∈ A
    · simpa [hfdef, hp] using hp.2.2
    · simp [hfdef, hp]
  have hsupp : nnvolume.prod ν (support f) < ∞ :=
    (measure_mono support_indicator_subset).trans_lt
      (nnvolume_prod_Ioc_smallJumpShell_lt_top hn t)
  have hY := hN.complexMGF_integral (measurable_snd.indicator hA) hfC hsupp (u * I)
  simp_rw [integral_indicator hA] at hY
  have hexp : (fun p : ℝ≥0 × ℝ ↦ cexp (u * I * (A.indicator Prod.snd p : ℝ)) - 1) =
      A.indicator fun p ↦ cexp ((u * p.2 : ℝ) * I) - 1 := by
    ext p
    by_cases hp : p ∈ A
    · simp only [indicator_of_mem hp, ofReal_mul]
      ring_nf
    · simp [hp]
  rwa [hexp, integral_indicator hA, hAdef,
    setIntegral_Ioc_prod_comp_snd (fun r ↦ cexp ((u * r : ℝ) * I) - 1)] at hY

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
  -- Remove the compensator.
  have hmeas : AEMeasurable (compensatedShellSum N ν n t) P :=
    (measurable_compensatedShellSum hN.measurable ν n t).aemeasurable
  rw [← complexMGF_mul_I hmeas]
  have hshift : complexMGF (compensatedShellSum N ν n t) P (u * I) =
      complexMGF (fun ω ↦ ∫ p in Ioc 0 t ×ˢ smallJumpShell n, p.2 ∂N ω) P (u * I) *
        cexp (-(u * I) * ((t : ℝ) * ∫ r in smallJumpShell n, r ∂ν : ℝ)) := by
    simp only [complexMGF, ← integral_mul_const, ← Complex.exp_add]
    congr with ω
    rw [compensatedShellSum_def]
    push_cast
    ring_nf
  rw [hshift, hN.complexMGF_setIntegral_snd_smallJumpShell hn t u, ← Complex.exp_add,
    integral_sub hint₁ hint₂]
  congr 1
  have hc : ∫ r in smallJumpShell n, ((u * r : ℝ) : ℂ) * I ∂ν =
      (u : ℂ) * I * ((∫ r in smallJumpShell n, r ∂ν : ℝ) : ℂ) := by
    rw [integral_mul_const, integral_complex_ofReal, integral_const_mul]
    push_cast
    ring
  rw [hc, Complex.real_smul]
  push_cast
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

/-- The compensated sum of the small marks is measurable when the random measure is. -/
theorem measurable_compensatedSmallJumps [MeasurableSpace Ω] (hN : Measurable N)
    (ν : Measure ℝ) (t : ℝ≥0) :
    Measurable (compensatedSmallJumps N ν t) := by
  have hm (n : ℕ) : StronglyMeasurable (compensatedShellSum N ν n t) :=
    (measurable_compensatedShellSum hN ν n t).stronglyMeasurable
  simp_rw [funext (compensatedSmallJumps_def N ν t)]
  exact (StronglyMeasurable.limUnder hm).measurable.indicator
    (StronglyMeasurable.measurableSet_exists_tendsto hm)

/-- The integrand `e^{iur} - 1 - iur` is integrable on `{|r| ≤ 1}` when `∫_{|r| ≤ 1} r² dν < ∞`,
being bounded by `u² r² / 2`. -/
private theorem integrableOn_cexp_sub_one_sub
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (u : ℝ) :
    IntegrableOn (fun r : ℝ ↦ cexp ((u * r : ℝ) * I) - 1 - (u * r : ℝ) * I)
      {r : ℝ | |r| ≤ 1} ν := by
  have hsq : IntegrableOn (fun r : ℝ ↦ r ^ 2) {r : ℝ | |r| ≤ 1} ν :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun r ↦ sq_nonneg r)).1 hν.ne
  refine (hsq.const_mul (u ^ 2 / 2)).mono' (by fun_prop) (ae_of_all _ fun r ↦ ?_)
  have h := norm_exp_ofReal_mul_I_sub_sum_le 2 (u * r)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add,
    Nat.factorial_two, Nat.cast_ofNat, sq_abs] at h
  calc ‖cexp ((u * r : ℝ) * I) - 1 - (u * r : ℝ) * I‖ ≤ (u * r) ^ 2 / 2 := by
        rw [sub_sub]; exact h
    _ = u ^ 2 / 2 * r ^ 2 := by ring

/-- **The characteristic function of the compensated sum of the small marks.** For a Poisson
random measure `N` of intensity `Leb ⊗ ν` with `∫_{|r| ≤ 1} r² dν < ∞`, if the shell sums `M^n_t`
converge almost surely, then `E e^{iuM_t} = exp (t ∫_{|r| ≤ 1} (e^{iur} - 1 - iur) dν)`. -/
theorem IsPoissonRandomMeasure.charFun_map_compensatedSmallJumps_of_ae_tendsto [SFinite ν]
    [MeasurableSpace Ω] {P : Measure Ω} (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞)
    (hconv : ∀ᵐ ω ∂P, ∃ c, Tendsto (fun n : ℕ ↦ compensatedShellSum N ν n t ω) atTop (𝓝 c))
    (u : ℝ) :
    charFun (P.map (compensatedSmallJumps N ν t)) u =
      cexp ((t : ℂ) *
        ∫ r in {r : ℝ | |r| ≤ 1}, (cexp ((u * r : ℝ) * I) - 1 - (u * r : ℝ) * I) ∂ν) := by
  have := hN.isProbabilityMeasure
  -- `charFun` of a measurable real random variable as an expectation.
  have hchar {Y : Ω → ℝ} (hY : Measurable Y) :
      charFun (P.map Y) u = ∫ ω, cexp ((u : ℂ) * Y ω * I) ∂P := by
    rw [charFun_apply, integral_map hY.aemeasurable (by fun_prop)]
    simp [RCLike.inner_apply]
  -- The characteristic functions of the shell sums converge to that of `M_t`.
  have hlim : Tendsto (fun n ↦ charFun (P.map (compensatedShellSum N ν n t)) u) atTop
      (𝓝 (charFun (P.map (compensatedSmallJumps N ν t)) u)) := by
    simp_rw [hchar (measurable_compensatedShellSum hN.measurable ν _ t),
      hchar (measurable_compensatedSmallJumps hN.measurable ν t)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ ?_) (integrable_const 1) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · have := measurable_compensatedShellSum hN.measurable ν n t
      fun_prop
    · rw [← ofReal_mul, norm_exp_ofReal_mul_I]
    filter_upwards [hconv] with ω hω
    exact ((((continuous_ofReal.tendsto _).comp
      (tendsto_compensatedShellSum hω)).const_mul (u : ℂ)).mul_const I).cexp
  -- The characteristic functions of the shell sums converge to the claimed limit.
  have hlim' : Tendsto (fun n ↦ charFun (P.map (compensatedShellSum N ν n t)) u) atTop
      (𝓝 (cexp ((t : ℂ) *
        ∫ r in {r : ℝ | |r| ≤ 1}, (cexp ((u * r : ℝ) * I) - 1 - (u * r : ℝ) * I) ∂ν))) := by
    simp_rw [hN.charFun_map_compensatedShellSum (measure_smallJumpShell_lt_top hν _) t u]
    exact ((tendsto_setIntegral_smallJumpShell (integrableOn_cexp_sub_one_sub hν u)
      (by simp)).const_mul _).cexp
  exact tendsto_nhds_unique hlim hlim'

end TauCeti.Probability
