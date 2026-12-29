/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.ShellSum
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Int
import TauCeti.Probability.LevyProcesses.CompensatedSmallJumps

/-!
# Examples: the compensated sum of the small jumps

Let `N` be a Poisson random measure on `ℝ≥0 × ℝ` of intensity `ds ⊗ ν`. If
`∫_{|r| ≤ 1} r² dν < ∞`, then almost surely the shell sums of `N` converge, uniformly on bounded
time intervals, to the compensated sum `M` of the marks of size at most `1`. Here `M` and the shell
sums are computed for two measures `ν`.

* For `ν = 0`, almost surely all shell sums and `M` vanish. Convergence can fail on a null event:
  the random measure `harmonicPoints` is a Poisson random measure of intensity `0`, but at one
  outcome, of probability `0`, its points are `(1, 1 / k)` for `k ≥ 1`. There the shell sums at time
  `1` are the harmonic numbers, while `M` is `0` because they diverge.
* For `ν = r δ₁`, almost surely the shell sums over `S_n`, `n ≥ 1`, and `M` are all equal to the
  number of points of `N` up to time `t` minus `r t`: this is the compensated Poisson process
  (`ae_compensatedShellSum_eq_and_compensatedSmallJumps_eq_of_smul_dirac_one`). It is the case
  `a = 1` of the formulas for `ν = r δ_a` in
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_forall_compensatedShellSum_smul_dirac_eq` and
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_forall_compensatedSmallJumps_smul_dirac_eq`.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, the proof of
  Theorem 9.12.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.CompensatedSmallJumps

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ)}

/-! ### No marks -/

/-- For `ν = 0`, almost surely every shell sum vanishes, and so does the compensated sum. -/
example (hN : IsPoissonRandomMeasure P N (nnvolume.prod 0)) :
    ∀ᵐ ω ∂P, ∀ t, (∀ n, compensatedShellSum N 0 n t ω = 0) ∧ compensatedSmallJumps N 0 t ω = 0 := by
  rw [Measure.prod_zero] at hN
  filter_upwards [hN.ae_eq_zero_measure] with ω hω t
  have h (n : ℕ) : compensatedShellSum N 0 n t ω = 0 := by simp [compensatedShellSum_def, hω]
  exact ⟨h, compensatedSmallJumps_eq_of_tendsto (by simp [h])⟩

/-- The random measure on the two outcomes `true` and `false` which is `0` at `true` and has the
points `(1, 1 / k)`, `k ≥ 1`, at `false`. -/
noncomputable def harmonicPoints (ω : Bool) : Measure (ℝ≥0 × ℝ) :=
  if ω then 0 else Measure.sum fun k : ℕ ↦ Measure.dirac (1, ((k : ℝ) + 1)⁻¹)

/-- The outcome `true` carries no points. -/
@[simp]
theorem harmonicPoints_true : harmonicPoints true = 0 := by
  simp [harmonicPoints]

/-- The points at the outcome `false`. -/
theorem harmonicPoints_false :
    harmonicPoints false = Measure.sum fun k : ℕ ↦ Measure.dirac (1, ((k : ℝ) + 1)⁻¹) := by
  simp [harmonicPoints]

/-- When the outcome `true` has probability `1`, `harmonicPoints` is a Poisson random measure of
intensity `0`. -/
theorem isPoissonRandomMeasure_harmonicPoints :
    IsPoissonRandomMeasure (Measure.dirac true) harmonicPoints (nnvolume.prod 0) := by
  rw [Measure.prod_zero, isPoissonRandomMeasure_zero_iff]
  exact ⟨measurable_from_top, by simp [ae_dirac_eq]⟩

/-- At the outcome `false`, the shell sum of `harmonicPoints` over `S_n` is the harmonic number
`1 + 1 / 2 + ⋯ + 1 / n` from time `1` on. -/
theorem compensatedShellSum_harmonicPoints_false (n : ℕ) {t : ℝ≥0} (ht : 1 ≤ t) :
    compensatedShellSum harmonicPoints 0 n t false = harmonic n := by
  have hmem (k : ℕ) : ((1 : ℝ≥0), ((k : ℝ) + 1)⁻¹) ∈ Ioc 0 t ×ˢ smallJumpShell n ↔ k < n := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [mem_prod, mem_smallJumpShell, abs_of_pos (inv_pos.2 hk),
      inv_lt_inv₀ (by positivity) hk, inv_le_one₀ hk]
    simp [ht]
  have hzero (k : ℕ) (hk : k ∉ Finset.range n) : (Ioc 0 t ×ˢ smallJumpShell n).indicator
      (fun p : ℝ≥0 × ℝ ↦ p.2) (1, ((k : ℝ) + 1)⁻¹) = 0 :=
    indicator_of_notMem (by simpa [hmem] using hk) _
  have hsum := integral_sum_dirac_eq_tsum (x := fun k : ℕ ↦ ((1 : ℝ≥0), ((k : ℝ) + 1)⁻¹))
    (c := fun _ ↦ 1) (f := (Ioc 0 t ×ˢ smallJumpShell n).indicator fun p : ℝ≥0 × ℝ ↦ p.2)
    (by simp) (summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ by simp [hzero k hk])
  simp only [one_smul, ENNReal.toReal_one] at hsum
  rw [compensatedShellSum_def, harmonicPoints_false,
    ← integral_indicator (measurableSet_Ioc.prod (measurableSet_smallJumpShell n)), hsum,
    tsum_eq_sum hzero, harmonic]
  simp only [Measure.restrict_zero, integral_zero_measure, mul_zero, sub_zero]
  push_cast
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [indicator_of_mem ((hmem k).2 (Finset.mem_range.1 hk))]

/-- At the outcome `false`, the shell sums of `harmonicPoints` tend to infinity from time `1`
on. -/
theorem tendsto_compensatedShellSum_harmonicPoints_false {t : ℝ≥0} (ht : 1 ≤ t) :
    Tendsto (fun n ↦ compensatedShellSum harmonicPoints 0 n t false) atTop atTop := by
  refine Real.tendsto_sum_range_one_div_nat_succ_atTop.congr fun n ↦ ?_
  rw [compensatedShellSum_harmonicPoints_false n ht, harmonic]
  simp

/-- At the outcome `false`, the compensated sum of `harmonicPoints` is `0` from time `1` on, by the
convention for a divergent limit. -/
theorem compensatedSmallJumps_harmonicPoints_false {t : ℝ≥0} (ht : 1 ≤ t) :
    compensatedSmallJumps harmonicPoints 0 t false = 0 :=
  compensatedSmallJumps_eq_zero_of_not_exists_tendsto fun ⟨c, hc⟩ ↦
    not_tendsto_nhds_of_tendsto_atTop (tendsto_compensatedShellSum_harmonicPoints_false ht) c hc

/-- At the outcome `false`, no shell sum of `harmonicPoints` over `S_n`, `n ≥ 1`, is equal to the
compensated sum at time `1`. -/
example {n : ℕ} (hn : n ≠ 0) : compensatedShellSum harmonicPoints 0 n 1 false ≠
    compensatedSmallJumps harmonicPoints 0 1 false := by
  rw [compensatedShellSum_harmonicPoints_false n le_rfl,
    compensatedSmallJumps_harmonicPoints_false le_rfl]
  exact_mod_cast (harmonic_pos hn).ne'

/-- **The exceptional null set cannot be dropped.** The random measure `harmonicPoints` is Poisson
of intensity `0`, but at the outcome `false`, of probability `0`, its shell sums do not converge to
the compensated sum, even at the single time `1`. -/
example : (Measure.dirac true : Measure Bool) {false} = 0 ∧
    ¬ Tendsto (fun n ↦ compensatedShellSum harmonicPoints 0 n 1 false) atTop
      (𝓝 (compensatedSmallJumps harmonicPoints 0 1 false)) :=
  ⟨by simp, not_tendsto_nhds_of_tendsto_atTop
    (tendsto_compensatedShellSum_harmonicPoints_false le_rfl) _⟩

/-- The shell sums of `harmonicPoints` converge to the compensated sum uniformly on bounded time
intervals at almost every outcome, but at the outcome `false` they do not converge uniformly on
`[0, 1]`. -/
example : (∀ᵐ ω ∂Measure.dirac true, ∀ T : ℝ≥0,
      TendstoUniformlyOn (fun n t ↦ compensatedShellSum harmonicPoints 0 n t ω)
        (fun t ↦ compensatedSmallJumps harmonicPoints 0 t ω) atTop (Iic T)) ∧
    ¬ TendstoUniformlyOn (fun n t ↦ compensatedShellSum harmonicPoints 0 n t false)
        (fun t ↦ compensatedSmallJumps harmonicPoints 0 t false) atTop (Iic 1) :=
  ⟨isPoissonRandomMeasure_harmonicPoints.ae_tendstoUniformlyOn_compensatedShellSum (by simp),
    fun h ↦ not_tendsto_nhds_of_tendsto_atTop
      (tendsto_compensatedShellSum_harmonicPoints_false le_rfl) _ (h.tendsto_at self_mem_Iic)⟩

/-! ### Marks equal to one -/

/-- **The compensated Poisson process.** For `ν = r δ₁`, almost surely, at all times `t`, the shell
sums over `S_n`, `n ≥ 1`, and the compensated sum are all equal to the number of points up to time
`t` minus `r t`. The shell `S_0` is empty, so its shell sum is `0`. -/
theorem ae_compensatedShellSum_eq_and_compensatedSmallJumps_eq_of_smul_dirac_one {r : ℝ≥0}
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod (r • Measure.dirac 1))) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∀ n ≠ 0, compensatedShellSum N (r • Measure.dirac 1) n t ω =
        (N ω).real (Ioc 0 t ×ˢ univ) - r * t) ∧
      compensatedSmallJumps N (r • Measure.dirac 1) t ω =
        (N ω).real (Ioc 0 t ×ˢ univ) - r * t := by
  filter_upwards [hN.ae_forall_compensatedShellSum_smul_dirac_eq,
    hN.ae_forall_compensatedSmallJumps_smul_dirac_eq (by simp)] with ω hS hM t
  refine ⟨fun n hn ↦ ?_, by simpa using hM t⟩
  have hmem : (1 : ℝ) ∈ smallJumpShell n := by
    rw [mem_smallJumpShell, abs_one]
    exact ⟨inv_lt_one_of_one_lt₀ (by simpa using Nat.pos_of_ne_zero hn), le_rfl⟩
  simpa [indicator_of_mem hmem] using hS n t

end TauCeti.Examples.CompensatedSmallJumps
