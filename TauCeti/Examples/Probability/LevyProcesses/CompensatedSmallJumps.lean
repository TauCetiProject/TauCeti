/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.ShellSum
import Mathlib.Analysis.PSeries
import TauCeti.Probability.LevyProcesses.CompensatedSmallJumps

/-!
# Examples: the convergence of the compensated shell sums

Let `N` be a random measure on `ℝ≥0 × ℝ` and `ν` a measure on `ℝ`. The shell sums
`M^n_t = ∫_{(0,t] × S_n} r N(ds, dr) - t ∫_{S_n} r ν(dr)`, with `S_n = {r : (n + 1)⁻¹ < |r| ≤ 1}`,
converge almost surely, uniformly on bounded time intervals, to the compensated sum `M` of the
small marks, when `N` is a Poisson random measure of intensity `Leb ⊗ ν` with
`∫_{|r| ≤ 1} r² dν < ∞`: this is
`TauCeti.Probability.IsPoissonRandomMeasure.ae_tendstoUniformlyOn_compensatedShellSum`. This file
works the theorem out in three cases.

* For `ν = 0`, almost surely `N = 0`, and every shell sum and `M` vanish.
* The qualifier "almost surely" cannot be dropped. On `Bool` with the point mass at `true`, the
  random measure which is `0` at `true` and has the points `(1, 1 / k)`, `k ≥ 1`, at `false` is a
  Poisson random measure of intensity `0`. At `false` the shell sums at time `1` are the harmonic
  numbers `∑_{k ≤ n} 1 / k`, which tend to `∞`, so `M_1 = 0` by the convention for a divergent
  limit, and the shell sums do not converge to `M` uniformly on `[0, 1]`.
* For `ν = r δ_a`, all marks are almost surely equal to `a`. The shell sum `M^n_t` is then
  `a (N((0, t] × ℝ) - r t)` when `a ∈ S_n` and `0` otherwise, at all `n` and `t` simultaneously.
  If `|a| ≤ 1`, then `M_t = a (N((0, t] × ℝ) - r t)` for all `t`. These are
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_forall_compensatedShellSum_smul_dirac_eq` and
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_forall_compensatedSmallJumps_smul_dirac_eq`. For
  `a = 1` and `r = 1`, `S_0` is empty and `M^0 = 0`, while for `n ≥ 1` both `M^n` and `M` are the
  compensated Poisson process.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, the proof
  of Theorem 9.12.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.CompensatedSmallJumps

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ)}

/-! ### No marks -/

/-- **No marks.** For a Poisson random measure of intensity `Leb ⊗ 0`, almost surely every shell
sum and the compensated sum of the small marks vanish at all times. -/
example (hN : IsPoissonRandomMeasure P N (nnvolume.prod (0 : Measure ℝ))) :
    ∀ᵐ ω ∂P, ∀ t, (∀ n, compensatedShellSum N 0 n t ω = 0) ∧ compensatedSmallJumps N 0 t ω = 0 := by
  have hN0 := hN
  rw [Measure.prod_zero] at hN0
  filter_upwards [hN.ae_compensatedSmallJumps_eq_zero (by simp), hN0.ae_eq_zero_measure]
    with ω hM hω t
  exact ⟨fun n ↦ by simp [compensatedShellSum_def, hω], hM t⟩

/-! ### The qualifier "almost surely" is needed -/

/-- The points `(1, 1 / k)`, `k ≥ 1`: one point at time `1` with each mark `1 / k`. -/
noncomputable def harmonicMarks : Measure (ℝ≥0 × ℝ) :=
  Measure.sum fun k : ℕ ↦ Measure.dirac (1, ((k : ℝ) + 1)⁻¹)

/-- `harmonicMarks` is the sum of the point masses at `(1, 1 / k)`, `k ≥ 1`. -/
theorem harmonicMarks_def :
    harmonicMarks = Measure.sum fun k : ℕ ↦ Measure.dirac (1, ((k : ℝ) + 1)⁻¹) := (rfl)

/-- The random measure on `Bool` which is `0` at `true` and `harmonicMarks` at `false`. -/
noncomputable def harmonicRandomMeasure (b : Bool) : Measure (ℝ≥0 × ℝ) :=
  if b then 0 else harmonicMarks

/-- At `true`, `harmonicRandomMeasure` is `0`. -/
@[simp]
theorem harmonicRandomMeasure_true : harmonicRandomMeasure true = 0 := by
  simp [harmonicRandomMeasure]

/-- At `false`, `harmonicRandomMeasure` is `harmonicMarks`. -/
@[simp]
theorem harmonicRandomMeasure_false : harmonicRandomMeasure false = harmonicMarks := by
  simp [harmonicRandomMeasure]

/-- Under the point mass at `true`, `harmonicRandomMeasure` is almost surely `0`, so it is a Poisson
random measure of intensity `Leb ⊗ 0`. -/
theorem isPoissonRandomMeasure_harmonicRandomMeasure :
    IsPoissonRandomMeasure (Measure.dirac true) harmonicRandomMeasure
      (nnvolume.prod (0 : Measure ℝ)) := by
  rw [Measure.prod_zero]
  exact isPoissonRandomMeasure_zero_iff.2 ⟨.of_discrete, by simp [ae_dirac_eq]⟩

/-- In the window `(0, 1] × S_n`, `harmonicMarks` has the points `(1, 1 / k)`, `1 ≤ k ≤ n`. -/
theorem harmonicMarks_restrict_Ioc_prod_smallJumpShell (n : ℕ) :
    harmonicMarks.restrict (Ioc 0 1 ×ˢ smallJumpShell n) =
      ∑ k ∈ Finset.range n, Measure.dirac (1, ((k : ℝ) + 1)⁻¹) := by
  have hs : MeasurableSet (Ioc (0 : ℝ≥0) 1 ×ˢ smallJumpShell n) :=
    measurableSet_Ioc.prod (measurableSet_smallJumpShell n)
  have hmem (k : ℕ) : ((1 : ℝ≥0), ((k : ℝ) + 1)⁻¹) ∈ Ioc 0 1 ×ˢ smallJumpShell n ↔ k < n := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp only [mem_prod, mem_Ioc, zero_lt_one, le_refl, and_self, mem_smallJumpShell,
      abs_inv, abs_of_pos hk, true_and]
    rw [inv_le_one₀ hk, inv_lt_inv₀ (by positivity) hk]
    have hcast : (k : ℝ) + 1 < (n : ℝ) + 1 ↔ k < n := by rw [add_lt_add_iff_right, Nat.cast_lt]
    exact ⟨fun h ↦ hcast.1 h.1, fun h ↦ ⟨hcast.2 h, by simp⟩⟩
  classical
  rw [harmonicMarks_def, Measure.restrict_sum _ hs]
  simp_rw [restrict_dirac' hs, hmem]
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_eq_sum (s := Finset.range n)]
  · rw [sum_apply]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.1 hk]
  · intro k hk
    simp [Finset.mem_range.not.1 hk]

/-- At `false`, the shell sum `M^n_1` is the harmonic number `∑_{k < n} 1 / (k + 1)`. -/
theorem compensatedShellSum_harmonicRandomMeasure_false (n : ℕ) :
    compensatedShellSum harmonicRandomMeasure 0 n 1 false =
      ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ := by
  rw [compensatedShellSum_def, harmonicRandomMeasure_false,
    harmonicMarks_restrict_Ioc_prod_smallJumpShell, integral_finsetSum_measure fun _ _ ↦
      integrable_dirac eNorm_lt_top]
  simp

/-- At `false`, the shell sums `M^n_1` tend to `∞`. -/
theorem tendsto_compensatedShellSum_harmonicRandomMeasure_false :
    Tendsto (fun n ↦ compensatedShellSum harmonicRandomMeasure 0 n 1 false) atTop atTop := by
  simpa [compensatedShellSum_harmonicRandomMeasure_false] using
    Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- At `false`, the shell sums `M^n_1` diverge, so `M_1 = 0` by convention. -/
theorem compensatedSmallJumps_harmonicRandomMeasure_false :
    compensatedSmallJumps harmonicRandomMeasure 0 1 false = 0 :=
  compensatedSmallJumps_eq_zero_of_not_exists_tendsto fun ⟨_, hc⟩ ↦
    not_tendsto_nhds_of_tendsto_atTop tendsto_compensatedShellSum_harmonicRandomMeasure_false _ hc

-- At `false`, `M^n_1 ≠ M_1` for every `n ≥ 1`.
example {n : ℕ} (hn : 1 ≤ n) : compensatedShellSum harmonicRandomMeasure 0 n 1 false ≠
    compensatedSmallJumps harmonicRandomMeasure 0 1 false := by
  rw [compensatedShellSum_harmonicRandomMeasure_false,
    compensatedSmallJumps_harmonicRandomMeasure_false]
  exact (Finset.sum_pos (fun k _ ↦ by positivity) (Finset.nonempty_range_iff.2 (by omega))).ne'

/-- **The qualifier "almost surely" is needed.** `harmonicRandomMeasure` is a Poisson random measure
of intensity `Leb ⊗ 0`, so its shell sums converge to the compensated sum of the small marks
uniformly on bounded time intervals at almost every outcome, but not at `false`. -/
example : (∀ᵐ b ∂Measure.dirac true, ∀ T : ℝ≥0,
      TendstoUniformlyOn (fun n t ↦ compensatedShellSum harmonicRandomMeasure 0 n t b)
        (fun t ↦ compensatedSmallJumps harmonicRandomMeasure 0 t b) atTop (Iic T)) ∧
    ¬ TendstoUniformlyOn (fun n t ↦ compensatedShellSum harmonicRandomMeasure 0 n t false)
        (fun t ↦ compensatedSmallJumps harmonicRandomMeasure 0 t false) atTop (Iic 1) := by
  refine ⟨isPoissonRandomMeasure_harmonicRandomMeasure.ae_tendstoUniformlyOn_compensatedShellSum
    (by simp), fun h ↦ ?_⟩
  have h1 := h.tendsto_at (self_mem_Iic (a := (1 : ℝ≥0)))
  exact not_tendsto_nhds_of_tendsto_atTop
    tendsto_compensatedShellSum_harmonicRandomMeasure_false _ h1

/-! ### Marks of one size -/

/-- **The compensated Poisson process.** For marks equal to `1` arriving at rate `1`, the shell
`S_0` is empty and `M^0 = 0`, while almost surely, for all `n ≥ 1` and all `t`, both `M^n_t` and
`M_t` are `N((0, t] × ℝ) - t`. -/
example (hN : IsPoissonRandomMeasure P N (nnvolume.prod (Measure.dirac 1))) :
    compensatedShellSum N (Measure.dirac 1) 0 = 0 ∧ ∀ᵐ ω ∂P, ∀ t,
      (∀ n ≥ 1, compensatedShellSum N (Measure.dirac 1) n t ω =
        (N ω).real (Ioc 0 t ×ˢ univ) - t) ∧
      compensatedSmallJumps N (Measure.dirac 1) t ω = (N ω).real (Ioc 0 t ×ˢ univ) - t := by
  rw [← one_smul ℝ≥0 (Measure.dirac (1 : ℝ))] at hN ⊢
  refine ⟨compensatedShellSum_shell_zero _ _, ?_⟩
  filter_upwards [hN.ae_forall_compensatedShellSum_smul_dirac_eq,
    hN.ae_forall_compensatedSmallJumps_smul_dirac_eq (by simp)] with ω hS hM t
  refine ⟨fun n hn ↦ ?_, by simpa using hM t⟩
  have h1 : (1 : ℝ) ∈ smallJumpShell n := by
    rw [mem_smallJumpShell, abs_one]
    exact ⟨inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.lt_add_of_pos_left hn), le_rfl⟩
  simpa [indicator_of_mem h1] using hS n t

end TauCeti.Examples.CompensatedSmallJumps
