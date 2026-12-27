/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.LevyProcesses.Jump.Measure
public import TauCeti.Probability.LevyProcesses.LargeJumpSum
public import TauCeti.Probability.LevyProcesses.ShellSum
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.CharFun
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Independence.Process.Windows
import TauCeti.Probability.LevyProcesses.CompensatedSmallJumps
import TauCeti.Probability.LevyProcesses.ContinuousPaths
import TauCeti.Probability.LevyProcesses.Gaussian
import TauCeti.Probability.LevyProcesses.Jump.Exponential
import TauCeti.Probability.LevyProcesses.Jump.Poisson
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.Jump.Window
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# The Lévy–Itô decomposition

Let `X` be a Lévy process with càdlàg paths whose law at time `1` has the Lévy–Khintchine triplet
`(b, σ², ν)`, and let `N = ∑ δ_{(s, ΔX_s)}` be the random measure of its jumps, a Poisson random
measure of intensity `ds ⊗ ν`
(`TauCeti.IsLevyProcess.isPoissonRandomMeasure_levyJumpMeasure`). The Lévy–Itô decomposition is

`X_t = G_t + M_t + L_t`,

where `L_t` is the sum of the jumps of size larger than `1` up to time `t`, `M_t` is the compensated
sum of the jumps of size at most `1`, and `G` is a Lévy process with continuous paths, independent
of `N`, with `G_t ∼ N(b t, σ² t)`. So `G` is a Brownian motion with drift `b` and variance `σ²`.

The process `G`, `TauCeti.levyGaussianPart X ν`, is defined as `X - M - L`. The threshold `1`, with
the jumps of size exactly `1` in the compensated part, matches the truncation `x 1_{|x| ≤ 1}` of the
triplet; another convention would change the drift of `G`. For instance, a Poisson process of rate
`1` has the triplet `(1, 0, δ₁)`, and its decomposition is `M_t = X_t - t`, `L = 0`, `G_t = t`.

## Main definitions and results

* `TauCeti.levyGaussianPart`: the Gaussian part `G = X - M - L`.
* `TauCeti.levyGaussianPart_add_compensatedSmallJumps_add_largeJumpSum`: `G + M + L = X`.
* `TauCeti.IsLevyProcess.isLevyProcess_levyGaussianPart`: `G` is a Lévy process.
* `TauCeti.IsLevyProcess.hasLaw_levyGaussianPart`: `G_t ∼ N(t b, t σ²)`.
* `TauCeti.IsLevyProcess.ae_continuous_levyGaussianPart`: almost every path of `G` is continuous.
* `TauCeti.IsLevyProcess.indepFun_levyGaussianPart_levyJumpMeasure`: the path of `G` is independent
  of the jump measure `N`.
* `TauCeti.IsLevyProcess.isBrownianReal_levyGaussianPart_sub_div`: if `σ² ≠ 0`, then
  `(G_t - b t) / σ` is a Brownian motion.
* `TauCeti.IsLevyProcess.ae_forall_levyGaussianPart_eq_drift_mul`: if `σ² = 0`, then almost surely
  `G_t = b t` for all `t`.

## Implementation notes

Everything follows from one formula. For `a ≤ b` and a Borel function `h` which vanishes near `0`,
the joint characteristic function of `G_b - G_a` and of the sum of `h` over the jumps in the window
`(a, b]` is the product of that of a Gaussian law and that of the sum
(`integral_cexp_levyGaussianPart_sub`). It is the limit, as `n → ∞`, of the joint exponential
formula `TauCeti.IsLevyProcess.integral_cexp_add_finsum_mem_jump` for `X` without its jumps larger
than `1 / (n + 1)`. With `h = 0` it gives the law of the increments of `G`, and with `h` a
combination of indicators their independence from the numbers of jumps in the window. Increments
over disjoint windows are independent, because they are functions of the path of `X` in the window.

The continuity of the paths of `G` is not proved by comparing jumps: a Lévy process with Lévy
measure `0` has almost surely continuous paths (`TauCeti.IsLevyProcess.ae_continuous_iff`).

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2,
  Theorem 9.12, with the threshold at `|r| < 1`.
* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités de
  Saint-Flour, Lecture Notes in Mathematics 307, Springer, 1973; translated with notes by
  P. Ouwehand as *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Theorem 3.12.
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 19.2.
-/

public section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω : Type*}

/-- The part of a process `X` left after removing its jumps, `G_t = X_t - M_t - L_t`: here `M` is
the compensated sum of the jumps of size at most `1`, with compensator built from the measure `ν`,
and `L` is the sum of the jumps of size larger than `1`. For a Lévy process with Lévy measure `ν` it
is the Gaussian part of the Lévy–Itô decomposition. -/
noncomputable def levyGaussianPart (X : ℝ≥0 → Ω → ℝ) (ν : Measure ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X t ω - compensatedSmallJumps (levyJumpMeasure X) ν t ω - largeJumpSum (levyJumpMeasure X) t ω

/-- The defining formula of the Gaussian part. -/
theorem levyGaussianPart_def (X : ℝ≥0 → Ω → ℝ) (ν : Measure ℝ) (t : ℝ≥0) (ω : Ω) :
    levyGaussianPart X ν t ω = X t ω - compensatedSmallJumps (levyJumpMeasure X) ν t ω -
      largeJumpSum (levyJumpMeasure X) t ω :=
  (rfl)

/-- A process is the sum of its Gaussian part, the compensated sum of its small jumps and the sum of
its large jumps. -/
theorem levyGaussianPart_add_compensatedSmallJumps_add_largeJumpSum (X : ℝ≥0 → Ω → ℝ)
    (ν : Measure ℝ) (t : ℝ≥0) (ω : Ω) :
    levyGaussianPart X ν t ω + compensatedSmallJumps (levyJumpMeasure X) ν t ω +
      largeJumpSum (levyJumpMeasure X) t ω = X t ω := by
  rw [levyGaussianPart_def]
  ring

/-- The Gaussian part starts where the process does: there is no jump at time `0`. -/
@[simp]
theorem levyGaussianPart_time_zero (X : ℝ≥0 → Ω → ℝ) (ν : Measure ℝ) :
    levyGaussianPart X ν 0 = X 0 := by
  ext ω
  simp [levyGaussianPart_def]

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : LevyTriplet}

/-- The Gaussian part of a process with measurable coordinates and càdlàg paths has measurable
coordinates. -/
theorem measurable_levyGaussianPart (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (ν : Measure ℝ) (t : ℝ≥0) :
    Measurable (levyGaussianPart X ν t) := by
  have hN := measurable_levyJumpMeasure hm hc
  exact ((hm t).sub (measurable_compensatedSmallJumps hN ν t)).sub (measurable_largeJumpSum hN t)

/-! ### Integrals over the jumps in a window -/

section Window

variable {ω : Ω} {h : ℝ → ℝ} {a b : ℝ≥0}

/-- A function vanishing near `0` is integrable over the jumps in a window. -/
private lemma integrableOn_levyJumpMeasure_window (hc : IsCadlag fun t ↦ X t ω) (hh : Measurable h)
    (h0 : ∀ᶠ r in 𝓝 0, h r = 0) (a b : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × ℝ ↦ h p.2) (Ioc a b ×ˢ univ) (levyJumpMeasure X ω) := by
  refine ⟨(hh.comp measurable_snd).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have := setLIntegral_levyJumpMeasure_Ioc_prod hc hh.nnNorm (h0.mono fun r hr ↦ by simp [hr]) a b
  exact this.trans_lt ENNReal.ofReal_lt_top

/-- The sum over the jumps in a window of a function vanishing near `0` is its integral against the
jump measure. -/
private lemma finsum_mem_jump_eq_setIntegral (hc : IsCadlag fun t ↦ X t ω) (hh : Measurable h)
    (h0 : ∀ᶠ r in 𝓝 0, h r = 0) (a b : ℝ≥0) :
    ∑ᶠ s ∈ Ioc a b, h (X s ω - leftLim (X · ω) s) =
      ∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω := by
  obtain ⟨ε, hε, hhε⟩ := Metric.eventually_nhds_iff.1 h0
  have hfin (g : ℝ → ℝ) (hg : ∀ r, h r = 0 → g r = 0) :
      (Ioc a b ∩ support fun s ↦ g (X s ω - leftLim (X · ω) s)).Finite :=
    hc.finite_Ioc_inter_support_jump hε
      (fun y hy ↦ hg y (hhε (by rwa [dist_zero_right]))) a b
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (integrableOn_levyJumpMeasure_window hc hh h0 a b)]
  have h₁ := setLIntegral_levyJumpMeasure_Ioc_prod hc hh.real_toNNReal
    (h0.mono fun r hr ↦ by simp [hr]) a b
  have h₂ := setLIntegral_levyJumpMeasure_Ioc_prod hc hh.neg.real_toNNReal
    (h0.mono fun r hr ↦ by simp [hr]) a b
  simp only [ENNReal.ofReal, Pi.neg_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]
  simp only [ENNReal.coe_toReal, Real.coe_toNNReal']
  rw [max_eq_left (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ le_max_right _ _),
    max_eq_left (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ le_max_right _ _)]
  refine eq_sub_of_add_eq ?_
  rw [← finsum_mem_add_distrib' (hfin h fun _ hr ↦ hr)
    (hfin (fun r ↦ max (-h r) 0) fun r hr ↦ by simp [hr])]
  refine finsum_mem_congr rfl fun s _ ↦ ?_
  rcases le_total 0 (h (X s ω - leftLim (X · ω) s)) with hs | hs <;> simp [hs]

/-- The integral over a window of a function vanishing near `0` is a measurable function of the
window of the path. -/
private lemma exists_measurable_setIntegral_eq (hh : Measurable h) (h0 : ∀ᶠ r in 𝓝 0, h r = 0)
    (a b : ℝ≥0) :
    ∃ Φ : (Icc a b → ℝ) → ℝ, Measurable Φ ∧ (a ≤ b → ∀ (X : ℝ≥0 → Ω → ℝ) (ω : Ω),
      IsCadlag (X · ω) → ∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω =
        Φ fun s ↦ X s ω - X a ω) := by
  by_cases hab : a ≤ b
  · obtain ⟨ε, hε, hhε⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.1 h0
    obtain ⟨Φ, hΦ, H⟩ := exists_stronglyMeasurable_finsum_mem_jump_eq hh.stronglyMeasurable hε
      (fun y hy ↦ hhε hy) hab
    exact ⟨Φ, hΦ.measurable, fun _ X ω hc ↦ by
      rw [← finsum_mem_jump_eq_setIntegral hc hh h0, H _ hc]⟩
  · exact ⟨0, measurable_zero, fun h ↦ absurd h hab⟩

/-- The increment of the integral over the jumps up to time `t` is the integral over the window. -/
private lemma setIntegral_window_sub (hc : IsCadlag fun t ↦ X t ω) (hh : Measurable h)
    (h0 : ∀ᶠ r in 𝓝 0, h r = 0) (hab : a ≤ b) :
    ∫ p in Ioc 0 b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω -
      ∫ p in Ioc 0 a ×ˢ univ, h p.2 ∂levyJumpMeasure X ω =
        ∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω :=
  setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod .univ hab
    (integrableOn_levyJumpMeasure_window hc hh h0 0 b)

end Window

/-! ### Removing the jumps of size larger than `1 / (n + 1)` -/

/-- The jump size `r`, replaced by `0` if `|r| ≤ 1 / (n + 1)`. -/
private noncomputable def cutoff (n : ℕ) : ℝ → ℝ :=
  {r : ℝ | ((n : ℝ) + 1)⁻¹ < |r|}.indicator id

private lemma measurable_cutoff (n : ℕ) : Measurable (cutoff n) :=
  measurable_id.indicator (measurableSet_lt measurable_const continuous_abs.measurable)

private lemma cutoff_of_abs_lt {n : ℕ} {r : ℝ} (hr : |r| < ((n : ℝ) + 1)⁻¹) : cutoff n r = 0 :=
  indicator_of_notMem (fun h ↦ hr.not_gt h) _

private lemma eventually_cutoff_eq_zero (n : ℕ) : ∀ᶠ r in 𝓝 0, cutoff n r = 0 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ((n : ℝ) + 1)⁻¹)] with r hr
  exact cutoff_of_abs_lt (by simpa using hr)

/-- The jumps larger than `1 / (n + 1)` are those in the shell `S_n` and those larger than `1`. -/
private lemma cutoff_eq_add (n : ℕ) (r : ℝ) :
    cutoff n r = (smallJumpShell n).indicator id r + {r : ℝ | 1 < |r|}.indicator id r := by
  have hn : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  rcases lt_or_ge 1 |r| with h1 | h1
  · simp [cutoff, indicator, h1, h1.not_ge, hn.trans_lt h1]
  · simp [cutoff, indicator, h1, h1.not_gt]

/-- The increment over `(a, b]` of `X` without its jumps of size larger than `1 / (n + 1)`, with the
jumps of size at most `1` compensated. -/
private noncomputable def cutoffIncrement (X : ℝ≥0 → Ω → ℝ) (ν : Measure ℝ) (a b : ℝ≥0) (n : ℕ)
    (ω : Ω) : ℝ :=
  X b ω - X a ω - ∫ p in Ioc a b ×ˢ univ, cutoff n p.2 ∂levyJumpMeasure X ω +
    (b - a : ℝ≥0) * ∫ r in smallJumpShell n, r ∂ν

/-- On a càdlàg path, removing the jumps larger than `1 / (n + 1)` amounts to removing the shell sum
`M^n` and the large jumps `L`. -/
private lemma compensatedShellSum_add_largeJumpSum {ω : Ω} (hc : IsCadlag fun t ↦ X t ω)
    (ν : Measure ℝ) (n : ℕ) (t : ℝ≥0) :
    compensatedShellSum (levyJumpMeasure X) ν n t ω + largeJumpSum (levyJumpMeasure X) t ω =
      ∫ p in Ioc 0 t ×ˢ univ, cutoff n p.2 ∂levyJumpMeasure X ω -
        t * ∫ r in smallJumpShell n, r ∂ν := by
  have h1 : MeasurableSet {r : ℝ | 1 < |r|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hS := measurableSet_smallJumpShell n
  have hset (B : Set ℝ) (hB : MeasurableSet B) : ∫ p in Ioc 0 t ×ˢ B, p.2 ∂levyJumpMeasure X ω =
      ∫ p in Ioc 0 t ×ˢ univ, B.indicator id p.2 ∂levyJumpMeasure X ω := by
    have : (fun p : ℝ≥0 × ℝ ↦ B.indicator id p.2) =
        (univ ×ˢ B).indicator fun p : ℝ≥0 × ℝ ↦ p.2 := by
      ext p
      by_cases hp : p.2 ∈ B <;> simp [hp]
    rw [this, setIntegral_indicator (MeasurableSet.univ.prod hB), prod_inter_prod, univ_inter,
      inter_univ]
  have hint (B : Set ℝ) (hB : MeasurableSet B) (hBn : B ⊆ {r | ((n : ℝ) + 1)⁻¹ < |r|}) :
      IntegrableOn (fun p : ℝ≥0 × ℝ ↦ B.indicator id p.2) (Ioc 0 t ×ˢ univ)
        (levyJumpMeasure X ω) := by
    refine integrableOn_levyJumpMeasure_window hc (measurable_id.indicator hB) ?_ 0 t
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ((n : ℝ) + 1)⁻¹)] with r hr
    exact indicator_of_notMem (fun h ↦ (hBn h).not_gt (by simpa using hr)) _
  have hn : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  simp only [cutoff_eq_add]
  rw [integral_add (hint _ hS fun _ h ↦ (mem_smallJumpShell.1 h).1)
    (hint _ h1 fun _ h ↦ hn.trans_lt h), ← hset _ hS,
    ← hset _ h1, compensatedShellSum_def, largeJumpSum_def]
  ring

/-- The increment of the Gaussian part is the limit of the increments without the jumps larger than
`1 / (n + 1)`. -/
private lemma tendsto_cutoffIncrement {ω : Ω} (hc : IsCadlag fun t ↦ X t ω) {ν : Measure ℝ}
    (hM : ∀ t, Tendsto (fun n ↦ compensatedShellSum (levyJumpMeasure X) ν n t ω) atTop
      (𝓝 (compensatedSmallJumps (levyJumpMeasure X) ν t ω))) {a b : ℝ≥0} (hab : a ≤ b) :
    Tendsto (fun n ↦ cutoffIncrement X ν a b n ω) atTop
      (𝓝 (levyGaussianPart X ν b ω - levyGaussianPart X ν a ω)) := by
  have hlim := (((hM b).const_sub (X b ω)).sub_const (largeJumpSum (levyJumpMeasure X) b ω)).sub
    (((hM a).const_sub (X a ω)).sub_const (largeJumpSum (levyJumpMeasure X) a ω))
  simp only [levyGaussianPart_def]
  refine hlim.congr fun n ↦ ?_
  have hb := compensatedShellSum_add_largeJumpSum hc ν n b
  have ha := compensatedShellSum_add_largeJumpSum hc ν n a
  have hsub := setIntegral_window_sub hc (measurable_cutoff n) (eventually_cutoff_eq_zero n) hab
  rw [cutoffIncrement, ← hsub, NNReal.coe_sub hab]
  linear_combination ha - hb

/-! ### The joint law of an increment and the jumps in a window -/

/-- The mark in the shell `S_n` is integrable against a Lévy measure. -/
private lemma integrable_indicator_smallJumpShell (T : LevyTriplet) (n : ℕ) :
    Integrable ((smallJumpShell n).indicator fun r ↦ (r : ℂ)) T.levyMeasure := by
  refine T.integrable_of_norm_le (Measurable.indicator (by fun_prop)
    (measurableSet_smallJumpShell n)).aestronglyMeasurable (C := 1) (ae_of_all _ fun r ↦ ?_) ?_
  · by_cases hr : r ∈ smallJumpShell n
    · simpa [hr] using (mem_smallJumpShell.1 hr).2
    · simp [hr]
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ((n : ℝ) + 1)⁻¹)] with r hr
    exact indicator_of_notMem (fun h ↦ (mem_smallJumpShell.1 h).1.not_gt (by simpa using hr)) _

/-- The integrand of the joint exponential formula for `X` without its jumps larger than
`1 / (n + 1)` and for the sum of `h` over the jumps, when `h` vanishes on the smaller jumps. -/
private lemma cexp_mul_cexp_sub_cutoff_sub_one {h : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hx0 : |x| ≤ ((n : ℝ) + 1)⁻¹ → h x = 0) (u : ℝ) :
    cexp (u * x * I) * (cexp ((h x - u * cutoff n x : ℝ) * I) - 1) =
      (cexp (h x * I) - 1) - (smallJumpShell n).indicator (levyIntegrand u) x -
        {r : ℝ | |r| ≤ 1}ᶜ.indicator (levyIntegrand u) x -
        u * I * (smallJumpShell n).indicator (fun r ↦ (r : ℂ)) x := by
  have hmul : cexp (u * x * I) * cexp ((h x - u * x : ℝ) * I) = cexp (h x * I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hn1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  rcases lt_or_ge 1 |x| with hx | hx
  · have hc : cutoff n x = x := indicator_of_mem (hn1.trans_lt hx) _
    simp [hc, mul_sub, ← hmul, indicator, hx.not_ge, levyIntegrand_def, Real.truncate_of_lt_abs hx]
  · rcases lt_or_ge ((n : ℝ) + 1)⁻¹ |x| with hx' | hx'
    · have hc : cutoff n x = x := indicator_of_mem hx' _
      simp only [hc, mul_sub, hmul, indicator, mem_smallJumpShell, hx, hx', and_self, ite_true,
        mem_compl_iff, mem_ofPred_eq, not_true_eq_false, ite_false, levyIntegrand_def,
        Real.truncate_of_abs_le hx]
      ring
    · have hc : cutoff n x = 0 := indicator_of_notMem (fun h ↦ hx'.not_gt h) _
      simp [hc, hx0 hx', indicator, hx, hx'.not_gt]

/-- Removing the jumps larger than `1 / (n + 1)` from the exponent of a triplet, and compensating
those of size at most `1`, leaves in the limit the exponent of a Gaussian law and the exponent of
the sum of `h` over the jumps. -/
private lemma tendsto_exponent_add_integral_cutoff (T : LevyTriplet) {h : ℝ → ℝ} (hh : Measurable h)
    (h0 : ∀ᶠ r in 𝓝 0, h r = 0) (u : ℝ) :
    Tendsto (fun n ↦ ((∫ r in smallJumpShell n, r ∂T.levyMeasure : ℝ) : ℂ) * u * I +
        (T.exponent u + ∫ x : ℝ,
          cexp (u * x * I) * (cexp ((h x - u * cutoff n x : ℝ) * I) - 1) ∂T.levyMeasure)) atTop
      (𝓝 (T.drift * u * I - (T.gaussVar : ℂ) * u ^ 2 / 2 +
        ∫ x : ℝ, (cexp (h x * I) - 1) ∂T.levyMeasure)) := by
  have h1 : MeasurableSet {r : ℝ | |r| ≤ 1} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hL := T.integrable_levyIntegrand u
  have hE : Integrable (fun x ↦ cexp (h x * I) - 1) T.levyMeasure := by
    refine T.integrable_of_norm_le (by fun_prop) (C := 2) (ae_of_all _ fun x ↦ ?_)
      (h0.mono fun x hx ↦ by simp [hx])
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp_ofReal_mul_I, norm_one]
    norm_num
  have hlim := (((tendsto_setIntegral_smallJumpShell (hL.integrableOn (s := {r : ℝ | |r| ≤ 1}))
    (levyIntegrand_zero_right u)).const_sub (T.exponent u)).sub_const
      (∫ r in {r : ℝ | |r| ≤ 1}ᶜ, levyIntegrand u r ∂T.levyMeasure)).add_const
        (∫ x : ℝ, (cexp (h x * I) - 1) ∂T.levyMeasure)
  have hval : T.exponent u - ∫ r in {r : ℝ | |r| ≤ 1}, levyIntegrand u r ∂T.levyMeasure -
      ∫ r in {r : ℝ | |r| ≤ 1}ᶜ, levyIntegrand u r ∂T.levyMeasure =
        T.drift * u * I - (T.gaussVar : ℂ) * u ^ 2 / 2 := by
    rw [T.exponent_def, ← integral_add_compl h1 hL]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  obtain ⟨ε, hε, hhε⟩ := Metric.eventually_nhds_iff.1 h0
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
    with n hn
  -- For large `n`, the jumps larger than `1 / (n + 1)` contribute their compensated exponent.
  have hS := measurableSet_smallJumpShell n
  have h₁ : Integrable (fun x ↦ cexp (h x * I) - 1 -
      (smallJumpShell n).indicator (levyIntegrand u) x) T.levyMeasure := hE.sub (hL.indicator hS)
  have h₂ : Integrable (fun x ↦ cexp (h x * I) - 1 -
      (smallJumpShell n).indicator (levyIntegrand u) x -
        {r : ℝ | |r| ≤ 1}ᶜ.indicator (levyIntegrand u) x) T.levyMeasure :=
    h₁.sub (hL.indicator h1.compl)
  have hpt (x : ℝ) := cexp_mul_cexp_sub_cutoff_sub_one (h := h) (n := n) (x := x) (fun hx ↦ hhε (by
    rw [Real.dist_0_eq_abs]
    exact hx.trans_lt (by simpa using hn))) u
  simp only [hpt]
  rw [integral_sub h₂ ((integrable_indicator_smallJumpShell T n).const_mul _),
    integral_sub h₁ (hL.indicator h1.compl), integral_sub hE (hL.indicator hS), integral_const_mul,
    integral_indicator hS, integral_indicator h1.compl, integral_indicator hS,
    integral_complex_ofReal]
  ring

namespace IsLevyProcess

/-- Almost surely, the shell sums of the jumps of a Lévy process converge at every time, and the
compensated sum of the small jumps has càdlàg paths. -/
private lemma ae_tendsto_compensatedShellSum (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) :
    ∀ᵐ ω ∂P, (∀ t, Tendsto (fun n ↦ compensatedShellSum (levyJumpMeasure X) T.levyMeasure n t ω)
      atTop (𝓝 (compensatedSmallJumps (levyJumpMeasure X) T.levyMeasure t ω))) ∧
        IsCadlag fun t ↦ compensatedSmallJumps (levyJumpMeasure X) T.levyMeasure t ω := by
  have hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂T.levyMeasure < ∞ := by
    refine (setLIntegral_mono' (measurableSet_le (by fun_prop) measurable_const) fun r hr ↦ ?_)
      |>.trans_lt ((setLIntegral_le_lintegral _ _).trans_lt T.lintegral_min_lt_top)
    exact ENNReal.ofReal_le_ofReal (le_min ((sq_le_one_iff_abs_le_one r).2 hr) le_rfl)
  have hN := hX.isPoissonRandomMeasure_levyJumpMeasure hc hT
  filter_upwards [hN.ae_tendstoUniformlyOn_compensatedShellSum hν,
    hN.ae_isCadlag_compensatedSmallJumps hν] with ω h₁ h₂
  exact ⟨fun t ↦ (h₁ t).tendsto_at self_mem_Iic, h₂⟩

/-- The joint characteristic function of an increment without the jumps larger than `1 / (n + 1)`
and of a sum over the jumps in the same window. -/
private lemma integral_cexp_cutoffIncrement (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) {h : ℝ → ℝ}
    (hh : Measurable h) (h0 : ∀ᶠ r in 𝓝 0, h r = 0) (u : ℝ) {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) :
    ∫ ω, cexp ((u * cutoffIncrement X T.levyMeasure a b n ω +
        ∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω : ℝ) * I) ∂P =
      cexp ((b - a : ℝ≥0) * (((∫ r in smallJumpShell n, r ∂T.levyMeasure : ℝ) : ℂ) * u * I +
        (T.exponent u + ∫ x : ℝ,
          cexp (u * x * I) * (cexp ((h x - u * cutoff n x : ℝ) * I) - 1) ∂T.levyMeasure))) := by
  have hφ : Measurable fun x ↦ h x - u * cutoff n x := hh.sub ((measurable_cutoff n).const_mul u)
  have hφ0 : ∀ᶠ x in 𝓝 0, h x - u * cutoff n x = 0 := by
    filter_upwards [h0, eventually_cutoff_eq_zero n] with x hx hx' using by simp [hx, hx']
  obtain ⟨ε, hε, hφε⟩ := Metric.eventually_nhds_iff.1 hφ0
  have hG0 (x : ℝ) (hx : |x| < ε) : ((h x - u * cutoff n x : ℝ) : ℂ) * I = 0 := by
    rw [hφε (by rwa [Real.dist_0_eq_abs]), ofReal_zero, zero_mul]
  have key := hX.integral_cexp_add_finsum_mem_jump hT u (by fun_prop) (fun x ↦ by simp) hε hG0 hab
  rw [mul_add, Complex.exp_add, ← key, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  let L : ℝ →+ ℂ := (AddMonoidHom.mulRight I).comp ofRealHom.toAddMonoidHom
  have hsum : ∑ᶠ s ∈ Ioc a b, ((h (X s ω - leftLim (X · ω) s) -
      u * cutoff n (X s ω - leftLim (X · ω) s) : ℝ) : ℂ) * I =
        ((∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω -
          u * ∫ p in Ioc a b ×ˢ univ, cutoff n p.2 ∂levyJumpMeasure X ω : ℝ) : ℂ) * I := by
    rw [← integral_const_mul, ← integral_sub (integrableOn_levyJumpMeasure_window (hc ω) hh h0 a b)
      ((integrableOn_levyJumpMeasure_window (hc ω) (measurable_cutoff n)
        (eventually_cutoff_eq_zero n) a b).const_mul u),
      ← finsum_mem_jump_eq_setIntegral (hc ω) hφ hφ0]
    exact (L.map_finsum_mem' ((hc ω).finite_Ioc_inter_support_jump hε
      (fun y hy ↦ hφε (by rwa [dist_zero_right])) a b)).symm
  beta_reduce
  rw [hsum, ← Complex.exp_add, cutoffIncrement]
  congr 1
  push_cast
  ring

/-- **The joint characteristic function of an increment of the Gaussian part and of a sum over the
jumps** in the same window is the product of that of a Gaussian law and that of the sum. -/
private lemma integral_cexp_levyGaussianPart_sub (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) {h : ℝ → ℝ}
    (hh : Measurable h) (h0 : ∀ᶠ r in 𝓝 0, h r = 0) (u : ℝ) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ ω, cexp ((u * (levyGaussianPart X T.levyMeasure b ω - levyGaussianPart X T.levyMeasure a ω) +
        ∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω : ℝ) * I) ∂P =
      charFun (gaussianReal ((b - a : ℝ≥0) * T.drift) ((b - a) * T.gaussVar)) u *
        ∫ ω, cexp ((∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω : ℝ) * I) ∂P := by
  have := hX.isProbabilityMeasure
  have hJ (g : ℝ → ℝ) (hg : Measurable g) :
      Measurable fun ω ↦ ∫ p in Ioc a b ×ˢ univ, g p.2 ∂levyJumpMeasure X ω :=
    ((hg.comp measurable_snd).stronglyMeasurable.setIntegral_measure
      (measurable_levyJumpMeasure hX.measurable hc) (measurableSet_Ioc.prod .univ)).measurable
  -- For `u = 0` nothing depends on `n`: this is the characteristic function of the sum.
  have hsum : ∫ ω, cexp ((∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω : ℝ) * I) ∂P =
      cexp ((b - a : ℝ≥0) * ∫ x : ℝ, (cexp (h x * I) - 1) ∂T.levyMeasure) := by
    simpa using hX.integral_cexp_cutoffIncrement hc hT hh h0 0 hab 0
  rw [hsum, charFun_gaussianReal, ← Complex.exp_add]
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_)
    (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_)
    (((((tendsto_exponent_add_integral_cutoff T hh h0 u).const_mul
      (((b - a : ℝ≥0) : ℝ) : ℂ)).cexp).congr fun n ↦
        (hX.integral_cexp_cutoffIncrement hc hT hh h0 u hab n).symm).trans_eq ?_)
  · have h₁ := hX.measurable a
    have h₂ := hX.measurable b
    have h₃ := hJ _ (measurable_cutoff n)
    have h₄ := hJ h hh
    simp only [cutoffIncrement]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · rw [norm_exp_ofReal_mul_I]
  · filter_upwards [hX.ae_tendsto_compensatedShellSum hc hT] with ω hω
    exact (((continuous_ofReal.tendsto _).comp
      (((tendsto_cutoffIncrement (hc ω) hω.1 hab).const_mul u).add_const _)).mul_const I).cexp
  · congr 2
    push_cast
    ring

/-- The increments of the Gaussian part are Gaussian. -/
private lemma map_levyGaussianPart_sub (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) {a b : ℝ≥0}
    (hab : a ≤ b) :
    P.map (fun ω ↦ levyGaussianPart X T.levyMeasure b ω - levyGaussianPart X T.levyMeasure a ω) =
      gaussianReal ((b - a : ℝ≥0) * T.drift) ((b - a) * T.gaussVar) := by
  have := hX.isProbabilityMeasure
  have hm : Measurable fun ω ↦
      levyGaussianPart X T.levyMeasure b ω - levyGaussianPart X T.levyMeasure a ω :=
    (measurable_levyGaussianPart hX.measurable hc _ b).sub
      (measurable_levyGaussianPart hX.measurable hc _ a)
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 ‹IsProbabilityMeasure P›
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  simpa using hX.integral_cexp_levyGaussianPart_sub hc hT (h := 0) measurable_zero (by simp) u hab

/-! ### Independence of the jumps -/

/-- The number of jumps in a window with size in a set bounded away from `0` as an integral over all
jumps in the window. -/
private lemma measureReal_eq_setIntegral {B : Set ℝ} (hB : MeasurableSet B) (a b : ℝ≥0) (ω : Ω) :
    (levyJumpMeasure X ω).real (Ioc a b ×ˢ B) =
      ∫ p in Ioc a b ×ˢ univ, B.indicator (1 : ℝ → ℝ) p.2 ∂levyJumpMeasure X ω := by
  have : (fun p : ℝ≥0 × ℝ ↦ B.indicator (1 : ℝ → ℝ) p.2) = (univ ×ˢ B).indicator 1 := by
    ext p
    by_cases hp : p.2 ∈ B <;> simp [hp]
  rw [this, setIntegral_indicator (MeasurableSet.univ.prod hB), prod_inter_prod, univ_inter,
    inter_univ]
  simp

/-- A linear functional of the numbers of jumps in a window with sizes in given sets is the integral
over the jumps in the window of a step function `h`. -/
private lemma exists_clm_measureReal_eq_setIntegral (hc : ∀ ω, IsCadlag fun t ↦ X t ω) {k : ℕ}
    {B : Fin k → Set ℝ} (hB : ∀ i, MeasurableSet (B i)) (hB0 : ∀ i, ∀ᶠ r in 𝓝 0, r ∉ B i)
    (L : StrongDual ℝ (Fin k → ℝ)) (a b : ℝ≥0) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ᶠ r in 𝓝 0, h r = 0) ∧ ∀ ω,
      L (fun i ↦ (levyJumpMeasure X ω).real (Ioc a b ×ˢ B i)) =
        ∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω := by
  have hi (i : Fin k) : Measurable ((B i).indicator (1 : ℝ → ℝ)) := measurable_one.indicator (hB i)
  have hi0 (i : Fin k) : ∀ᶠ r in 𝓝 0, (B i).indicator (1 : ℝ → ℝ) r = 0 :=
    (hB0 i).mono fun r hr ↦ indicator_of_notMem hr _
  refine ⟨fun r ↦ ∑ i, L (fun j ↦ if i = j then 1 else 0) * (B i).indicator (1 : ℝ → ℝ) r,
    Finset.measurable_sum _ fun i _ ↦ (hi i).const_mul _, ?_, fun ω ↦ ?_⟩
  · filter_upwards [eventually_all.2 hi0] with r hr using by simp [hr]
  · rw [integral_finsetSum _ fun i _ ↦
      (integrableOn_levyJumpMeasure_window (hc ω) (hi i) (hi0 i) a b).const_mul _]
    simp only [integral_const_mul, ← measureReal_eq_setIntegral (hB _)]
    simpa [mul_comm] using LinearMap.pi_apply_eq_sum_univ L.toLinearMap
      fun i ↦ (levyJumpMeasure X ω).real (Ioc a b ×ˢ B i)

/-- An increment of the Gaussian part is independent of the numbers of jumps in the same window. -/
private lemma indepFun_levyGaussianPart_sub (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) {k : ℕ}
    {B : Fin k → Set ℝ} (hB : ∀ i, MeasurableSet (B i)) (hB0 : ∀ i, ∀ᶠ r in 𝓝 0, r ∉ B i)
    {a b : ℝ≥0} (hab : a ≤ b) :
    IndepFun
      (fun ω ↦ levyGaussianPart X T.levyMeasure b ω - levyGaussianPart X T.levyMeasure a ω)
      (fun ω i ↦ (levyJumpMeasure X ω).real (Ioc a b ×ˢ B i)) P := by
  have := hX.isProbabilityMeasure
  have hG : Measurable fun ω ↦
      levyGaussianPart X T.levyMeasure b ω - levyGaussianPart X T.levyMeasure a ω :=
    (measurable_levyGaussianPart hX.measurable hc _ b).sub
      (measurable_levyGaussianPart hX.measurable hc _ a)
  have hC : Measurable fun ω i ↦ (levyJumpMeasure X ω).real (Ioc a b ×ˢ B i) :=
    Measurable.of_eval fun i ↦ ((Measure.measurable_coe (measurableSet_Ioc.prod (hB i))).comp
      (measurable_levyJumpMeasure hX.measurable hc)).ennreal_toReal
  refine (indepFun_iff_charFunDual_prod hG.aemeasurable hC.aemeasurable).2 fun L ↦ ?_
  obtain ⟨h, hh, hh0, hLC⟩ :=
    exists_clm_measureReal_eq_setIntegral hc hB hB0 (L.comp (.inr ℝ ℝ (Fin k → ℝ))) a b
  -- The first component of the frequency `L` is a real number `u`.
  obtain ⟨u, hu⟩ : ∃ u, u = L (1, 0) := ⟨_, rfl⟩
  have hL0 (x : ℝ) : L (x, 0) = u * x := by
    rw [hu, mul_comm, ← smul_eq_mul, ← map_smul]
    simp
  have hLG (ω : Ω) : L (levyGaussianPart X T.levyMeasure b ω - levyGaussianPart X T.levyMeasure a ω,
      fun i ↦ (levyJumpMeasure X ω).real (Ioc a b ×ˢ B i)) =
        u * (levyGaussianPart X T.levyMeasure b ω - levyGaussianPart X T.levyMeasure a ω) +
          ∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω := by
    rw [← hL0, ← hLC, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add]
    simp
  simp only [charFunDual_apply]
  rw [integral_map (hG.prodMk hC).aemeasurable (by fun_prop),
    integral_map hG.aemeasurable (by fun_prop), integral_map hC.aemeasurable (by fun_prop)]
  simp only [hLG, hLC, ContinuousLinearMap.comp_apply L, ContinuousLinearMap.inl_apply, hL0]
  rw [hX.integral_cexp_levyGaussianPart_sub hc hT hh hh0 _ hab,
    ← hX.map_levyGaussianPart_sub hc hT hab, charFun_apply_real,
    integral_map hG.aemeasurable (by fun_prop)]
  simp

/-- The Gaussian part and the numbers of jumps with sizes in given sets have jointly independent
increments: over each window they are measurable functions of the path of `X` in the window. -/
private lemma hasIndepIncrements_levyGaussianPart_prodMk (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) {k : ℕ}
    {B : Fin k → Set ℝ} (hB : ∀ i, MeasurableSet (B i)) (hB0 : ∀ i, ∀ᶠ r in 𝓝 0, r ∉ B i) :
    HasIndepIncrements (fun t ω ↦ (levyGaussianPart X T.levyMeasure t ω,
      fun i ↦ (levyJumpMeasure X ω).real (Ioc 0 t ×ˢ B i))) P := by
  have hF (a b : ℝ≥0) : ∃ F : (Icc a b → ℝ) → ℝ × (Fin k → ℝ), Measurable F ∧ (a ≤ b →
      (fun ω ↦ (levyGaussianPart X T.levyMeasure b ω,
          fun i ↦ (levyJumpMeasure X ω).real (Ioc 0 b ×ˢ B i)) -
        (levyGaussianPart X T.levyMeasure a ω,
          fun i ↦ (levyJumpMeasure X ω).real (Ioc 0 a ×ˢ B i))) =ᵐ[P]
        fun ω ↦ F fun s ↦ X s ω - X a ω) := by
    by_cases hab : a ≤ b
    swap
    · exact ⟨0, measurable_zero, fun h ↦ absurd h hab⟩
    choose Φ hΦm hΦ using fun n ↦ exists_measurable_setIntegral_eq (Ω := Ω) (measurable_cutoff n)
      (eventually_cutoff_eq_zero n) a b
    choose Ψ hΨm hΨ using fun i ↦ exists_measurable_setIntegral_eq (Ω := Ω)
      (measurable_one.indicator (hB i) : Measurable ((B i).indicator (1 : ℝ → ℝ)))
      ((hB0 i).mono fun r hr ↦ indicator_of_notMem hr _) a b
    let D : ℕ → (Icc a b → ℝ) → ℝ := fun n z ↦ z ⟨b, right_mem_Icc.2 hab⟩ - Φ n z +
      (b - a : ℝ≥0) * ∫ r in smallJumpShell n, r ∂T.levyMeasure
    have hD (n : ℕ) : StronglyMeasurable (D n) := by
      have := hΦm n
      exact Measurable.stronglyMeasurable (by fun_prop)
    refine ⟨fun z ↦ (limUnder atTop (D · z), fun i ↦ Ψ i z),
      (StronglyMeasurable.limUnder hD).measurable.prodMk (Measurable.of_eval hΨm), fun _ ↦ ?_⟩
    filter_upwards [hX.ae_tendsto_compensatedShellSum hc hT] with ω hω
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · refine (((tendsto_cutoffIncrement (hc ω) hω.1 hab).congr fun n ↦ ?_).limUnder_eq).symm
      rw [cutoffIncrement, hΦ n hab X ω (hc ω)]
    · refine (measureReal_Ioc_prod_sub_measureReal_Ioc_prod (hB i) hab
        (levyJumpMeasure_Ioc_prod_lt_top X ω (hB i) (hB0 i) 0 b)).trans ?_
      rw [measureReal_eq_setIntegral (hB i), hΨ i hab X ω (hc ω)]
  choose F hFm hF using hF
  exact hX.hasIndepIncrements.of_ae_sub_eq_window hX.measurable F (fun a b _ ↦ hFm a b) hF

/-- The path of the Gaussian part is independent of the numbers of jumps with sizes in given
sets. -/
private lemma indepFun_levyGaussianPart_measureReal (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) {k : ℕ}
    {B : Fin k → Set ℝ} (hB : ∀ i, MeasurableSet (B i)) (hB0 : ∀ i, ∀ᶠ r in 𝓝 0, r ∉ B i) :
    IndepFun (fun ω t ↦ levyGaussianPart X T.levyMeasure t ω)
      (fun ω t i ↦ (levyJumpMeasure X ω).real (Ioc 0 t ×ˢ B i)) P := by
  have := hX.isProbabilityMeasure
  let G : ℝ≥0 → Ω → ℝ := levyGaussianPart X T.levyMeasure
  let C : ℝ≥0 → Ω → Fin k → ℝ := fun t ω i ↦ (levyJumpMeasure X ω).real (Ioc 0 t ×ˢ B i)
  have hG (t : ℝ≥0) : Measurable (G t) := measurable_levyGaussianPart hX.measurable hc _ t
  have hC (t : ℝ≥0) : Measurable (C t) := Measurable.of_eval fun i ↦
    ((Measure.measurable_coe (measurableSet_Ioc.prod (hB i))).comp
      (measurable_levyJumpMeasure hX.measurable hc)).ennreal_toReal
  have hG0 : ∀ᵐ ω ∂P, G 0 ω = 0 := by simpa [G] using hX.ae_eval_zero
  have hC0 (ω : Ω) : C 0 ω = 0 := by ext i; simp [C]
  have hGC : HasIndepIncrements (fun t ω ↦ (G t ω, C t ω)) P :=
    hX.hasIndepIncrements_levyGaussianPart_prodMk hc hT hB hB0
  -- Compare `(G, C)` with the pair of `G` and an independent copy of `C`, on `Ω × Ω`.
  have hprod : HasIndepIncrements (fun t (p : Ω × Ω) ↦ (G t p.1, C t p.2)) (P.prod P) :=
    HasIndepIncrements.prodMk_prod
      (fun n t ht ↦ (hGC n t ht).comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst)
      (fun n t ht ↦ (hGC n t ht).comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd) hG hC
  have hm (t : ℝ≥0) : Measurable fun ω ↦ (G t ω, C t ω) := (hG t).prodMk (hC t)
  have hm' (t : ℝ≥0) : Measurable fun p : Ω × Ω ↦ (G t p.1, C t p.2) :=
    ((hG t).comp measurable_fst).prodMk ((hC t).comp measurable_snd)
  have hid : IdentDistrib (fun ω t ↦ (G t ω, C t ω)) (fun p t ↦ (G t p.1, C t p.2)) P
      (P.prod P) := by
    refine hGC.identDistrib hprod hm hm' ?_ ?_
      fun a b hab ↦ ⟨((hm b).sub (hm a)).aemeasurable, ((hm' b).sub (hm' a)).aemeasurable, ?_⟩
    · filter_upwards [hG0] with ω hω using Prod.ext hω (hC0 ω)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hG0] with p hp
        using Prod.ext hp (hC0 p.2)
    · have hCsub : (fun ω ↦ C b ω - C a ω) =
          fun ω i ↦ (levyJumpMeasure X ω).real (Ioc a b ×ˢ B i) := by
        ext ω i
        exact measureReal_Ioc_prod_sub_measureReal_Ioc_prod (hB i) hab
          (levyJumpMeasure_Ioc_prod_lt_top X ω (hB i) (hB0 i) 0 b)
      have hind : IndepFun (fun ω ↦ G b ω - G a ω) (fun ω ↦ C b ω - C a ω) P :=
        hCsub ▸ hX.indepFun_levyGaussianPart_sub hc hT hB hB0 hab
      have hGm := (hG b).sub (hG a)
      have hCm := (hC b).sub (hC a)
      exact ((indepFun_iff_map_prod_eq_prod_map_map hGm.aemeasurable hCm.aemeasurable).1
        hind).trans (Measure.map_prod_map P P hGm hCm)
  have hpair := (hid.comp (u := fun y : ℝ≥0 → ℝ × (Fin k → ℝ) ↦
    ((fun t ↦ (y t).1), fun t ↦ (y t).2)) (by fun_prop)).map_eq
  have hGp := Measurable.of_eval hG
  have hCp := Measurable.of_eval hC
  exact (indepFun_iff_map_prod_eq_prod_map_map hGp.aemeasurable hCp.aemeasurable).2
    (hpair.trans (Measure.map_prod_map P P hGp hCp).symm)

/-! ### The decomposition -/

/-- **The Gaussian part of a Lévy process has Gaussian marginals.** If `X` has the triplet
`(b, σ², ν)`, then its Gaussian part at time `t` has the law `N(t b, t σ²)`. -/
theorem hasLaw_levyGaussianPart (hX : IsLevyProcess X P) (hc : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hT : HasLevyTriplet (P.map (X 1)) T) (t : ℝ≥0) :
    HasLaw (levyGaussianPart X T.levyMeasure t)
      (gaussianReal (t * T.drift) (t * T.gaussVar)) P := by
  refine ⟨(measurable_levyGaussianPart hX.measurable hc _ t).aemeasurable, ?_⟩
  have h := hX.map_levyGaussianPart_sub hc hT (zero_le : 0 ≤ t)
  rw [tsub_zero] at h
  rw [← h]
  refine Measure.map_congr ?_
  filter_upwards [hX.ae_eval_zero] with ω hω
  simp [hω]

/-- **The Gaussian part of a Lévy process is a Lévy process.** -/
theorem isLevyProcess_levyGaussianPart (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) :
    IsLevyProcess (levyGaussianPart X T.levyMeasure) P where
  measurable := measurable_levyGaussianPart hX.measurable hc _
  ae_eval_zero := by simpa using hX.ae_eval_zero
  hasIndepIncrements n t ht :=
    (hX.hasIndepIncrements_levyGaussianPart_prodMk hc hT (B := Fin.elim0) (fun i ↦ i.elim0)
      (fun i ↦ i.elim0) n t ht).comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  identDistrib_eval_add_sub s t := by
    have hm := measurable_levyGaussianPart hX.measurable hc T.levyMeasure
    refine ⟨((hm _).sub (hm _)).aemeasurable, (hm t).aemeasurable, ?_⟩
    rw [(hX.hasLaw_levyGaussianPart hc hT t).map_eq]
    simpa using hX.map_levyGaussianPart_sub hc hT (self_le_add_right s t)
  tendstoInMeasure := by
    refine tendstoInMeasure_of_charFun_map_sub
      (φ := fun r u ↦ charFun (gaussianReal (r * T.drift) (r * T.gaussVar)) u)
      (fun t ↦ (measurable_levyGaussianPart hX.measurable hc _ t).aemeasurable)
      (fun s t hst ↦ by rw [hX.map_levyGaussianPart_sub hc hT hst]) fun u ↦ ?_
    simp only [charFun_gaussianReal]
    have : Continuous fun r : ℝ≥0 ↦ cexp (u * (r * T.drift : ℝ) * I -
        (r * T.gaussVar : ℝ≥0) * u ^ 2 / 2) := by fun_prop
    simpa using this.tendsto 0
  ae_isCadlag := by
    have hL := (hX.isPoissonRandomMeasure_levyJumpMeasure hc hT).isLevyProcess_largeJumpSum
      (T.measure_abs_gt_lt_top one_pos)
    filter_upwards [hX.ae_tendsto_compensatedShellSum hc hT, hL.ae_isCadlag] with ω hω hL
    exact ((hc ω).sub hω.2).sub hL

/-- The law at time `1` of the Gaussian part of a Lévy process with triplet `(b, σ², ν)` has the
triplet `(b, σ², 0)`. -/
theorem hasLevyTriplet_map_levyGaussianPart (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) :
    HasLevyTriplet (P.map (levyGaussianPart X T.levyMeasure 1))
      (LevyTriplet.gaussian T.drift T.gaussVar) := by
  simpa using (hX.hasLaw_levyGaussianPart hc hT 1).map_eq

/-- **The Gaussian part of a Lévy process has continuous paths**, almost surely. -/
theorem ae_continuous_levyGaussianPart (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ levyGaussianPart X T.levyMeasure t ω :=
  ((hX.isLevyProcess_levyGaussianPart hc hT).ae_continuous_iff
    (hX.hasLevyTriplet_map_levyGaussianPart hc hT)).2 (by simp)

/-- **The Gaussian part of a Lévy process is independent of its jumps**: the path of the Gaussian
part is independent of the jump measure. -/
theorem indepFun_levyGaussianPart_levyJumpMeasure (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) :
    IndepFun (fun ω t ↦ levyGaussianPart X T.levyMeasure t ω) (levyJumpMeasure X) P :=
  have := hX.isProbabilityMeasure
  indepFun_levyJumpMeasure_of_forall_indepFun_measureReal hX.measurable hc fun _ _ hB hB0 ↦
    hX.indepFun_levyGaussianPart_measureReal hc hT hB hB0

/-- **The Gaussian part of a Lévy process is a Brownian motion with drift.** If `X` has the triplet
`(b, σ², ν)` with `σ² ≠ 0` and `G` is its Gaussian part, then `(G_t - b t) / σ` is a Brownian
motion. -/
theorem isBrownianReal_levyGaussianPart_sub_div (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T)
    (hσ : T.gaussVar ≠ 0) :
    IsBrownianReal (fun t ω ↦ (levyGaussianPart X T.levyMeasure t ω - T.drift * t) /
      √T.gaussVar) P := by
  simpa using (hX.isLevyProcess_levyGaussianPart hc hT).isBrownianReal_sub_div
    (hX.hasLevyTriplet_map_levyGaussianPart hc hT) (by simp) (by simpa using hσ)

/-- **Without Gaussian variance the Gaussian part is the drift.** If `X` has the triplet
`(b, 0, ν)`, then almost surely its Gaussian part is `t ↦ b t`, so that
`X_t = b t + M_t + L_t` for all `t`. -/
theorem ae_forall_levyGaussianPart_eq_drift_mul (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T)
    (hσ : T.gaussVar = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, levyGaussianPart X T.levyMeasure t ω = T.drift * t := by
  refine indist_of_ae_isRightContinuous
    ((hX.isLevyProcess_levyGaussianPart hc hT).ae_isCadlag.mono fun _ h ↦ h.isRightContinuous)
    (ae_of_all _ fun _ ↦ (by fun_prop : Continuous fun t : ℝ≥0 ↦ T.drift * t).isRightContinuous)
    fun t ↦ ?_
  have h := hX.hasLaw_levyGaussianPart hc hT t
  rw [hσ, mul_zero, gaussianReal_zero_var] at h
  filter_upwards [h.ae_eq_of_dirac] with ω hω
  rw [hω, mul_comm]

end IsLevyProcess

end TauCeti
