/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.LevyProcesses.CharFun
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Basic.NNReal.MonotoneAdditive
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Martingale.Basic

/-!
# Moments and martingales of a Lévy process

Let `X` be a Lévy process in law. Its moments propagate from any positive time to every time:
if some `X s`, `s ≠ 0`, is in `Lᵖ`, so is every `X t`. If `X 1` is integrable then
`E[X t] = t E[X 1]`, and if `X 1` is square integrable then `Var[X t] = t Var[X 1]`.

Let `ℱ` be a filtration to which `X` is adapted and such that every increment `X t - X s`,
`s ≤ t`, is independent of `ℱ s`; the natural filtration of `X` is one. Then a function of a
future increment has conditional expectation its mean, and three classical processes are
`ℱ`-martingales: for every `u`, `exp (i u X t) / E[exp (i u X t)]`; if `X 1` is integrable,
`X t - t E[X 1]`; and if `X 1` is square integrable, `(X t - t E[X 1]) ^ 2 - t Var[X 1]`. The
normalising factor of the first is `exp (t * distLog φ u)` with `φ` the characteristic function
of `X 1` (`TauCeti.IsLevyProcessInLaw.charFun_map_eq_cexp_mul_distLog`); for a law with
Lévy–Khintchine exponent `ψ`, it is `exp (t ψ u)`.

The mean is identified through characteristic functions: `charFun (X t) = exp (t L)` with
`L = distLog (charFun (X 1))`, and differentiating at `0` gives `i E[X t] = t L'(0) = t i E[X 1]`.
The variance is additive along time by independence of increments and nonnegative, hence
monotone and linear in `t` (`Monotone.apply_eq_mul_of_map_add`).

## Main results

* `TauCeti.IsLevyProcessInLaw.memLp_eval`, `TauCeti.IsLevyProcessInLaw.integrable_eval`:
  moments at one positive time give moments at every time.
* `TauCeti.IsLevyProcessInLaw.integral_eval`: `E[X t] = t E[X 1]`.
* `TauCeti.IsLevyProcessInLaw.variance_eval`: `Var[X t] = t Var[X 1]`.
* `TauCeti.IsLevyProcessInLaw.indep_comap_sub_natural`: the natural filtration of `X` has
  increments independent of the past.
* `TauCeti.IsLevyProcessInLaw.condExp_comp_sub_eq_integral`: `E[f(X t - X s) | ℱ s]` is
  `E[f(X (t - s))]`.
* `TauCeti.IsLevyProcessInLaw.martingale_cexp_div_charFun`,
  `TauCeti.IsLevyProcessInLaw.martingale_sub_mul_integral`,
  `TauCeti.IsLevyProcessInLaw.martingale_sq_sub_mul_variance`: the exponential, compensated and
  compensated-square martingales.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Example 25.12 (moments).
* J. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités de
  Saint-Flour, Lecture Notes in Mathematics 307, Springer, 1973; translated with notes by
  P. Ouwehand as *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, the martingales `M^u`
  of the proof of Theorem 1.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal ENNReal Topology

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- If `X s` is in `Lᵖ` for some `s ≠ 0`, then so is every `X t`. -/
theorem memLp_eval (hX : IsLevyProcessInLaw X P) {p : ℝ≥0∞} {s : ℝ≥0} (hs : s ≠ 0)
    (hXs : MemLp (X s) p P) (t : ℝ≥0) : MemLp (X t) p P := by
  have := hX.isProbabilityMeasure
  -- For `t ≤ s`, `X s = X t + (X s - X t)` with independent summands.
  have hle (t : ℝ≥0) (ht : t ≤ s) : MemLp (X t) p P :=
    (hX.indepFun_eval_sub ht).memLp_left_of_memLp_add (hX.aemeasurable t)
      ((hX.measurable s).sub (hX.measurable t)).aemeasurable (by simpa using hXs)
  -- An increment over an interval of length `s` has the law of `X s`.
  have hstep (r : ℝ≥0) (hr : MemLp (X r) p P) : MemLp (X (r + s)) p P := by
    have hinc : MemLp (fun ω ↦ X (r + s) ω - X r ω) p P :=
      (hX.identDistrib_eval_add_sub r s).memLp_iff.2 hXs
    convert hr.add hinc using 1
    ext ω
    simp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, t ≤ n * s := by
    obtain ⟨n, hn⟩ := exists_nat_ge (t / s)
    exact ⟨n, (div_le_iff₀ (pos_iff_ne_zero.2 hs)).1 hn⟩
  induction n generalizing t with
  | zero => exact hle t (by simp_all)
  | succ n ih =>
    rcases le_total t s with ht | ht
    · exact hle t ht
    · have := hstep (t - s) (ih (t - s) (tsub_le_iff_right.2 (by simpa [add_one_mul] using hn)))
      rwa [tsub_add_cancel_of_le ht] at this

/-- If `X 1` is integrable, then so is every `X t`. -/
theorem integrable_eval (hX : IsLevyProcessInLaw X P) (h1 : Integrable (X 1) P) (t : ℝ≥0) :
    Integrable (X t) P := by
  rw [← memLp_one_iff_integrable] at h1 ⊢
  exact hX.memLp_eval one_ne_zero h1 t

/-- **The mean of a Lévy process.** If `X 1` is integrable, then `E[X t] = t E[X 1]`. -/
theorem integral_eval (hX : IsLevyProcessInLaw X P) (h1 : Integrable (X 1) P) (t : ℝ≥0) :
    ∫ ω, X t ω ∂P = t * ∫ ω, X 1 ω ∂P := by
  have := hX.isProbabilityMeasure
  -- The characteristic function of `X s` has derivative `I * E[X s]` at `0`.
  have hderiv (s : ℝ≥0) : HasDerivAt (charFun (P.map (X s))) (I * ∫ ω, X s ω ∂P) 0 := by
    have hmem : MemLp id ((1 : ℕ) : ℝ≥0∞) (P.map (X s)) := by
      rw [Nat.cast_one, memLp_one_iff_integrable, integrable_map_measure
        aestronglyMeasurable_id (hX.aemeasurable s)]
      exact hX.integrable_eval h1 s
    have hd := ((contDiff_charFun hmem).differentiable (by norm_num) 0).hasDerivAt
    rw [← iteratedDeriv_one, iteratedDeriv_charFun_zero hmem] at hd
    simp only [pow_one] at hd
    rwa [integral_map (f := fun x : ℝ ↦ x) (hX.aemeasurable s) aestronglyMeasurable_id] at hd
  -- The distinguished logarithm `L` of `charFun (X 1)` is `log ∘ charFun (X 1)` near `0`, so it
  -- has derivative `I * E[X 1]` at `0`.
  set L := distLog (charFun (P.map (X 1)))
  have hLc : Continuous L :=
    continuous_distLog continuous_charFun (by simp) (hX.charFun_map_ne_zero 1)
  have hφ (s : ℝ≥0) : charFun (P.map (X s)) = fun u ↦ cexp (s * L u) :=
    funext (hX.charFun_map_eq_cexp_mul_distLog s)
  have hLlog : (fun u ↦ log (charFun (P.map (X 1)) u)) =ᶠ[𝓝 0] L := by
    have hopen : IsOpen {z : ℂ | -Real.pi < z.im ∧ z.im < Real.pi} :=
      (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
    filter_upwards [hLc.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds (by simp [distLog_apply_zero, L, Real.pi_pos]))] with u hu
    simp only [hφ 1, NNReal.coe_one, ofReal_one, one_mul]
    exact log_exp hu.1 hu.2.le
  have hL : HasDerivAt L (I * ∫ ω, X 1 ω ∂P) 0 := by
    have h0 : charFun (P.map (X 1)) 0 = 1 := by simp
    have h := (hderiv 1).clog_real (by simp [h0])
    rw [h0, div_one] at h
    exact h.congr_of_eventuallyEq hLlog.symm
  -- Hence `charFun (X t) = exp (t * L)` has derivative `t * I * E[X 1]` at `0`.
  have ht := (hL.const_mul (t : ℂ)).cexp
  rw [show L 0 = 0 from distLog_apply_zero _, mul_zero, exp_zero, one_mul, ← hφ] at ht
  have h := (hderiv t).unique ht
  have h' : I * ((∫ ω, X t ω ∂P : ℝ) : ℂ) = I * ((t * ∫ ω, X 1 ω ∂P : ℝ) : ℂ) := by
    rw [h]; push_cast; ring
  exact_mod_cast mul_left_cancel₀ I_ne_zero h'

/-- **The variance of a Lévy process.** If `X 1` is square integrable, then
`Var[X t] = t Var[X 1]`. -/
theorem variance_eval (hX : IsLevyProcessInLaw X P) (h1 : MemLp (X 1) 2 P) (t : ℝ≥0) :
    variance (X t) P = t * variance (X 1) P := by
  have := hX.isProbabilityMeasure
  have hmem (s : ℝ≥0) : MemLp (X s) 2 P := hX.memLp_eval one_ne_zero h1 s
  -- Variances of independent increments add up.
  have hadd (s t : ℝ≥0) : variance (X (s + t)) P = variance (X s) P + variance (X t) P := by
    have hid : IdentDistrib (X (s + t) - X s) (X t) P P := hX.identDistrib_eval_add_sub s t
    have h := IndepFun.variance_add (hmem s) (hid.memLp_iff.2 (hmem t))
      (hX.indepFun_eval_sub le_self_add)
    rwa [add_sub_cancel, hid.variance_eq] at h
  refine Monotone.apply_eq_mul_of_map_add (f := fun s ↦ variance (X s) P) ?_ hadd t
  intro s t hst
  simp only
  rw [← add_tsub_cancel_of_le hst, hadd]
  exact le_add_of_nonneg_right (variance_nonneg _ _)

variable {ℱ : Filtration ℝ≥0 mΩ}

/-- Every increment `X t - X s`, `s ≤ t`, of a Lévy process in law is independent of the natural
filtration of `X` at time `s`. So the martingales below are martingales for the natural
filtration. -/
theorem indep_comap_sub_natural (hX : IsLevyProcessInLaw X P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (.comap (X t - X s) inferInstance)
      (Filtration.natural X (fun t ↦ (hX.measurable t).stronglyMeasurable) s) P := by
  rw [Filtration.natural_eq_comap]
  -- The history theorem is stated at `⊥`, which is `0` in `ℝ≥0`.
  exact ((IndepFun_iff_Indep _ _ _).mp
    (hX.hasIndepIncrements.indepFun_past_sub hX.measurable hX.ae_eval_zero hst)).symm

/-- If the increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`, then the conditional
expectation given `ℱ s` of a function of it is the mean of the same function of `X (t - s)`. -/
theorem condExp_comp_sub_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hX : IsLevyProcessInLaw X P) {s t : ℝ≥0} (hst : s ≤ t)
    (hindep : Indep (.comap (X t - X s) inferInstance) (ℱ s) P) {f : ℝ → E}
    (hf : StronglyMeasurable f) :
    P[fun ω ↦ f (X t ω - X s ω) | ℱ s] =ᵐ[P] fun _ ↦ ∫ ω, f (X (t - s) ω) ∂P := by
  have := hX.isProbabilityMeasure
  have hmap : P.map (X t - X s) = P.map (X (t - s)) := by
    simpa [add_tsub_cancel_of_le hst] using hX.map_eval_add_sub s (t - s)
  have hint : ∫ ω, f (X t ω - X s ω) ∂P = ∫ ω, f (X (t - s) ω) ∂P := by
    have h := integral_map (μ := P) (f := f) ((hX.measurable t).sub (hX.measurable s)).aemeasurable
      hf.aestronglyMeasurable
    rw [hmap, integral_map (hX.aemeasurable _) hf.aestronglyMeasurable] at h
    exact h.symm
  rw [← hint]
  exact condExp_indep_eq ((hX.measurable t).sub (hX.measurable s)).comap_le (ℱ.le s)
    (hf.comp_measurable (comap_measurable (X t - X s))) hindep

/-- **The compensated Lévy process is a martingale.** If `X` is adapted to `ℱ`, every
increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`, and `X 1` is integrable, then
`X t - t E[X 1]` is an `ℱ`-martingale. -/
theorem martingale_sub_mul_integral (hX : IsLevyProcessInLaw X P) (hℱ : StronglyAdapted ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    (h1 : Integrable (X 1) P) :
    Martingale (fun t ω ↦ X t ω - t * ∫ ω, X 1 ω ∂P) ℱ P := by
  have := hX.isProbabilityMeasure
  refine ⟨fun t ↦ (hℱ t).sub stronglyMeasurable_const, fun s t hst ↦ ?_⟩
  set m := ∫ ω, X 1 ω ∂P
  -- `X t - t m` is the past value `X s - t m` plus an increment independent of `ℱ s`.
  have hD : Integrable (fun ω ↦ X t ω - X s ω) P :=
    (hX.integrable_eval h1 t).sub (hX.integrable_eval h1 s)
  have hS : Integrable (fun ω ↦ X s ω - t * m) P :=
    (hX.integrable_eval h1 s).sub (integrable_const _)
  have hsplit : (fun ω ↦ X t ω - t * m) = (fun ω ↦ X t ω - X s ω) + fun ω ↦ X s ω - t * m := by
    ext ω
    simp only [Pi.add_apply]
    ring
  simp only [hsplit]
  filter_upwards [condExp_add hD hS (ℱ s),
    hX.condExp_comp_sub_eq_integral hst (hindep hst) (f := fun x ↦ x) stronglyMeasurable_id]
    with ω h₁ h₂
  rw [h₁, Pi.add_apply, h₂, condExp_of_stronglyMeasurable (f := fun ω ↦ X s ω - t * m) (ℱ.le s)
    ((hℱ s).sub stronglyMeasurable_const) hS, hX.integral_eval h1, NNReal.coe_sub hst]
  ring

/-- **The exponential martingale of a Lévy process.** If `X` is adapted to `ℱ` and every
increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`, then for every `u`,
`exp (i u X t) / E[exp (i u X t)]` is an `ℱ`-martingale. -/
theorem martingale_cexp_div_charFun (hX : IsLevyProcessInLaw X P) (hℱ : StronglyAdapted ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    (u : ℝ) :
    Martingale (fun t ω ↦ cexp (u * X t ω * I) / charFun (P.map (X t)) u) ℱ P := by
  have := hX.isProbabilityMeasure
  refine ⟨fun t ↦ (by fun_prop : Continuous fun x : ℝ ↦
    cexp (u * x * I) / charFun (P.map (X t)) u).comp_stronglyMeasurable (hℱ t), fun s t hst ↦ ?_⟩
  -- `e(X t) = e(X s) * e(X t - X s)` for `e x = exp (i u x)`, and the second factor is
  -- independent of `ℱ s`, with mean `charFun (X (t - s)) u`.
  have hint (Y : Ω → ℝ) (hY : Measurable Y) (c : ℂ) :
      Integrable (fun ω ↦ cexp (u * Y ω * I) / c) P := by
    refine Integrable.of_bound (((by fun_prop : Continuous fun x : ℝ ↦ cexp (u * x * I) / c)
      ).measurable.comp hY).aestronglyMeasurable ‖c⁻¹‖ (.of_forall fun ω ↦ ?_)
    rw [div_eq_mul_inv, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]
  have hsplit : (fun ω ↦ cexp (u * X t ω * I) / charFun (P.map (X t)) u) = fun ω ↦
      ContinuousLinearMap.mul ℝ ℂ (cexp (u * X s ω * I))
        (cexp (u * ((X t ω - X s ω : ℝ) : ℂ) * I) / charFun (P.map (X t)) u) := by
    ext ω
    rw [ContinuousLinearMap.mul_apply', ← mul_div_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  have hg : Integrable (fun ω ↦ cexp (u * ((X t ω - X s ω : ℝ) : ℂ) * I) /
      charFun (P.map (X t)) u) P :=
    hint (fun ω ↦ X t ω - X s ω) ((hX.measurable t).sub (hX.measurable s)) _
  have hfg := hint (X t) (hX.measurable t) (charFun (P.map (X t)) u)
  rw [hsplit] at hfg
  have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    ((by fun_prop : Continuous fun x : ℝ ↦ cexp (u * x * I)).comp_stronglyMeasurable (hℱ s))
    hfg hg
  have hcond := hX.condExp_comp_sub_eq_integral hst (hindep hst)
    (f := fun x ↦ cexp (u * x * I) / charFun (P.map (X t)) u)
    (by fun_prop : Continuous fun x : ℝ ↦
      cexp (u * x * I) / charFun (P.map (X t)) u).stronglyMeasurable
  simp only [hsplit]
  filter_upwards [hpull, hcond] with ω h₁ h₂
  rw [h₁, ContinuousLinearMap.mul_apply', h₂, integral_div,
    ← integral_map (f := fun x : ℝ ↦ cexp (u * x * I)) (hX.aemeasurable _) (by fun_prop),
    ← charFun_apply_real, ← add_tsub_cancel_of_le hst, hX.charFun_map_add, add_tsub_cancel_left,
    Pi.mul_apply, div_mul_cancel_right₀ (hX.charFun_map_ne_zero (t - s) u), div_eq_mul_inv]

/-- **The compensated square of a Lévy process is a martingale.** If `X` is adapted to `ℱ`,
every increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`, and `X 1` is square integrable,
then `(X t - t E[X 1]) ^ 2 - t Var[X 1]` is an `ℱ`-martingale. -/
theorem martingale_sq_sub_mul_variance (hX : IsLevyProcessInLaw X P)
    (hℱ : StronglyAdapted ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    (h1 : MemLp (X 1) 2 P) :
    Martingale (fun t ω ↦ (X t ω - t * ∫ ω, X 1 ω ∂P) ^ 2 - t * variance (X 1) P) ℱ P := by
  have := hX.isProbabilityMeasure
  have hint1 : Integrable (X 1) P := h1.integrable one_le_two
  have hM := hX.martingale_sub_mul_integral hℱ hindep hint1
  set m := ∫ ω, X 1 ω ∂P
  have hmem (t : ℝ≥0) : MemLp (fun ω ↦ X t ω - t * m) 2 P :=
    (hX.memLp_eval one_ne_zero h1 t).sub (memLp_const _)
  refine ⟨fun t ↦ (((hℱ t).sub stronglyMeasurable_const).pow 2).sub stronglyMeasurable_const,
    fun s t hst ↦ ?_⟩
  -- By the martingale property of `X t - t m`, the conditional square is the past square plus
  -- the conditional square of the increment, a function of `X t - X s` independent of `ℱ s`.
  have hsq : P[fun ω ↦ (X t ω - t * m) ^ 2 | ℱ s] =ᵐ[P] fun ω ↦ (X s ω - s * m) ^ 2 +
      P[fun ω ↦ (X t ω - X s ω - (t - s : ℝ≥0) * m) ^ 2 | ℱ s] ω := by
    have hfun : (fun ω ↦ (X t ω - t * m - (X s ω - s * m)) ^ 2) =
        fun ω ↦ (X t ω - X s ω - (t - s : ℝ≥0) * m) ^ 2 := by
      ext ω
      rw [NNReal.coe_sub hst]
      ring
    simpa only [hfun] using hM.condExp_sq hst (hmem t)
  have hinc := hX.condExp_comp_sub_eq_integral hst (hindep hst)
    (f := fun x ↦ (x - (t - s : ℝ≥0) * m) ^ 2) (by fun_prop : Continuous fun x : ℝ ↦
      (x - (t - s : ℝ≥0) * m) ^ 2).stronglyMeasurable
  -- The mean of the squared increment is the variance of `X (t - s)`, that is `(t - s) Var[X 1]`.
  have hvar : ∫ ω, (X (t - s) ω - (t - s : ℝ≥0) * m) ^ 2 ∂P =
      (t - s : ℝ≥0) * variance (X 1) P := by
    rw [← hX.variance_eval h1, variance_eq_integral (hX.aemeasurable _), hX.integral_eval hint1]
  have hlin := condExp_sub (m := ℱ s) (hmem t).integrable_sq
    (integrable_const ((t : ℝ) * variance (X 1) P))
  simp only [Pi.sub_def] at hlin
  filter_upwards [hlin, hsq, hinc] with ω h₁ h₂ h₃
  rw [h₁, h₂, h₃, hvar, condExp_const (ℱ.le s), NNReal.coe_sub hst]
  ring

end TauCeti.IsLevyProcessInLaw
