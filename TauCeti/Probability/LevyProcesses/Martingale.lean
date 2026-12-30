/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.LevyProcesses.Moments
public import TauCeti.Probability.LevyProcesses.Triplet
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.SecondMoment

/-!
# Martingales of a Lévy process

Let `X` be a Lévy process in law and `ℱ` a filtration to which `X` is adapted and such that every
increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`; the natural filtration of `X` is one
(`ProbabilityTheory.HasIndepIncrements.indep_comap_sub_natural`). Then for a strongly measurable
`f`, the conditional expectation of `f (X t - X s)` given `ℱ s` is almost surely the constant
Bochner integral of `f (X (t - s))` (with Mathlib's convention that both vanish without
integrability), and three classical processes are `ℱ`-martingales: for every `u`,
`exp (i u X t) / E[exp (i u X t)]`; if `X 1` is integrable, `X t - t E[X 1]`; and if `X 1` is
square integrable, `(X t - t E[X 1]) ^ 2 - t Var[X 1]`. The normalising factor of the first is
`exp (t * distLog φ u)` with `φ` the characteristic function of `X 1`
(`TauCeti.IsLevyProcessInLaw.charFun_map_eq_cexp_mul_distLog`); if the law of `X 1` has
Lévy–Khintchine exponent `ψ`, it is `exp (t ψ u)`, so that `exp (i u X t - t ψ u)` is a martingale.
The moments used here are in `TauCeti.Probability.LevyProcesses.Moments`.

## Main results

* `TauCeti.IsLevyProcessInLaw.condExp_comp_sub_eq_integral`: `E[f(X t - X s) | ℱ s]` is almost
  surely the constant `∫ f (X (t - s)) dP`.
* `TauCeti.IsLevyProcessInLaw.condExp_comp_eq_integral`: the Markov property, that is,
  `E[f (X t) | ℱ s]` is almost surely `E f (x + X (t - s))` at `x = X s`.
* `TauCeti.IsLevyProcessInLaw.martingale_cexp_div_charFun`,
  `TauCeti.IsLevyProcessInLaw.martingale_sub_mul_integral`,
  `TauCeti.IsLevyProcessInLaw.martingale_sq_sub_mul_variance`: the exponential, compensated and
  compensated-square martingales.
* `TauCeti.IsLevyProcessInLaw.martingale_cexp_sub_mul_exponent`: the exponential martingale
  `exp (i u X t - t ψ u)`, for a triplet of the law of `X 1` with exponent `ψ`.

## Implementation notes

`condExp_comp_sub_eq_integral` follows the Brownian and Poisson versions
`TauCeti.Probability.IsFilteredPreBrownianReal.condExp_comp_sub_eq_integral` and
`TauCeti.Probability.IsFilteredPoissonProcess.condExp_comp_sub_eq_integral`, which apply
`MeasureTheory.condExp_indep_eq`; the Lévy version also identifies the law of the increment with
that of `X (t - s)` by stationarity. The compensated-square martingale follows the Poisson proof
of `TauCeti.Probability.IsFilteredPoissonProcess.condExp_compensated_sq` and
`TauCeti.Probability.IsFilteredPoissonProcess.martingale_compensated_sq_sub`, through the shared
identity `MeasureTheory.Martingale.condExp_sq`.

## References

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
  {ℱ : Filtration ℝ≥0 mΩ}

/-- If the increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`, then for `f` a.e. strongly
measurable under the law of `X (t - s)`, the conditional expectation of `f (X t - X s)` given
`ℱ s` is almost surely the constant `∫ f (X (t - s)) dP` (both are `0` if `f (X (t - s))` is not
integrable). This is the Lévy analogue of the Brownian and Poisson
`TauCeti.Probability.IsFilteredPreBrownianReal.condExp_comp_sub_eq_integral` and
`TauCeti.Probability.IsFilteredPoissonProcess.condExp_comp_sub_eq_integral`, with the law of the
increment identified by stationarity. -/
theorem condExp_comp_sub_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hX : IsLevyProcessInLaw X P) {s t : ℝ≥0} (hst : s ≤ t)
    (hindep : Indep (.comap (X t - X s) inferInstance) (ℱ s) P) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (P.map (X (t - s)))) :
    P[fun ω ↦ f (X t ω - X s ω) | ℱ s] =ᵐ[P] fun _ ↦ ∫ ω, f (X (t - s) ω) ∂P := by
  have := hX.isProbabilityMeasure
  borelize E
  -- By stationarity, the increment `X t - X s` has the law of `X (t - s)`.
  have hid : IdentDistrib (fun ω ↦ X t ω - X s ω) (X (t - s)) P P := by
    simpa only [add_tsub_cancel_of_le hst] using hX.identDistrib_eval_add_sub s (t - s)
  -- Under that law, `f` agrees almost everywhere with a strongly measurable `g`.
  set g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have h₁ : (fun ω ↦ f (X t ω - X s ω)) =ᵐ[P] fun ω ↦ g (X t ω - X s ω) :=
    ae_of_ae_map (p := fun y ↦ f y = g y) hid.aemeasurable_fst
      (by rw [hid.map_eq]; exact hf.ae_eq_mk)
  have h₂ : (fun ω ↦ f (X (t - s) ω)) =ᵐ[P] fun ω ↦ g (X (t - s) ω) :=
    ae_of_ae_map (p := fun y ↦ f y = g y) (hX.aemeasurable _) hf.ae_eq_mk
  rw [integral_congr_ae h₂]
  refine (condExp_congr_ae h₁).trans ((condExp_indep_eq
    ((hX.measurable t).sub (hX.measurable s)).comap_le (ℱ.le s)
    (hg.comp_measurable (comap_measurable (X t - X s))) hindep).trans (.of_forall fun _ ↦ ?_))
  exact (hid.comp hg.measurable).integral_eq

/-- **The Markov property of a Lévy process.** If `X s` is measurable for `ℱ s` and the increment
`X t - X s`, `s ≤ t`, is independent of `ℱ s`, then for `f` a.e. strongly measurable under the law
of `X t`, with `f (X t)` integrable, the conditional expectation of `f (X t)` given `ℱ s` is almost
surely `E f (x + X (t - s))` evaluated at `x = X s`. -/
theorem condExp_comp_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hX : IsLevyProcessInLaw X P) {s t : ℝ≥0} (hst : s ≤ t)
    (hs : Measurable[ℱ s] (X s)) (hindep : Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    {f : ℝ → E} (hf : AEStronglyMeasurable f (P.map (X t)))
    (hint : Integrable (fun ω ↦ f (X t ω)) P) :
    P[fun ω ↦ f (X t ω) | ℱ s] =ᵐ[P] fun ω ↦ ∫ ω', f (X s ω + X (t - s) ω') ∂P := by
  have := hX.isProbabilityMeasure
  have hinc : Measurable (X t - X s) := (hX.measurable t).sub (hX.measurable s)
  have hadd (ω : Ω) : X s ω + (X t - X s) ω = X t ω := by simp
  have hlaw : P.map (X t - X s) = P.map (X (t - s)) := by
    simpa only [add_tsub_cancel_of_le hst] using hX.map_eval_add_sub s (t - s)
  have hprod : P.map (fun ω ↦ (X s ω, (X t - X s) ω)) = (P.map (X s)).prod (P.map (X t - X s)) := by
    simpa using Probability.map_restrict_prodMk_eq_prod_of_indep (ℱ.le s) hs hinc hindep .univ
  have hf' : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f (p.1 + p.2))
      (P.map fun ω ↦ (X s ω, (X t - X s) ω)) := by
    refine AEStronglyMeasurable.comp_measurable ?_ measurable_add
    rw [Measure.map_map measurable_add ((hX.measurable s).prodMk hinc)]
    simpa only [Function.comp_def, hadd] using hf
  -- Freeze `X s` and integrate over the increment, which has the law of `X (t - s)`.
  have h := Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le s) hs hinc hindep hf'
    (by simpa only [hadd] using hint)
  rw [hprod, hlaw] at hf'
  simp only [hadd, hlaw] at h
  filter_upwards [h, ae_of_ae_map (hX.aemeasurable s) hf'.prodMk_left] with ω hω hfω
  exact hω.trans (integral_map (hX.aemeasurable _) hfω)

/-- **The compensated Lévy process is a martingale.** If `X` is adapted to `ℱ`, every
increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`, and `X 1` is integrable, then
`X t - t E[X 1]` is an `ℱ`-martingale. -/
theorem martingale_sub_mul_integral (hX : IsLevyProcessInLaw X P) (hℱ : StronglyAdapted ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    (h1 : Integrable (X 1) P) :
    Martingale (fun t ω ↦ X t ω - t * ∫ ω, X 1 ω ∂P) ℱ P := by
  have := hX.isProbabilityMeasure
  convert hℱ.martingale_sub_integral_of_indep_sub (hX.integrable_eval h1) hindep using 4 with t
  exact (hX.integral_eval t).symm

/-- **The exponential martingale of a Lévy process.** If `X` is adapted to `ℱ` and every
increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`, then for every `u`,
`exp (i u X t) / E[exp (i u X t)]` is an `ℱ`-martingale. -/
theorem martingale_cexp_div_charFun (hX : IsLevyProcessInLaw X P) (hℱ : StronglyAdapted ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    (u : ℝ) :
    Martingale (fun t ω ↦ cexp (u * X t ω * I) / charFun (P.map (X t)) u) ℱ P := by
  have := hX.isProbabilityMeasure
  refine ⟨fun t ↦ (by fun_prop : Continuous fun x : ℝ ↦
    cexp (u * x * I) / charFun (P.map (X t)) u).comp_stronglyMeasurable (hℱ t), fun {s t} hst ↦ ?_⟩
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
      cexp (u * x * I) / charFun (P.map (X t)) u).aestronglyMeasurable
  -- The increment factor has mean `charFun (X (t - s)) u`, and the normaliser factorises as
  -- `charFun (X t) u = charFun (X s) u * charFun (X (t - s)) u`.
  have hmean : ∫ ω, cexp (u * X (t - s) ω * I) ∂P = charFun (P.map (X (t - s))) u := by
    rw [charFun_apply_real,
      integral_map (f := fun x : ℝ ↦ cexp (u * x * I)) (hX.aemeasurable _) (by fun_prop)]
  have hnorm : charFun (P.map (X t)) u =
      charFun (P.map (X s)) u * charFun (P.map (X (t - s))) u := by
    rw [← Pi.mul_apply (charFun _), ← hX.charFun_map_add, add_tsub_cancel_of_le hst]
  simp only [hsplit]
  filter_upwards [hpull, hcond] with ω h₁ h₂
  rw [h₁, ContinuousLinearMap.mul_apply', h₂, integral_div, hmean, hnorm,
    div_mul_cancel_right₀ (hX.charFun_map_ne_zero (t - s) u), div_eq_mul_inv]

/-- **The exponential martingale of a Lévy process, through its exponent.** If `X` is adapted to
`ℱ`, every increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`, and the law of `X 1` has the
Lévy–Khintchine triplet `T`, with exponent `ψ`, then for every `u`, `exp (i u X t - t ψ u)` is an
`ℱ`-martingale. -/
theorem martingale_cexp_sub_mul_exponent (hX : IsLevyProcessInLaw X P)
    (hℱ : StronglyAdapted ℱ X)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) P)
    {T : LevyTriplet} (hT : HasLevyTriplet (P.map (X 1)) T) (u : ℝ) :
    Martingale (fun t ω ↦ cexp (u * X t ω * I - t * T.exponent u)) ℱ P := by
  simpa only [exp_sub, hX.charFun_map hT] using hX.martingale_cexp_div_charFun hℱ hindep u

/-- **The compensated square of a Lévy process is a martingale.** If `X` is adapted to `ℱ`,
every increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`, and `X 1` is square integrable,
then `(X t - t E[X 1]) ^ 2 - t Var[X 1]` is an `ℱ`-martingale. The proof follows the Poisson
`TauCeti.Probability.IsFilteredPoissonProcess.condExp_compensated_sq` and
`TauCeti.Probability.IsFilteredPoissonProcess.martingale_compensated_sq_sub`. -/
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
    fun {s t} hst ↦ ?_⟩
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
      (x - (t - s : ℝ≥0) * m) ^ 2).aestronglyMeasurable
  -- The mean of the squared increment is the variance of `X (t - s)`, that is `(t - s) Var[X 1]`.
  have hvar : ∫ ω, (X (t - s) ω - (t - s : ℝ≥0) * m) ^ 2 ∂P =
      (t - s : ℝ≥0) * variance (X 1) P := by
    rw [← hX.variance_eval, variance_eq_integral (hX.aemeasurable _), hX.integral_eval]
  have hlin := condExp_sub (m := ℱ s) (hmem t).integrable_sq
    (integrable_const ((t : ℝ) * variance (X 1) P))
  simp only [Pi.sub_def] at hlin
  filter_upwards [hlin, hsq, hinc] with ω h₁ h₂ h₃
  rw [h₁, h₂, h₃, hvar, condExp_const (ℱ.le s), NNReal.coe_sub hst]
  ring

end TauCeti.IsLevyProcessInLaw
