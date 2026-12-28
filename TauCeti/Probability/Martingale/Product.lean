/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Products of factors of conditional mean one or at most one

Let `ℱ` be a filtration indexed by `ℕ` and let each real factor `X s` be `ℱ (s + 1)`-measurable,
of mean one, and independent of `ℱ s`. Then the partial products
`∏_{s < t} X s` form a martingale: the factor `X t` added at time `t + 1` has conditional
expectation `E[X t] = 1` given `ℱ t`, and the product up to time `t` can be pulled out of the
conditional expectation. This is the multiplicative counterpart of the martingale of partial sums
of martingale differences. Normalised exponentials `exp (r Y s) / E[exp (r Y s)]` of independent
increments are the main example: their products are the exponential martingales of random walks.

Without independence, let the measure be finite and the factors almost surely nonnegative and
integrable with `E[X s | ℱ s] ≤ 1`. Then the partial products form a supermartingale.

## Main results

* `TauCeti.MeasureTheory.stronglyAdapted_prod_range`: the partial products are adapted.
* `TauCeti.MeasureTheory.integrable_prod_range`: the partial products are integrable.
* `TauCeti.MeasureTheory.martingale_prod_range`: the partial products form a martingale.
* `TauCeti.MeasureTheory.supermartingale_prod_range`: partial products of nonnegative factors of
  conditional mean at most one form a supermartingale.

## References

* D. Williams, *Probability with Martingales*, Cambridge University Press, 1991, §10.4,
  example (b): products of independent nonnegative random variables of mean one.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti

namespace MeasureTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {X : ℕ → Ω → ℝ}

/-- If each factor is `ℱ (s + 1)`-measurable, the partial products are adapted to `ℱ`. -/
theorem stronglyAdapted_prod_range (hX : ∀ s, StronglyMeasurable[ℱ (s + 1)] (X s)) :
    StronglyAdapted ℱ fun t ω ↦ ∏ s ∈ range t, X s ω := fun _ ↦
  Finset.stronglyMeasurable_fun_prod _ fun s hs ↦
    (hX s).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.1 hs)))

/-- If each factor is `ℱ (s + 1)`-measurable and independent of `ℱ s`, the next factor is
independent of the product of the earlier ones. -/
theorem indepFun_prod_range (hX : ∀ s, StronglyMeasurable[ℱ (s + 1)] (X s))
    (hind : ∀ s, Indep (.comap (X s) inferInstance) (ℱ s) μ) (t : ℕ) :
    IndepFun (fun ω ↦ ∏ s ∈ range t, X s ω) (X t) μ := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (hind t).symm
    (stronglyAdapted_prod_range hX t).measurable.comap_le

/-- Partial products of integrable factors, each independent of the earlier ones through the
filtration, are integrable. -/
theorem integrable_prod_range [IsFiniteMeasure μ] (hX : ∀ s, StronglyMeasurable[ℱ (s + 1)] (X s))
    (hind : ∀ s, Indep (.comap (X s) inferInstance) (ℱ s) μ) (hint : ∀ s, Integrable (X s) μ)
    (t : ℕ) : Integrable (fun ω ↦ ∏ s ∈ range t, X s ω) μ := by
  induction t with
  | zero => simp
  | succ t ih =>
    exact ((indepFun_prod_range hX hind t).integrable_mul ih (hint t)).congr
      (ae_of_all _ fun ω ↦ by simp [prod_range_succ])

/-- **Product martingale.** If each factor `X s` is `ℱ (s + 1)`-measurable, of mean one and
independent of `ℱ s`, the partial products `∏_{s < t} X s` form a martingale. The factors are
integrable because their Bochner integrals do not vanish, and independence then forces `μ` to be a
probability measure. -/
theorem martingale_prod_range (hX : ∀ s, StronglyMeasurable[ℱ (s + 1)] (X s))
    (hind : ∀ s, Indep (.comap (X s) inferInstance) (ℱ s) μ) (hmean : ∀ s, μ[X s] = 1) :
    Martingale (fun t ω ↦ ∏ s ∈ range t, X s ω) ℱ μ := by
  have hint (s : ℕ) : Integrable (X s) μ := integrable_of_integral_eq_one (hmean s)
  have : IsProbabilityMeasure μ := (hint 0).isProbabilityMeasure_of_indepFun _ _
    (fun h ↦ (hmean 0).trans_ne one_ne_zero (integral_eq_zero_of_ae h))
    (indepFun_prod_range hX hind 0).symm
  have hadp := stronglyAdapted_prod_range hX
  refine martingale_nat hadp (integrable_prod_range hX hind hint) fun t ↦ ?_
  have hsucc : (fun ω ↦ ∏ s ∈ range (t + 1), X s ω) = (fun ω ↦ ∏ s ∈ range t, X s ω) * X t := by
    ext ω
    simp [prod_range_succ]
  -- Pull out the `ℱ t`-measurable product, then use independence of `X t` from `ℱ t`.
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ t) (hadp t)
    ((indepFun_prod_range hX hind t).integrable_mul (integrable_prod_range hX hind hint t)
      (hint t)) (hint t)
  have hc : μ[X t | ℱ t] =ᵐ[μ] fun _ ↦ μ[X t] :=
    condExp_indep_eq ((hX t).mono (ℱ.le (t + 1))).measurable.comap_le (ℱ.le t)
      (comap_measurable (X t)).stronglyMeasurable (hind t)
  rw [hsucc]
  filter_upwards [hpull, hc] with ω h₁ h₂
  rw [h₁, Pi.mul_apply, h₂, hmean t, mul_one]

/-- **Product supermartingale.** On a finite measure space, if each factor `X s` is
`ℱ (s + 1)`-measurable, almost everywhere nonnegative and integrable, with `μ[X s | ℱ s] ≤ 1` almost
everywhere, then the partial products `∏_{s < t} X s` form a supermartingale. -/
theorem supermartingale_prod_range [IsFiniteMeasure μ]
    (hX : ∀ s, StronglyMeasurable[ℱ (s + 1)] (X s)) (h0 : ∀ s, 0 ≤ᵐ[μ] X s)
    (hint : ∀ s, Integrable (X s) μ) (hle : ∀ s, μ[X s | ℱ s] ≤ᵐ[μ] 1) :
    Supermartingale (fun t ω ↦ ∏ s ∈ range t, X s ω) ℱ μ := by
  have hadp := stronglyAdapted_prod_range hX
  have hsucc (t : ℕ) : (fun ω ↦ ∏ s ∈ range (t + 1), X s ω) =
      (fun ω ↦ ∏ s ∈ range t, X s ω) * X t := funext fun ω ↦ prod_range_succ (X · ω) t
  have hprod (t : ℕ) : Integrable (fun ω ↦ ∏ s ∈ range t, X s ω) μ := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hsucc]
      exact integrable_mul_of_condExp_le (ℱ.le t) (hadp t) ih (h0 t) (hint t) (hle t)
  refine supermartingale_nat hadp hprod fun t ↦ ?_
  -- Pull out the `ℱ t`-measurable product, which is almost everywhere nonnegative.
  have hpull := condExp_mul_of_stronglyMeasurable_left (hadp t) (hsucc t ▸ hprod (t + 1)) (hint t)
  rw [hsucc]
  filter_upwards [hpull, hle t, ae_all_iff.2 h0] with ω h₁ h₂ h₃
  rw [h₁, Pi.mul_apply]
  exact mul_le_of_le_one_right (prod_nonneg fun s _ ↦ h₃ s) h₂

end MeasureTheory

end TauCeti
