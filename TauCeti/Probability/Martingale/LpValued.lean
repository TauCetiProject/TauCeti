/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.MeasureTheory.Function.StronglyMeasurable.CountablyValued

/-!
# Fibres of `Lᵖ`-valued martingales on finite spaces

Let `f` be a martingale on a finite measure space `S` with values in the Bochner space
`Lᵖ(T; E)`. Evaluating the representatives of the values `f i ω` at a point `t ∈ T` gives an
`E`-valued process `ω ↦ f i ω t` on `S` for each `t`. For almost every `t` this process is again
a martingale (`MeasureTheory.Martingale.ae_martingale_coeFn`).

Since `S` is finite, every value `f i ω` is one of finitely many elements of `Lᵖ(T; E)`, so the
integrals of `f i` over the conditioning sets are finite linear combinations of these elements.
The representative of such a combination is almost everywhere the same combination of the
representatives (`MeasureTheory.SimpleFunc.coeFn_integral_Lp`). Countably many indices and
finitely many sets give a single exceptional null set in `T`.

This reduces inequalities for martingales with values in `Lᵖ(T; E)` on finite probability spaces,
such as martingale type and cotype bounds, to the same inequalities in `E`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {S T E ι : Type*} [Finite S] {mS : MeasurableSpace S} [MeasurableSpace T]
  {μ : Measure T} {ν : Measure S} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Fibres of an `Lᵖ`-valued martingale.** For a martingale `f` with values in `Lᵖ(T; E)` on a
finite space with a finite measure, indexed by a countable set, evaluating the representatives at
`t` gives an `E`-valued martingale `fun i ω ↦ f i ω t` for almost every `t`. -/
theorem Martingale.ae_martingale_coeFn [IsFiniteMeasure ν] [Preorder ι] [Countable ι]
    {ℱ : Filtration ι mS} {f : ι → S → Lp E p μ} (hf : Martingale f ℱ ν) :
    ∀ᵐ t ∂μ, Martingale (fun i ω ↦ (f i ω : T → E) t) ℱ ν := by
  have hsm (i : ι) (t : T) : StronglyMeasurable[ℱ i] fun ω ↦ (f i ω : T → E) t :=
    (hf.stronglyMeasurable i).comp_of_countable_range (Set.finite_range _).countable
      fun y : Lp E p μ ↦ (y : T → E) t
  have hint (i : ι) (t : T) : Integrable (fun ω ↦ (f i ω : T → E) t) ν :=
    -- On the finite space `S`, a strongly measurable function is a simple function.
    (⟨_, fun _ ↦ ((hsm i t).mono (ℱ.le i)).measurableSet_eq_fun stronglyMeasurable_const,
      Set.finite_range _⟩ : SimpleFunc S E).integrable_of_isFiniteMeasure
  -- For `i ≤ j`, the fibres of `f i` and `f j` have the same integrals over `ℱ i`-sets.
  have hset (i j : ι) (hij : i ≤ j) : ∀ᵐ t ∂μ, ∀ A : Set S, MeasurableSet[ℱ i] A →
      ∫ ω in A, (f i ω : T → E) t ∂ν = ∫ ω in A, (f j ω : T → E) t ∂ν := by
    rw [ae_all_iff]
    intro A
    by_cases hA : MeasurableSet[ℱ i] A
    · have hφ (k : ι) := SimpleFunc.coeFn_integral_Lp (μ := ν.restrict A)
        ⟨f k, fun _ ↦ ((hf.stronglyMeasurable k).mono (ℱ.le k)).measurableSet_eq_fun
          stronglyMeasurable_const, Set.finite_range _⟩
        (SimpleFunc.integrable_of_isFiniteMeasure _)
      filter_upwards [hφ i, hφ j] with t hi hj _
      -- The simple function `⟨f k, _, _⟩` coerces to `f k` by definition (`SimpleFunc.coe_mk`).
      calc ∫ ω in A, (f i ω : T → E) t ∂ν = ⇑(∫ ω in A, f i ω ∂ν) t := hi.symm
        _ = ⇑(∫ ω in A, f j ω ∂ν) t := by rw [hf.setIntegral_eq hij hA]
        _ = ∫ ω in A, (f j ω : T → E) t ∂ν := hj
    · exact .of_forall fun _ h ↦ absurd h hA
  have hall : ∀ᵐ t ∂μ, ∀ i j : ι, i ≤ j → ∀ A : Set S, MeasurableSet[ℱ i] A →
      ∫ ω in A, (f i ω : T → E) t ∂ν = ∫ ω in A, (f j ω : T → E) t ∂ν := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    by_cases hij : i ≤ j
    · exact (hset i j hij).mono fun _ h _ ↦ h
    · exact .of_forall fun _ h ↦ absurd h hij
  filter_upwards [hall] with t ht
  refine ⟨fun i ↦ hsm i t, fun i j hij ↦ ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) (hint j t)
    (fun _ _ _ ↦ (hint i t).integrableOn) (fun A hA _ ↦ ht i j hij A hA)
    (hsm i t).aestronglyMeasurable).symm

end MeasureTheory
