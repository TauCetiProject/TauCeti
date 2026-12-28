/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Basic

/-!
# Martingales obtained by subtracting a time integral

Let the times be linearly ordered, with a topology in which the rays `Iic t` are closed and with
measurable open sets. Let `ℱ` be a filtration that is σ-finite under `P`, and let `μ` be an s-finite
measure on the times. Let `Y` be a strongly adapted integrable process and `H` a strongly
progressive process, with values in a Banach space, and let `H` be integrable over `Iic t × Ω` for
every time `t`. If for `s ≤ t` and every event `A` of `ℱ s` the integral of `Y t - Y s` over `A` is
the integral over `r` in `(s, t]` of the integral of `H r` over `A`, then
`Y t - ∫ s in Iic t, H s ∂μ` is a martingale
(`MeasureTheory.StronglyAdapted.martingale_sub_setIntegral_Iic`). Dynkin's martingales of Markov
processes are of this form, with `Y t = f (X t)` and `H t = L f (X t)` for the generator `L`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 4, Proposition 1.7.
-/

public section

open Set

namespace MeasureTheory

/-- Let `ℱ` be a filtration that is σ-finite under `P`, and let `μ` be an s-finite measure on the
times. Let `Y` be a strongly adapted integrable process and `H` a strongly progressive process,
with values in a Banach space, and let `H` be integrable over `Iic t × Ω` for every `t`. If for
`s ≤ t` and every event `A` of `ℱ s` the integral of `Y t - Y s` over `A` is the integral over `r`
in `(s, t]` of the integral of `H r` over `A`, then `Y t - ∫ s in Iic t, H s ∂μ` is a
martingale. -/
theorem StronglyAdapted.martingale_sub_setIntegral_Iic {ι Ω E : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [ClosedIicTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration P ℱ]
    {μ : Measure ι} [SFinite μ] {Y H : ι → Ω → E} (hY : StronglyAdapted ℱ Y)
    (hYi : ∀ t, Integrable (Y t) P) (hH : IsStronglyProgressive ℱ H)
    (hHi : ∀ t, Integrable (Function.uncurry H) ((μ.restrict (Iic t)).prod P))
    (h : ∀ ⦃s t : ι⦄, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      ∫ ω in A, Y t ω ∂P - ∫ ω in A, Y s ω ∂P = ∫ r in Ioc s t, ∫ ω in A, H r ω ∂P ∂μ) :
    Martingale (fun t ω ↦ Y t ω - ∫ s in Iic t, H s ω ∂μ) ℱ P := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨t₀⟩⟩
  · exact ⟨isEmptyElim, @fun i ↦ isEmptyElim i⟩
  have : SigmaFinite P := .of_trim (ℱ.le t₀)
  have hint (t : ι) : Integrable (fun ω ↦ ∫ s in Iic t, H s ω ∂μ) P := (hHi t).integral_prod_right
  have hA (t : ι) (A : Set Ω) :
      Integrable (Function.uncurry H) ((μ.restrict (Iic t)).prod (P.restrict A)) :=
    (hHi t).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hHm (t : ι) : StronglyMeasurable[ℱ t] fun ω ↦ ∫ s in Iic t, H s ω ∂μ := by
    simp only [← integral_subtype_comap measurableSet_Iic]
    let : MeasurableSpace Ω := ℱ t
    exact (hH t).integral_prod_left'
  refine (StronglyAdapted.martingale_iff_setIntegral_eq (fun t ↦ (hY t).sub (hHm t))
    fun t ↦ (hYi t).sub (hint t)).2 fun s t hst A hAs ↦ ?_
  -- By Fubini's theorem, the time integral can be taken outside the expectation.
  have hfub (t : ι) : ∫ ω in A, ∫ s in Iic t, H s ω ∂μ ∂P = ∫ s in Iic t, ∫ ω in A, H s ω ∂P ∂μ :=
    (integral_integral_swap (hA t A)).symm
  have hg : IntegrableOn (fun s ↦ ∫ ω in A, H s ω ∂P) (Iic t) μ := (hA t A).integral_prod_left
  have hsplit := setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    (hg.mono_set (Iic_subset_Iic.2 hst)) (hg.mono_set (Ioc_subset_Iic_self (a := s)))
  rw [Iic_union_Ioc_eq_Iic hst, ← h hst A hAs] at hsplit
  simp only [Pi.sub_apply]
  rw [integral_sub (hYi s).integrableOn (hint s).integrableOn,
    integral_sub (hYi t).integrableOn (hint t).integrableOn, hfub, hfub, hsplit]
  abel

end MeasureTheory
