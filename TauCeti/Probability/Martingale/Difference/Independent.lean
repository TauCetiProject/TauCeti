/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Finite
public import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Process.Filtration.Draw

/-!
# Centered independent increments are martingale differences

An almost-everywhere adapted finite sequence of centered Lᵖ variables, each independent
of its preceding conditioning level, is an Lᵖ martingale difference sequence. The measure
is finite and the exponent is at least one, including infinity. The Banach fibre need not
be separable.

For an infinite sequence `f 0, f 1, …` of independent centred random variables a filtration
can be chosen too: `ProbabilityTheory.iIndepFun.exists_filtration_condExp_eq_zero` gives a
filtration `ℱ` for which each `f t` is `ℱ (t + 1)`-measurable and `μ[f t | ℱ t] = 0` almost
everywhere, so that `f` is a martingale difference sequence for `ℱ` once each `f t` is integrable.
This is how independent noise enters results stated for martingale-difference noise, such as the
asymptotic linearity of averaged stochastic approximation.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, pp. 319–321.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {F : Filtration ℕ m} {p : ℝ≥0∞} {n : ℕ}

/-- Almost-everywhere adapted centered Lᵖ increments independent of the preceding level
form an Lᵖ martingale difference sequence. Independence is required only from the chosen past. -/
theorem lpDifferences_of_indep (hp : 1 ≤ p) (d : Fin n → Ω → E)
    (hd : ∀ i, AEStronglyMeasurable[F (i.val + 1)] (d i) μ)
    (hL : ∀ i, MemLp (d i) p μ) (hzero : ∀ i, ∫ ω, d i ω ∂μ = 0)
    (hind : ∀ i, Indep (MeasurableSpace.comap (d i) inferInstance) (F i.val) μ) :
    LpDifferences μ F p d := by
  rw [lpDifferences_iff]
  intro i
  have hint := (hL i).integrable hp
  refine ⟨hd i, hL i, fun s hs _ ↦ ⟨hint.integrableOn, ?_⟩⟩
  simpa only [id_eq, hzero i, smul_zero] using
    (hind i).symm.setIntegral_eq_smul (F.le i) (hL i).aemeasurable hs
      (hL i).aestronglyMeasurable.aestronglyMeasurable_id_map

end TauCeti

namespace ProbabilityTheory

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **A centred independent sequence has zero conditional means given its past.** There is a
filtration `ℱ` for which each `f t` is `ℱ (t + 1)`-measurable and `μ[f t | ℱ t] = 0` almost
everywhere. When each `f t` is moreover integrable, `f` is thus a martingale difference sequence
for `ℱ`. -/
theorem iIndepFun.exists_filtration_condExp_eq_zero {f : ℕ → Ω → E}
    (hf : ∀ t, StronglyMeasurable (f t)) (hfi : iIndepFun f μ) (hmean : ∀ t, μ[f t] = 0) :
    ∃ ℱ : Filtration ℕ m, (∀ t, StronglyMeasurable[ℱ (t + 1)] (f t)) ∧
      ∀ t, μ[f t | ℱ t] =ᵐ[μ] 0 := by
  -- Adapted from Mathlib's `iIndepFun.condExp_natural_ae_eq_of_lt`, which conditions on the
  -- natural filtration `Filtration.natural` via `iIndepFun.indep_comap_natural_of_lt`. Here the
  -- filtration is instead the strict past `ℱ t = σ(f 0, …, f (t - 1))`, trivial at `t = 0`.
  have := hfi.isProbabilityMeasure
  have hm (t : ℕ) : Measurable (f t) := (hf t).measurable
  have hcomap (t : ℕ) :
      StronglyMeasurable[MeasurableSpace.comap (f t) inferInstance] (f t) := by
    rw [stronglyMeasurable_iff_measurable_separable]
    exact ⟨measurable_iff_comap_le.2 le_rfl, (hf t).isSeparable_range⟩
  refine ⟨TauCeti.Probability.drawFiltration f hm, fun t ↦ (hcomap t).mono
    (measurable_iff_comap_le.1 (TauCeti.Probability.measurable_drawFiltration hm t.lt_succ_self)),
    fun t ↦ ?_⟩
  have hind : Indep (MeasurableSpace.comap (f t) inferInstance)
      (TauCeti.Probability.drawFiltration f hm t) μ := by
    rw [TauCeti.Probability.drawFiltration_eq_comap]
    exact (IndepFun_iff_Indep _ _ _).mp (hfi.indepFun_prefix hm t).symm
  filter_upwards [condExp_indep_eq (hm t).comap_le ((TauCeti.Probability.drawFiltration f hm).le t)
    (hcomap t) hind] with ω hω
  rw [hω, hmean t, Pi.zero_apply]

end ProbabilityTheory
