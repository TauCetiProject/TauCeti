/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ClassD
public import TauCeti.Probability.Martingale.SquareIntegrable.Basic
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Square-integrable martingales are of class D

Let `X` be a square-integrable martingale with values in a Banach space, indexed by a
second-countable linear order, for a finite measure. By Doob's `L²` inequality, `sup_t ‖X_t‖²` has
finite expectation. Hence the submartingale `‖X‖²` is of class D
(`TauCeti.IsSquareIntegrable.isClassD_sq_norm`). Class D is the hypothesis under which the
Doob–Meyer theorem decomposes `‖X‖²` as a uniformly integrable martingale plus a predictable
increasing process, the predictable quadratic variation of `X`. The martingale `X` itself is also of
class D (`TauCeti.IsSquareIntegrable.isClassD`).

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§16–18.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.5.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.IsSquareIntegrable

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- A square-integrable martingale is of class D. -/
theorem isClassD (hX : IsSquareIntegrable X ℱ μ) : IsClassD X ℱ μ :=
  (hX.martingale.isClassD_iff_uniformIntegrable
    (.of_forall fun ω ↦ (hX.isCadlag ω).isRightContinuous)).2 hX.uniformIntegrable

/-- The squared norm of a square-integrable martingale is of class D. -/
theorem isClassD_sq_norm (hX : IsSquareIntegrable X ℱ μ) :
    IsClassD (fun t ω ↦ ‖X t ω‖ ^ 2) ℱ μ := by
  have hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω) :=
    .of_forall fun ω ↦ (hX.isCadlag ω).isRightContinuous
  -- All the values are dominated by `sup_t ‖X_t‖²`, which has finite expectation.
  refine isClassD_iff.2 <| uniformIntegrable_of_eNorm_rpow_le_of_lintegral_lt_top
    (G := fun ω ↦ (⨆ t, ‖X t ω‖ₑ) ^ 2) le_rfl ENNReal.one_ne_top (fun τ ↦ ?_)
    ((hX.martingale.aemeasurable_iSup_eNorm_of_isRightContinuous hcont).pow_const 2)
    hX.lintegral_iSup_eNorm_sq_lt_top fun τ ↦ .of_forall fun ω ↦ ?_
  · obtain ⟨T, hT⟩ := τ.property.2
    have hint := hX.martingale.integrable_stoppedValue hcont τ.property.1 hT
    exact hint.aestronglyMeasurable.norm.pow 2
  · simpa [stoppedValue, eNorm_pow] using
      pow_le_pow_left (le_iSup (fun t ↦ ‖X t ω‖ₑ) (τ.val ω).untopA) 2

end TauCeti.IsSquareIntegrable
