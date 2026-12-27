/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ClassD
public import TauCeti.Probability.Martingale.SquareIntegrable.Basic
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Square-integrable martingales are of class D

Let `X` be a square-integrable martingale with values in a Banach space, indexed by a
second-countable linear order, for a finite measure. Then `X` is of class D
(`TauCeti.IsSquareIntegrable.isClassD`), and so is the nonnegative submartingale `‖X‖²`
(`TauCeti.IsSquareIntegrable.isClassD_sq_norm`): by Doob's `L²` inequality `sup_t ‖X_t‖²` has finite
expectation, so that `‖X‖²` is uniformly integrable. Class D is the hypothesis under which the
Doob–Meyer theorem decomposes `‖X‖²` as a uniformly integrable martingale plus a predictable
nondecreasing process, the predictable quadratic variation of `X`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§16–18.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.5.

## Provenance

The statement that `‖X‖²` is of class D, and its proof from Doob's `L²` inequality, follow
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/SquareIntegrable.lean` by Rémy Degenne, with code by Etienne
Marion and Yongxi Lin, declaration `classD_pow_two`. There the martingale is real and the filtration
satisfies the usual conditions; here the values are in a Banach space, the filtration is arbitrary,
and class D is deduced from the criterion for nonnegative submartingales.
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
  have hcont (ω : Ω) : IsRightContinuous (X · ω) := (hX.isCadlag ω).isRightContinuous
  have hsub := hX.submartingale_sq_norm
  refine (hsub.isClassD_iff_uniformIntegrable (Z := 0)
    (.of_forall fun ω t ↦ (hcont ω t).norm.pow 2) (integrable_zero _ _ _)
    fun t ↦ .of_forall fun ω ↦ sq_nonneg ‖X t ω‖).2 ?_
  -- The values are dominated by `sup_t ‖X_t‖²`, which has finite expectation.
  refine uniformIntegrable_of_eNorm_rpow_le_of_lintegral_lt_top
    (G := fun ω ↦ (⨆ t, ‖X t ω‖ₑ) ^ 2) le_rfl ENNReal.one_ne_top
    (fun t ↦ (hsub.integrable t).aestronglyMeasurable)
    ((hX.martingale.aemeasurable_iSup_eNorm_of_isRightContinuous (.of_forall hcont)).pow_const 2)
    hX.lintegral_iSup_eNorm_sq_lt_top fun t ↦ .of_forall fun ω ↦ ?_
  simpa [eNorm_pow] using pow_le_pow_left (le_iSup (fun t ↦ ‖X t ω‖ₑ) t) 2

end TauCeti.IsSquareIntegrable
