/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.JensenShannon.Basic
public import TauCeti.InformationTheory.MutualInformation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Conditional

/-!
# The mutual information of a bit and an observation

Draw a bit with law `π`, and then an observation from the law `κ false` or `κ true` according to the
bit. The mutual information of the bit and the observation is the Jensen–Shannon divergence of the
two conditional laws, with the probability `π {false}` of the first one as weight:

`I(π ⊗ₘ κ) = JS_{π {false}}(κ false, κ true)`.

Every Markov kernel on `Bool` is `Kernel.boolKernel μ ν` for its two values `μ` and `ν`, so this
also says that `JS_α(μ, ν)` is the information that an observation from `μ` or `ν` gives about which
of the two it was drawn from, if `μ` is chosen with probability `α`.

## Main results

* `MeasureTheory.Measure.mutualInfo_compProd_eq_jensenShannon`: the identity above.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/Divergence/MutualInformation/Bool.lean` by Rémy Degenne, declaration
`mutualInfo_compProd_bool`.

## References

* J. Lin, *Divergence measures based on the Shannon entropy*, IEEE Transactions on Information
  Theory 37 (1991), 145–151.
-/

public section

open InformationTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α : Type*} {mα : MeasurableSpace α}

/-- The mutual information of a bit with law `π` and an observation with law `κ false` or `κ true`,
according to the bit, is the Jensen–Shannon divergence of `κ false` and `κ true` whose weight is the
probability of `false`. -/
theorem mutualInfo_compProd_eq_jensenShannon (π : Measure Bool) [IsProbabilityMeasure π]
    (κ : Kernel Bool α) [IsMarkovKernel κ] :
    mutualInfo (π ⊗ₘ κ) = jensenShannon (π {false}).toNNReal (κ false) (κ true) := by
  have h₀ : ((π {false}).toNNReal : ℝ≥0∞) = π {false} := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have h₁ : ((1 - (π {false}).toNNReal : ℝ≥0) : ℝ≥0∞) = π {true} := by
    rw [ENNReal.coe_sub, ENNReal.coe_one, h₀,
      ← prob_compl_eq_one_sub (measurableSet_singleton false), Bool.compl_singleton, Bool.not_false]
  conv_lhs => rw [Kernel.eq_boolKernel κ]
  -- Both sides are the average divergence of the two laws from the law of the observation.
  rw [mutualInfo_compProd, klDiv_compProd_boolKernel_prod, boolKernel_comp_measure,
    jensenShannon_def]
  simp only [← coe_nnreal_smul, h₀, h₁, add_comm (π {true} • κ true)]

end MeasureTheory.Measure
