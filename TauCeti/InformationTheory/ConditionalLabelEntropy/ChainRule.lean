/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Sub

/-!
# The chain rule for the conditional entropy of standard-Borel labels

For standard-Borel labels `a`, `a'` and a label `b`, the conditional distribution of the pair
`(a, a')` given `b` is the composition-product of the conditional distribution of `a` given `b`
with that of `a'` given `(b, a)` (`TauCeti.condDistrib_prod_ae_eq_compProd`). Evaluated at the
atom `{(a x, a' x)}` it is the product of the two atom probabilities, and information is additive
on products (`TauCeti.atomInformation_mul`), so

`H((a, a') | b) = H(a | b) + H(a' | (b, a))`

(`TauCeti.conditionalLabelEntropy_prod_eq_add`), in `[0, ∞]`, with zero-probability atoms counted
as infinite information on both sides.

## References

* G. A. Margulis and G. M. Tomanov, Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces, Invent. Math. 116 (1994), 347–392, §9.3, pp. 381–383,
  doi:10.1007/BF01231565.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y Y' Z : Type*} {mX : MeasurableSpace X} [MeasurableSpace Y] [StandardBorelSpace Y]
  [Nonempty Y] [MeasurableSpace Y'] [StandardBorelSpace Y'] [Nonempty Y'] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {a : X → Y} {a' : X → Y'} {b : X → Z}

/-- **Disintegration of a pair.** The conditional distribution of `(a, a')` given `b` is, almost
everywhere for the law of `b`, the composition-product of the conditional distribution of `a`
given `b` with the conditional distribution of `a'` given `(b, a)`. -/
theorem condDistrib_prod_ae_eq_compProd (ha : AEMeasurable a μ) (ha' : AEMeasurable a' μ)
    (hb : AEMeasurable b μ) :
    condDistrib (fun x ↦ (a x, a' x)) b μ =ᵐ[μ.map b]
      condDistrib a b μ ⊗ₖ condDistrib a' (fun x ↦ (b x, a x)) μ := by
  refine condDistrib_ae_eq_of_measure_eq_compProd hb (ha.prodMk ha') ?_
  rw [← Measure.compProd_assoc', compProd_map_condDistrib hb ha,
    compProd_map_condDistrib (hb.prodMk ha) ha',
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) ((hb.prodMk ha).prodMk ha')]
  rfl

/-- **Chain rule.** For standard-Borel labels `a`, `a'` and a label `b`,
`H((a, a') | b) = H(a | b) + H(a' | (b, a))`. -/
theorem conditionalLabelEntropy_prod_eq_add (ha : AEMeasurable a μ) (ha' : AEMeasurable a' μ)
    (hb : AEMeasurable b μ) :
    conditionalLabelEntropy μ (fun x ↦ (a x, a' x)) b =
      conditionalLabelEntropy μ a b + conditionalLabelEntropy μ a' (fun x ↦ (b x, a x)) := by
  rw [conditionalLabelEntropy_eq_of_ae_eq hb (condDistrib_prod_ae_eq_compProd ha ha' hb).symm,
    conditionalLabelEntropy_def, conditionalLabelEntropy_def, ← lintegral_add_left']
  · refine lintegral_congr fun x ↦ ?_
    rw [← Set.singleton_prod_singleton, Kernel.compProd_apply_prod (measurableSet_singleton _)
      (measurableSet_singleton _), lintegral_singleton, mul_comm, atomInformation_mul prob_le_one
      prob_le_one]
  · simpa only [Kernel.comap_apply, Function.comp_def] using (measurable_atomInformation.comp
      (((condDistrib a b μ).comap Prod.fst measurable_fst).measurable_apply_singleton
        measurable_snd)).comp_aemeasurable (hb.prodMk ha)

end TauCeti
