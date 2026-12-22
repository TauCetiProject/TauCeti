/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IdentDistrib.Borel
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Predictable operator fields preserve conditional laws

Two variables with the same conditional law still have the same conditional law after
applying a common operator field whose fixed-vector evaluations are measurable at the
conditioning level. The field need not be measurable for the operator norm, bounded, or
separably valued. Only the input variable needs to be almost everywhere strongly measurable.
The conditioning measure may be sigma-finite while the ambient measure is infinite.

The underlying result permits any continuous substitution with measurable fixed-input
sections. It restricts the input to an essentially separable range before forming a jointly
measurable substitution. Applying the operator to both coordinates also preserves conditional
exchangeability. This allows predictable operator coefficients in decoupling comparisons
without imposing separability on the input or output Banach space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, pp. 319–328.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti.CondIdentDistrib

variable {Ω 𝕜 E F : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace F] [BorelSpace F]
  {f g : Ω → E} {A : Ω → E →L[𝕜] F}

/-- Applying a common operator field with measurable past orbits preserves
conditional laws. No operator-norm measurability, uniform bound, or completeness is needed. -/
theorem clm_apply_of_forall (h : CondIdentDistrib m f g μ)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] (hf : AEStronglyMeasurable f μ)
    (hA : ∀ x, Measurable[m] fun ω ↦ A ω x) :
    CondIdentDistrib m (fun ω ↦ A ω (f ω)) (fun ω ↦ A ω (g ω)) μ :=
  h.apply_of_forall_of_continuous hm hf hA (fun ω ↦ (A ω).continuous)

/-- A common operator field with strongly measurable past orbits preserves conditional
exchangeability of a pair with an a.e. strongly measurable first input. There is no separability or
operator-norm measurability assumption. -/
theorem swap_clm_apply_of_forall
    (h : CondIdentDistrib m (fun ω ↦ (f ω, g ω)) (fun ω ↦ (g ω, f ω)) μ)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf : AEStronglyMeasurable f μ)
    (hA : ∀ x, StronglyMeasurable[m] fun ω ↦ A ω x) :
    CondIdentDistrib m (fun ω ↦ (A ω (f ω), A ω (g ω)))
      (fun ω ↦ (A ω (g ω), A ω (f ω))) μ := by
  have hg := (h.identDistrib.comp measurable_fst).aestronglyMeasurable_snd hf
  -- The product Borel sigma-algebra may be larger than the product of the Borel algebras.
  have hB : @CondIdentDistrib Ω (E × E) mΩ (borel (E × E)) m
      (fun ω ↦ (f ω, g ω)) (fun ω ↦ (g ω, f ω)) μ := by
    borelize (E × E)
    exact h.comp_of_measurable_borel_prod hf hg measurable_id
  have hAB : @CondIdentDistrib Ω (F × F) mΩ (borel (F × F)) m
      (fun ω ↦ (A ω (f ω), A ω (g ω)))
      (fun ω ↦ (A ω (g ω), A ω (f ω))) μ := by
    borelize (E × E) (F × F)
    exact hB.clm_apply_of_forall hm (hf.prodMk hg)
      (A := fun ω ↦ (A ω).prodMap (A ω))
      (fun x ↦ ((hA x.1).prodMk (hA x.2)).measurable)
  have hforget : @Measurable (F × F) (F × F) (borel (F × F)) inferInstance id := by
    borelize (F × F)
    exact continuous_fst.measurable.prodMk continuous_snd.measurable
  exact @CondIdentDistrib.comp Ω (F × F) (F × F) m mΩ (borel (F × F))
    inferInstance μ _ _ hAB _ hforget

end TauCeti.CondIdentDistrib
