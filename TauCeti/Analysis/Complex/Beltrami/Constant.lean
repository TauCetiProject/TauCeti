/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Normalization
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Normalized weak solutions of the constant Beltrami equation

For `Complex.normSq a ≠ 1`, the normalized solution is the real-linear homeomorphism
`z ↦ (z + a * conj z) / (1 + a)` from `Beltrami.Normalization`. Its actual weak real derivative
is the same real-linear map. It belongs to every native local Sobolev class `MemW1pLoc p ⊤`.
In particular, for `‖a‖ < 1` it is the normalized locally `W¹,²` solution.
Every weak derivative witness is locally `Lᵖ` by
`MemW1pLoc.memLpLoc_of_hasWeakFDerivOn`; continuous linear evaluation then gives locally
`Lᵖ` real matrix entries.

Precomposing a continuous weak solution by the inverse normalized Beltrami map removes the
constant coefficient. The weak chain rule and Weyl's lemma make this composite entire.
If the original map is injective, the entire composite is affine. Since the normalized
Beltrami map fixes zero and one, normalization fixes the two affine constants directly.
Coefficient removal needs neither square integrability nor injectivity.

## References and provenance

The coefficient-removal/entire-injection uniqueness argument is informed by Wu Xiaobin's
public Li-Zhong QC formalization, copyright 2026 Wu Xiaobin, distributed under Apache-2.0.
The present proofs use Tau Ceti's native weak derivatives and Sobolev classes independently
of the source's quasiconformal interfaces.

* [Fixed original source](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/tree/1c0d5473c020b66ed5106331a38a61536760b9b2)
  and [complete Apache-2.0 license](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LICENSE).
* [Public plane uniqueness](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch02/S13_Representation.lean#L4696)
  and [provenance](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/PROVENANCE_EXTENSION.md).
-/

public noncomputable section

open Complex MeasureTheory TopologicalSpace
open scoped ComplexConjugate ENNReal

namespace TauCeti.Beltrami

/-- The normalized Beltrami map has the constant real weak derivative `normalizedLinearMap a`. -/
theorem hasWeakFDerivOn_normalizedLinearEquiv (a : ℂ) (ha : Complex.normSq a ≠ 1) :
    HasWeakFDerivOn volume ⊤ (normalizedLinearEquiv a ha) (fun _ => normalizedLinearMap a) := by
  apply hasWeakFDerivOn_of_eqOn_continuousLinearMap
  intro z _
  simp

/-- The normalized Beltrami map belongs to every local first-order Sobolev class. -/
theorem memW1pLoc_normalizedLinearEquiv (a : ℂ) (ha : Complex.normSq a ≠ 1) (p : ℝ≥0∞) :
    MemW1pLoc p ⊤ (normalizedLinearEquiv a ha) volume :=
  (normalizedLinearEquiv a ha).toContinuousLinearMap.memW1pLoc

end TauCeti.Beltrami

namespace TauCeti

/-- A continuous weak solution of the constant Beltrami equation becomes entire after
precomposition by the inverse normalized Beltrami map, for `Complex.normSq a ≠ 1`. -/
theorem HasWeakFDerivOn.differentiable_comp_beltramiNormalizedLinearEquiv_symm
    {f : ℂ → ℂ} {U : ℂ → ℂ →L[ℝ] ℂ} (hf : HasWeakFDerivOn volume ⊤ f U)
    (hc : Continuous f) {a : ℂ} (ha : Complex.normSq a ≠ 1)
    (heq : ∀ᵐ z ∂volume, (U z).toLinearMap.conjCoeff =
      a * (U z).toLinearMap.complexCoeff) :
    Differentiable ℂ (f ∘ (Beltrami.normalizedLinearEquiv a ha).symm) := by
  let n := Beltrami.normalizedLinearEquiv a ha
  have hw := hf.comp_continuousLinearEquiv_of_isAddHaarMeasure (μ := volume) n.symm
    (U := ⊤) (fun _ _ => Set.mem_univ _)
  have heq' : ∀ᵐ z ∂volume, (U (n.symm z)).toLinearMap.conjCoeff =
      a * (U (n.symm z)).toLinearMap.complexCoeff :=
    (n.symm.toContinuousAddEquiv.quasiMeasurePreserving_addHaar volume volume).ae heq
  have hzero : HasWeakConjWirtingerDerivOn volume ⊤ (f ∘ n.symm) 0 := by
    apply hw.hasWeakConjWirtingerDerivOn.congr_ae_deriv
    simp only [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [heq'] with z hz
    rw [(U (n.symm z)).comp_beltramiNormalizedLinearEquiv_symm ha hz]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, Pi.zero_apply]
    rw [mul_left_comm I, I_mul_I]
    simp
  exact differentiableOn_univ.1 (hzero.differentiableOn (hc.comp n.symm.continuous).continuousOn)

/-- Every continuous injective weak solution of a nondegenerate constant Beltrami equation
is a complex affine function of the normalized Beltrami map, with nonzero complex slope. -/
theorem HasWeakFDerivOn.exists_eq_mul_beltramiNormalizedLinearEquiv_add_of_injective
    {f : ℂ → ℂ} {U : ℂ → ℂ →L[ℝ] ℂ}
    (hf : HasWeakFDerivOn volume ⊤ f U) (hc : Continuous f) (hinj : Function.Injective f)
    {a : ℂ} (ha : Complex.normSq a ≠ 1)
    (heq : ∀ᵐ z ∂volume, (U z).toLinearMap.conjCoeff =
      a * (U z).toLinearMap.complexCoeff) :
    ∃ c b : ℂ, c ≠ 0 ∧ ∀ z, f z = c * Beltrami.normalizedLinearEquiv a ha z + b := by
  obtain ⟨c, b, hc₀, hcb⟩ :=
    Differentiable.exists_eq_mul_add_of_injective
      (hf.differentiable_comp_beltramiNormalizedLinearEquiv_symm hc ha heq)
      (hinj.comp (Beltrami.normalizedLinearEquiv a ha).symm.injective)
  refine ⟨c, b, hc₀, fun z => ?_⟩
  simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using
    hcb (Beltrami.normalizedLinearEquiv a ha z)

end TauCeti

namespace Homeomorph

/-- Every normalized plane homeomorphism satisfying a nondegenerate weak constant Beltrami
equation is the normalized real-linear solution. -/
theorem eq_beltramiNormalizedLinearEquiv (f : ℂ ≃ₜ ℂ) {a : ℂ}
    (ha : Complex.normSq a ≠ 1)
    {U : ℂ → ℂ →L[ℝ] ℂ} (hf : TauCeti.HasWeakFDerivOn volume ⊤ f U)
    (heq : ∀ᵐ z ∂volume, (U z).toLinearMap.conjCoeff =
      a * (U z).toLinearMap.complexCoeff) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    f = (TauCeti.Beltrami.normalizedLinearEquiv a ha).toHomeomorph := by
  obtain ⟨c, b, -, hcb⟩ := hf.exists_eq_mul_beltramiNormalizedLinearEquiv_add_of_injective
    f.continuous f.injective ha heq
  have hb : b = 0 := by simpa only [hf₀, map_zero, mul_zero, zero_add] using (hcb 0).symm
  have hc : c = 1 := by
    simpa only [hf₁, TauCeti.Beltrami.normalizedLinearEquiv_apply_one, mul_one, hb, add_zero]
      using (hcb 1).symm
  ext z
  simpa only [hc, one_mul, hb, add_zero, ContinuousLinearEquiv.coe_toHomeomorph] using hcb z

end Homeomorph

namespace TauCeti.Beltrami

/-- For a nondegenerate constant coefficient and every exponent `p`, exactly one normalized
plane homeomorphism belongs to `W¹,ᵖ_loc` and satisfies the weak Beltrami equation. -/
theorem existsUnique_normalized_memW1pLoc {a : ℂ} (ha : Complex.normSq a ≠ 1) (p : ℝ≥0∞) :
    ∃! f : ℂ ≃ₜ ℂ, f 0 = 0 ∧ f 1 = 1 ∧ MemW1pLoc p ⊤ f volume ∧
      ∃ U : ℂ → ℂ →L[ℝ] ℂ, HasWeakFDerivOn volume ⊤ f U ∧
        ∀ᵐ z ∂volume, (U z).toLinearMap.conjCoeff = a * (U z).toLinearMap.complexCoeff := by
  refine ⟨(normalizedLinearEquiv a ha).toHomeomorph, ?_, ?_⟩
  · refine ⟨(normalizedLinearEquiv a ha).map_zero, normalizedLinearEquiv_apply_one a ha,
      memW1pLoc_normalizedLinearEquiv a ha p, fun _ => normalizedLinearMap a,
      hasWeakFDerivOn_normalizedLinearEquiv a ha, ?_⟩
    exact Filter.Eventually.of_forall fun _ => conjCoeff_normalizedLinearMap_eq_mul_complexCoeff a
  · rintro f ⟨hf₀, hf₁, -, U, hf, heq⟩
    exact f.eq_beltramiNormalizedLinearEquiv ha hf heq hf₀ hf₁

end TauCeti.Beltrami
