/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.Strip.Bilinear

/-!
# Bilinear products in the Sobolev spaces `W^{1,p}` of the cylinder, for `p > 2`

Let `B : V →L[ℝ] V' →L[ℝ] W` be a continuous bilinear map. The product `z ↦ B (ξ z) (η z)` of two
test sections of the cylinder `ℝ × S¹` is a test section
(`TauCeti.CylinderSobolev.bilin_mem_testSection`), and for `2 < p < ∞` Morrey's estimate bounds
the test sections by their `W^{1,p}` norms
(`TauCeti.CylinderSobolev.exists_ae_norm_le_mul_norm_toW1p`). So the product of the Sobolev spaces
over the strip, `TauCeti.StripSobolev.bilinL`, is a continuous bilinear map

`W^{1,p}(ℝ × S¹, V) × W^{1,p}(ℝ × S¹, V') → W^{1,p}(ℝ × S¹, W)`,

with norm at most `‖B‖ (C + C')` for the Morrey constants `C` and `C'`
(`TauCeti.StripSobolev.norm_bilinL_apply_apply_le`), uniformly along the cylinder, commuting with
translation along it (`TauCeti.StripSobolev.translate_bilinL`), and given almost everywhere by the
Leibniz rule on the `Lᵖ` jets (`TauCeti.StripSobolev.coeFn_bilinL`). The continuous
representative of a product is the product of the continuous representatives
(`TauCeti.CylinderSobolev.continuousValue_bilinL`).

These products, with constants uniform along the cylinder, are the nonlinear estimates used to set
up the Floer operator on increments of Floer cylinders.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on the Sobolev embedding `W^{1,p} ⊂ C⁰` for `p > 2` on surfaces and the resulting products.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

open StripSobolev (stripMeasure toJetClosure denseRange_toJetClosure bilinL bilinL_toJetClosure
  continuous_bilinL)

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W] (B : V →L[ℝ] V' →L[ℝ] W)

/-- **Products of test sections of the cylinder** are test sections: `B` preserves `C²` regularity,
periodicity in `t` and vanishing for `|s|` large. -/
theorem bilin_mem_testSection {ξ : ℝ × ℝ → V} {η : ℝ × ℝ → V'} (hξ : ξ ∈ testSection V)
    (hη : η ∈ testSection V') : (fun z ↦ B (ξ z) (η z)) ∈ testSection W := by
  obtain ⟨hξ2, hξp, R, hR⟩ := mem_testSection_iff.1 hξ
  obtain ⟨hη2, hηp, -⟩ := mem_testSection_iff.1 hη
  refine mem_testSection_iff.2 ⟨B.isBoundedBilinearMap.contDiff.comp (hξ2.prodMk hη2),
    fun s t ↦ by simp only [hξp, hηp], R, fun s t hs ↦ ?_⟩
  simp [hR s t hs]

variable [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Morrey's estimate on the cylinder**, for `2 < p < ∞`: the test sections are bounded by a
constant times the `W^{1,p}` norms of their jets. This is the boundedness hypothesis of
`TauCeti.StripSobolev.bilinL` for the Sobolev spaces `W1p V p` of the cylinder. -/
theorem exists_ae_norm_le_mul_norm_toW1p (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ ξ : testSection V, ∀ᵐ z ∂stripMeasure,
      ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toW1p p ξ‖ := by
  obtain ⟨C, hC⟩ := exists_norm_testSectionToBCF_le (V := V) hp hpt
  refine ⟨C.toNNReal, fun ξ ↦ Eventually.of_forall fun z ↦ ?_⟩
  have h := (testSectionToBCF ξ).norm_coe_le_norm z
  rw [coe_testSectionToBCF] at h
  exact h.trans ((hC ξ).trans (by gcongr; exact Real.le_coe_toNNReal C))

variable (hB : ∀ ξ ∈ testSection V, ∀ η ∈ testSection V', (fun z ↦ B (ξ z) (η z)) ∈ testSection W)
  (hS : ∃ C : ℝ≥0, ∀ ξ : testSection V, ∀ᵐ z ∂stripMeasure,
    ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toW1p p ξ‖)
  (hS' : ∃ C : ℝ≥0, ∀ η : testSection V', ∀ᵐ z ∂stripMeasure,
    ‖(η : ℝ × ℝ → V') z‖ ≤ C * ‖toW1p p η‖)

/-- **The continuous representative of a product** of elements of `W^{1,p}` of the cylinder, for
`2 < p < ∞`, is the product of their continuous representatives. -/
theorem continuousValue_bilinL [CompleteSpace V'] [CompleteSpace W] (hp : 2 < p) (hpt : p ≠ ∞)
    (x : W1p V p) (y : W1p V' p) (z : ℝ × ℝ) :
    continuousValue p (bilinL B hB hS hS' x y) z =
      B (continuousValue p x z) (continuousValue p y z) := by
  have hc₁ : Continuous fun xy : W1p V p × W1p V' p ↦
      continuousValue p (bilinL B hB hS hS' xy.1 xy.2) z :=
    (BoundedContinuousFunction.evalCLM ℝ z).continuous.comp
      ((continuousValue p).continuous.comp (continuous_bilinL hB hS hS'))
  have hc₂ : Continuous fun xy : W1p V p × W1p V' p ↦
      B (continuousValue p xy.1 z) (continuousValue p xy.2 z) :=
    B.continuous₂.comp
      ((((BoundedContinuousFunction.evalCLM ℝ z).continuous.comp
        (continuousValue p).continuous).comp continuous_fst).prodMk
      (((BoundedContinuousFunction.evalCLM ℝ z).continuous.comp
        (continuousValue p).continuous).comp continuous_snd))
  refine ((denseRange_toJetClosure p _).prodMap (denseRange_toJetClosure p _)).induction_on
    (p := fun xy : W1p V p × W1p V' p ↦
      continuousValue p (bilinL B hB hS hS' xy.1 xy.2) z =
        B (continuousValue p xy.1 z) (continuousValue p xy.2 z)) (x, y)
    (isClosed_eq hc₁ hc₂) fun ⟨ξ, η⟩ ↦ ?_
  simp only [Prod.map_apply, bilinL_toJetClosure]
  rw [coe_continuousValue_toW1p hp hpt, coe_continuousValue_toW1p hp hpt,
    coe_continuousValue_toW1p hp hpt]

end TauCeti.CylinderSobolev
