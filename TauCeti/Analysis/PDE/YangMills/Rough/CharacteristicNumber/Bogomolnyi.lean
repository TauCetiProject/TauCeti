/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.DimensionFour
import TauCeti.Analysis.InnerProductSpace.Nondegenerate

/-!
# The integrated Bogomol'nyi identities

Let `S` be a compact matrix structure group with its invariant inner product on the Lie algebra, and
let `A` be a potential on an open subset `Ω` of an oriented four-dimensional space, with curvature
`F` of finite energy `ℰ = ∫_Ω |F|²`. Split `F = F⁺ + F⁻` into its self-dual and anti-self-dual parts
and let `χ(A) = -∫_Ω ⟨F ∧ F⟩` be the characteristic number of the form `-⟨·,·⟩`
(`TauCeti.CompactMatrixStructureGroup.negInner`), computed in a positively oriented orthonormal
frame. Then

`ℰ - χ = 2 ∫_Ω |F⁺|²` and `ℰ + χ = 2 ∫_Ω |F⁻|²`.

So `|χ| ≤ ℰ`, with equality exactly when `F⁺ = 0` almost everywhere or `F⁻ = 0` almost everywhere.
The defect is `ℰ - |χ| = 2 min (∫ |F⁺|², ∫ |F⁻|²)`. Hence a curvature that is self-dual on one part
of `Ω` and anti-self-dual on another has a strict integrated inequality, although the pointwise
inequality is an equality everywhere.

The self-dual parts are those of linear maps on bivectors, so the statements take the curvature in
the form `F' : E → ⋀² E →ₗ[ℝ] 𝔤` with `F' x (v ∧ w) = F x v w` for almost every `x`. Such an `F'`
always exists (`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.exists_ae_apply_ιMulti`).

With this sign of `χ`, an anti-self-dual curvature has `ℰ = χ`.

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn`:

* `toReal_energy_sub_characteristicNumber_negInner` and
  `toReal_energy_add_characteristicNumber_negInner`: the two identities.
* `abs_characteristicNumber_negInner_eq_toReal_energy_iff`: the equality case.
* `toReal_energy_sub_abs_characteristicNumber_negInner`: the defect.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 1.31.
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 6.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace exteriorPower LinearMap.BilinForm
open scoped ENNReal

namespace TauCeti

namespace CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The identities at a point -/

section Pointwise

variable [Fact (finrank ℝ E = 4)] {o : Orientation ℝ E (Fin 4)} (hkl : 2 + 2 = finrank ℝ E)
  {e : OrthonormalBasis (Fin 4) ℝ E} (he : e.toBasis.orientation = o)
  {T : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} {T' : ⋀[ℝ]^2 E →ₗ[ℝ] S.NormedLieAlgebra}

include he

/-- **The Bogomol'nyi identity for the self-dual part at a point**: `|T|² + ⋆⟨T ∧ T⟩ = 2 |T⁺|²`,
where `-⋆⟨T ∧ T⟩` is the density of the form `-⟨·,·⟩`. -/
theorem half_bilinearHilbertSchmidtEnergy_sub_bilinearWedgePow_negInner
    (hT : ∀ v w, T' (ιMulti ℝ 2 ![v, w]) = T v w) :
    2⁻¹ * T.bilinearHilbertSchmidtEnergy - S.negInner.bilinearWedgePow T e =
      2 * vectorFormInner (innerₗ S.NormedLieAlgebra) 2 (o.vectorFormSelfDualPart hkl T')
        (o.vectorFormSelfDualPart hkl T') := by
  rw [ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_two_mul_vectorFormInner hT,
    bilinearWedgePow_negInner_eq_neg_wedgeDensity hT e,
    Orientation.wedgeDensity_eq_sub hkl he isSymm_innerₗ T',
    o.vectorFormInner_eq_add even_two hkl (innerₗ S.NormedLieAlgebra) T' T']
  ring

/-- **The Bogomol'nyi identity for the anti-self-dual part at a point**:
`|T|² - ⋆⟨T ∧ T⟩ = 2 |T⁻|²`, where `-⋆⟨T ∧ T⟩` is the density of the form `-⟨·,·⟩`. -/
theorem half_bilinearHilbertSchmidtEnergy_add_bilinearWedgePow_negInner
    (hT : ∀ v w, T' (ιMulti ℝ 2 ![v, w]) = T v w) :
    2⁻¹ * T.bilinearHilbertSchmidtEnergy + S.negInner.bilinearWedgePow T e =
      2 * vectorFormInner (innerₗ S.NormedLieAlgebra) 2 (o.vectorFormAntiSelfDualPart hkl T')
        (o.vectorFormAntiSelfDualPart hkl T') := by
  rw [ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_two_mul_vectorFormInner hT,
    bilinearWedgePow_negInner_eq_neg_wedgeDensity hT e,
    Orientation.wedgeDensity_eq_sub hkl he isSymm_innerₗ T',
    o.vectorFormInner_eq_add even_two hkl (innerₗ S.NormedLieAlgebra) T' T']
  ring

end Pointwise

/-! ### The integrated identities -/

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}
  {A : E → E →L[ℝ] S.NormedLieAlgebra} {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

namespace HasCurvatureOn

private theorem integrableOn_density (h : S.HasCurvatureOn Ω A F μ) (hE : S.energy Ω A μ < ∞)
    (e : OrthonormalBasis (Fin 4) ℝ E) :
    IntegrableOn (fun x => S.negInner.bilinearWedgePow (F x) e) Ω μ :=
  h.integrableOn_bilinearWedgePow (k := 2) (by exact_mod_cast h.energy_lt_top_iff.1 hE)
    two_ne_zero e S.negInner

variable [Fact (finrank ℝ E = 4)] {o : Orientation ℝ E (Fin 4)} (hkl : 2 + 2 = finrank ℝ E)
  {e : OrthonormalBasis (Fin 4) ℝ E} (he : e.toBasis.orientation = o)
  {F' : E → ⋀[ℝ]^2 E →ₗ[ℝ] S.NormedLieAlgebra}

include he

/-- The density `|F⁺|²` of a potential of finite energy is integrable. -/
theorem integrableOn_vectorFormInner_vectorFormSelfDualPart (h : S.HasCurvatureOn Ω A F μ)
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (ιMulti ℝ 2 ![v, w]) = F x v w)
    (hE : S.energy Ω A μ < ∞) :
    IntegrableOn (fun x => vectorFormInner (innerₗ S.NormedLieAlgebra) 2
      (o.vectorFormSelfDualPart hkl (F' x)) (o.vectorFormSelfDualPart hkl (F' x))) Ω μ := by
  have hint : Integrable (fun x => 2⁻¹ * (2⁻¹ * (F x).bilinearHilbertSchmidtEnergy -
      S.negInner.bilinearWedgePow (F x) e)) (μ.restrict Ω) :=
    ((h.integrableOn_half_bilinearHilbertSchmidtEnergy hE).sub
      (h.integrableOn_density hE e)).const_mul 2⁻¹
  refine hint.congr (hF'.mono fun x hx => ?_)
  simp only [half_bilinearHilbertSchmidtEnergy_sub_bilinearWedgePow_negInner hkl he hx]
  ring

/-- The density `|F⁻|²` of a potential of finite energy is integrable. -/
theorem integrableOn_vectorFormInner_vectorFormAntiSelfDualPart (h : S.HasCurvatureOn Ω A F μ)
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (ιMulti ℝ 2 ![v, w]) = F x v w)
    (hE : S.energy Ω A μ < ∞) :
    IntegrableOn (fun x => vectorFormInner (innerₗ S.NormedLieAlgebra) 2
      (o.vectorFormAntiSelfDualPart hkl (F' x))
      (o.vectorFormAntiSelfDualPart hkl (F' x))) Ω μ := by
  have hint : Integrable (fun x => 2⁻¹ * (2⁻¹ * (F x).bilinearHilbertSchmidtEnergy +
      S.negInner.bilinearWedgePow (F x) e)) (μ.restrict Ω) :=
    ((h.integrableOn_half_bilinearHilbertSchmidtEnergy hE).add
      (h.integrableOn_density hE e)).const_mul 2⁻¹
  refine hint.congr (hF'.mono fun x hx => ?_)
  simp only [half_bilinearHilbertSchmidtEnergy_add_bilinearWedgePow_negInner hkl he hx]
  ring

/-- **The integrated Bogomol'nyi identity for the self-dual part**: `ℰ - χ = 2 ∫ |F⁺|²`. -/
theorem toReal_energy_sub_characteristicNumber_negInner (h : S.HasCurvatureOn Ω A F μ)
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (ιMulti ℝ 2 ![v, w]) = F x v w)
    (hE : S.energy Ω A μ < ∞) :
    (S.energy Ω A μ).toReal - S.characteristicNumber (k := 2) Ω e S.negInner A μ =
      2 * ∫ x in Ω, vectorFormInner (innerₗ S.NormedLieAlgebra) 2
        (o.vectorFormSelfDualPart hkl (F' x)) (o.vectorFormSelfDualPart hkl (F' x)) ∂μ := by
  rw [h.toReal_energy_eq_integral, h.characteristicNumber_eq,
    ← integral_sub (h.integrableOn_half_bilinearHilbertSchmidtEnergy hE)
      (h.integrableOn_density hE e), ← integral_const_mul]
  exact integral_congr_ae (hF'.mono fun x hx =>
    half_bilinearHilbertSchmidtEnergy_sub_bilinearWedgePow_negInner hkl he hx)

/-- **The integrated Bogomol'nyi identity for the anti-self-dual part**: `ℰ + χ = 2 ∫ |F⁻|²`. -/
theorem toReal_energy_add_characteristicNumber_negInner (h : S.HasCurvatureOn Ω A F μ)
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (ιMulti ℝ 2 ![v, w]) = F x v w)
    (hE : S.energy Ω A μ < ∞) :
    (S.energy Ω A μ).toReal + S.characteristicNumber (k := 2) Ω e S.negInner A μ =
      2 * ∫ x in Ω, vectorFormInner (innerₗ S.NormedLieAlgebra) 2
        (o.vectorFormAntiSelfDualPart hkl (F' x)) (o.vectorFormAntiSelfDualPart hkl (F' x)) ∂μ := by
  rw [h.toReal_energy_eq_integral, h.characteristicNumber_eq,
    ← integral_add (h.integrableOn_half_bilinearHilbertSchmidtEnergy hE)
      (h.integrableOn_density hE e), ← integral_const_mul]
  exact integral_congr_ae (hF'.mono fun x hx =>
    half_bilinearHilbertSchmidtEnergy_add_bilinearWedgePow_negInner hkl he hx)

/-- **The defect in the topological lower bound of the energy**:
`ℰ - |χ| = 2 min (∫ |F⁺|², ∫ |F⁻|²)`. It is positive when both dualities carry energy, even if they
do so on disjoint sets. -/
theorem toReal_energy_sub_abs_characteristicNumber_negInner (h : S.HasCurvatureOn Ω A F μ)
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (ιMulti ℝ 2 ![v, w]) = F x v w)
    (hE : S.energy Ω A μ < ∞) :
    (S.energy Ω A μ).toReal - |S.characteristicNumber (k := 2) Ω e S.negInner A μ| =
      2 * min
        (∫ x in Ω, vectorFormInner (innerₗ S.NormedLieAlgebra) 2
          (o.vectorFormSelfDualPart hkl (F' x)) (o.vectorFormSelfDualPart hkl (F' x)) ∂μ)
        (∫ x in Ω, vectorFormInner (innerₗ S.NormedLieAlgebra) 2
          (o.vectorFormAntiSelfDualPart hkl (F' x))
          (o.vectorFormAntiSelfDualPart hkl (F' x)) ∂μ) := by
  have hP := h.toReal_energy_sub_characteristicNumber_negInner hkl he hF' hE
  have hM := h.toReal_energy_add_characteristicNumber_negInner hkl he hF' hE
  rcases le_total 0 (S.characteristicNumber (k := 2) Ω e S.negInner A μ) with hχ | hχ
  · rw [abs_of_nonneg hχ, min_eq_left (by linarith), hP]
  · rw [abs_of_nonpos hχ, min_eq_right (by linarith), sub_neg_eq_add, hM]

/-- `ℰ = χ` exactly when the curvature is anti-self-dual almost everywhere. -/
theorem characteristicNumber_negInner_eq_toReal_energy_iff (h : S.HasCurvatureOn Ω A F μ)
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (ιMulti ℝ 2 ![v, w]) = F x v w)
    (hE : S.energy Ω A μ < ∞) :
    S.characteristicNumber (k := 2) Ω e S.negInner A μ = (S.energy Ω A μ).toReal ↔
      ∀ᵐ x ∂μ.restrict Ω, o.vectorFormSelfDualPart hkl (F' x) = 0 := by
  have hP := h.toReal_energy_sub_characteristicNumber_negInner hkl he hF' hE
  have hnonneg (x : E) : 0 ≤ vectorFormInner (innerₗ S.NormedLieAlgebra) 2
      (o.vectorFormSelfDualPart hkl (F' x)) (o.vectorFormSelfDualPart hkl (F' x)) :=
    (isNonneg_vectorFormInner ⟨fun _ => real_inner_self_nonneg⟩).nonneg _
  have hiff := integral_eq_zero_iff_of_nonneg_ae (.of_forall hnonneg)
    (h.integrableOn_vectorFormInner_vectorFormSelfDualPart hkl he hF' hE)
  refine Iff.trans ⟨fun hχ => ?_, fun h0 => ?_⟩ (hiff.trans ?_)
  · linarith
  · linarith
  · exact Filter.eventually_congr (.of_forall fun x =>
      vectorFormInner_self_eq_zero posDef_toQuadraticMap_innerₗ)

/-- `ℰ = -χ` exactly when the curvature is self-dual almost everywhere. -/
theorem characteristicNumber_negInner_eq_neg_toReal_energy_iff (h : S.HasCurvatureOn Ω A F μ)
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (ιMulti ℝ 2 ![v, w]) = F x v w)
    (hE : S.energy Ω A μ < ∞) :
    S.characteristicNumber (k := 2) Ω e S.negInner A μ = -(S.energy Ω A μ).toReal ↔
      ∀ᵐ x ∂μ.restrict Ω, o.vectorFormAntiSelfDualPart hkl (F' x) = 0 := by
  have hM := h.toReal_energy_add_characteristicNumber_negInner hkl he hF' hE
  have hnonneg (x : E) : 0 ≤ vectorFormInner (innerₗ S.NormedLieAlgebra) 2
      (o.vectorFormAntiSelfDualPart hkl (F' x)) (o.vectorFormAntiSelfDualPart hkl (F' x)) :=
    (isNonneg_vectorFormInner ⟨fun _ => real_inner_self_nonneg⟩).nonneg _
  have hiff := integral_eq_zero_iff_of_nonneg_ae (.of_forall hnonneg)
    (h.integrableOn_vectorFormInner_vectorFormAntiSelfDualPart hkl he hF' hE)
  refine Iff.trans ⟨fun hχ => ?_, fun h0 => ?_⟩ (hiff.trans ?_)
  · linarith
  · linarith
  · exact Filter.eventually_congr (.of_forall fun x =>
      vectorFormInner_self_eq_zero posDef_toQuadraticMap_innerₗ)

/-- **The equality case of the topological lower bound of the energy**: `|χ| = ℰ` exactly when
`F⁺ = 0` almost everywhere or `F⁻ = 0` almost everywhere. -/
theorem abs_characteristicNumber_negInner_eq_toReal_energy_iff (h : S.HasCurvatureOn Ω A F μ)
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (ιMulti ℝ 2 ![v, w]) = F x v w)
    (hE : S.energy Ω A μ < ∞) :
    |S.characteristicNumber (k := 2) Ω e S.negInner A μ| = (S.energy Ω A μ).toReal ↔
      (∀ᵐ x ∂μ.restrict Ω, o.vectorFormSelfDualPart hkl (F' x) = 0) ∨
        ∀ᵐ x ∂μ.restrict Ω, o.vectorFormAntiSelfDualPart hkl (F' x) = 0 := by
  rw [abs_eq ENNReal.toReal_nonneg,
    h.characteristicNumber_negInner_eq_toReal_energy_iff hkl he hF' hE,
    h.characteristicNumber_negInner_eq_neg_toReal_energy_iff hkl he hF' hE]

end HasCurvatureOn

end CompactMatrixStructureGroup

end TauCeti
