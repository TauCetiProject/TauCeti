/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Mass integrals of preimages of boxes under a product decomposition

Let `e : G ≃* ∏ᵢ Hᵢ` be a measurable embedding of groups, `μ` a measure on `G` whose image under
`e` is `t` times the product of measures `νᵢ`, and `f = ∏ᵢ gᵢ ∘ eᵢ`. For sets `Yᵢ ⊆ Hᵢ` and
`Z = e⁻¹(∏ᵢ Yᵢ)`, the mass integral `∫ |∫_Z f(y x y⁻¹) dμ(y)|² dμ(x)` is `|t|² t` times the
product of the mass integrals of the `Yᵢ`, and `μ(Z) = t ∏ᵢ νᵢ(Yᵢ)`.

## Main results

* `TauCeti.setIntegral_preimage_pi_conj_eq`: the inner integral over `Z` is `t` times the product
  of the inner integrals over the `Yᵢ`.
* `TauCeti.measure_preimage_pi_eq`: the measure of `Z`.
* `TauCeti.lintegral_preimage_pi_conj_eq`: the mass integral over `Z`.
* `TauCeti.lintegral_preimage_pi_mul_le`: comparisons `ϰ(Yᵢ) νᵢ(Wᵢ) cᵢ ≤ ϰ(Wᵢ) νᵢ(Yᵢ)` of mass
  integral times measure multiply over `i`.

## Provenance

Generic form of `IsFillingData.setIntegral_comap_toFibers`,
`IsFillingData.exists_massIntegral_pi_eq`
and `IsFillingData.massIntegral_pi_mul_le` in `src/New/Spanning/Frames/FixedLines.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
`e` is the decomposition of a unitary group along fibres of places and the `Yᵢ` are subgroups.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

section Measure

variable {G : Type*} [MeasurableSpace G] {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, MeasurableSpace (H i)] {μ : Measure G} {ν : ∀ i, Measure (H i)} [∀ i, SigmaFinite (ν i)]
  {t : ℝ≥0∞}

/-- **Volume of a product.** For a measurable embedding `e : G → ∏ᵢ Hᵢ` with
`μ.map e = t • Measure.pi ν`, `μ(e⁻¹(∏ Yᵢ)) = t ∏ᵢ νᵢ(Yᵢ)`. -/
theorem measure_preimage_pi_eq {e : G → ∀ i, H i} (he : MeasurableEmbedding e)
    (ht : μ.map e = t • Measure.pi ν) (Y : ∀ i, Set (H i)) :
    μ (e ⁻¹' Set.univ.pi Y) = t * ∏ i, ν i (Y i) := by
  rw [← he.map_apply, ht, smul_apply, Measure.pi_pi, smul_eq_mul]

end Measure

variable {G : Type*} [Group G] [MeasurableSpace G] {ι : Type*} [Fintype ι]
  {H : ι → Type*} [∀ i, Group (H i)] [∀ i, MeasurableSpace (H i)]
  {e : G ≃* ∀ i, H i} {μ : Measure G} {ν : ∀ i, Measure (H i)} [∀ i, SigmaFinite (ν i)]
  {t : ℝ≥0∞} {f : G → ℂ} {g : ∀ i, H i → ℂ}

/-- The inner integral of a product:
`∫_{e⁻¹(∏ Yᵢ)} f(y x y⁻¹) dμ(y) = t ∏ᵢ ∫_{Yᵢ} gᵢ(y xᵢ y⁻¹) dνᵢ(y)`,
where `xᵢ` is the `i`-th component of `e x`. -/
theorem setIntegral_preimage_pi_conj_eq (he : MeasurableEmbedding e)
    (ht : μ.map e = t • Measure.pi ν) (hf : ∀ x, f x = ∏ i, g i (e x i))
    (Y : ∀ i, Set (H i)) (x : G) :
    ∫ y in e ⁻¹' Set.univ.pi Y, f (y * x * y⁻¹) ∂μ =
      t.toReal • ∏ i, ∫ y in Y i, g i (y * e x i * y⁻¹) ∂ν i := by
  let Φ : (∀ i, H i) → ℂ := fun z ↦ ∏ i, g i (z i * e x i * (z i)⁻¹)
  have h_conj (y : G) : f (y * x * y⁻¹) = Φ (e y) := by
    simp only [Φ, hf, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
  have h1 : ∫ y in e ⁻¹' Set.univ.pi Y, f (y * x * y⁻¹) ∂μ =
      ∫ z in Set.univ.pi Y, Φ z ∂(μ.map e) := by
    rw [he.setIntegral_map]
    congr 1
    funext y
    exact h_conj y
  rw [h1, ht, Measure.restrict_smul, integral_smul_measure, Measure.restrict_pi_pi]
  congr 1
  exact integral_fintype_prod_eq_prod (fun i w ↦ g i (w * e x i * w⁻¹))

/-- **Mass integral of a product.** With `Z = e⁻¹(∏ Yᵢ)`, the mass integral of `Z` is `|t|² t`
times the product of the mass integrals of the `Yᵢ`. -/
theorem lintegral_preimage_pi_conj_eq (he : MeasurableEmbedding e)
    (ht : μ.map e = t • Measure.pi ν) (hf : ∀ x, f x = ∏ i, g i (e x i))
    (Y : ∀ i, Set (H i))
    (h_meas : ∀ i, AEMeasurable (fun z ↦ ‖∫ y in Y i, g i (y * z * y⁻¹) ∂ν i‖ₑ ^ 2) (ν i)) :
    ∫⁻ x, ‖∫ y in e ⁻¹' Set.univ.pi Y, f (y * x * y⁻¹) ∂μ‖ₑ ^ 2 ∂μ =
      ‖t.toReal‖ₑ ^ 2 * t * ∏ i, ∫⁻ z, ‖∫ y in Y i, g i (y * z * y⁻¹) ∂ν i‖ₑ ^ 2 ∂ν i := by
  have h_pt (x : G) : ‖∫ y in e ⁻¹' Set.univ.pi Y, f (y * x * y⁻¹) ∂μ‖ₑ ^ 2 =
      ‖t.toReal‖ₑ ^ 2 * ∏ i, ‖∫ y in Y i, g i (y * e x i * y⁻¹) ∂ν i‖ₑ ^ 2 := by
    rw [setIntegral_preimage_pi_conj_eq he ht hf Y, eNorm_smul, mul_pow, Finset.prod_pow]
    congr 2
    simp only [eNorm_eq_nnNorm, nnNorm_prod, ENNReal.ofNNReal_finsetProd]
  simp_rw [h_pt]
  rw [lintegral_const_mul' _ _ (by simp)]
  have h_map : ∫⁻ x, ∏ i, ‖∫ y in Y i, g i (y * e x i * y⁻¹) ∂ν i‖ₑ ^ 2 ∂μ =
      ∫⁻ z, ∏ i, ‖∫ y in Y i, g i (y * z i * y⁻¹) ∂ν i‖ₑ ^ 2 ∂(μ.map e) :=
    (he.lintegral_map
      (fun z : ∀ i, H i ↦ ∏ i, ‖∫ y in Y i, g i (y * z i * y⁻¹) ∂ν i‖ₑ ^ 2)).symm
  rw [h_map, ht, lintegral_smul_measure, lintegral_fintype_prod_eq_prod₀ ν h_meas, smul_eq_mul,
    mul_assoc]

/-- **Comparisons multiply.** If on each factor `ϰ(Yᵢ) νᵢ(Wᵢ) cᵢ ≤ ϰ(Wᵢ) νᵢ(Yᵢ)` for the mass
integral `ϰ`, then the same holds for `e⁻¹(∏ Yᵢ)`, `e⁻¹(∏ Wᵢ)` and `∏ cᵢ`. -/
theorem lintegral_preimage_pi_mul_le (he : MeasurableEmbedding e)
    (ht : μ.map e = t • Measure.pi ν) (hf : ∀ x, f x = ∏ i, g i (e x i))
    {Y W : ∀ i, Set (H i)} {c : ι → ℝ≥0∞}
    (hY : ∀ i, AEMeasurable (fun z ↦ ‖∫ y in Y i, g i (y * z * y⁻¹) ∂ν i‖ₑ ^ 2) (ν i))
    (hW : ∀ i, AEMeasurable (fun z ↦ ‖∫ y in W i, g i (y * z * y⁻¹) ∂ν i‖ₑ ^ 2) (ν i))
    (h_le : ∀ i, (∫⁻ z, ‖∫ y in Y i, g i (y * z * y⁻¹) ∂ν i‖ₑ ^ 2 ∂ν i) * ν i (W i) * c i ≤
      (∫⁻ z, ‖∫ y in W i, g i (y * z * y⁻¹) ∂ν i‖ₑ ^ 2 ∂ν i) * ν i (Y i)) :
    (∫⁻ x, ‖∫ y in e ⁻¹' Set.univ.pi Y, f (y * x * y⁻¹) ∂μ‖ₑ ^ 2 ∂μ) *
        μ (e ⁻¹' Set.univ.pi W) * ∏ i, c i ≤
      (∫⁻ x, ‖∫ y in e ⁻¹' Set.univ.pi W, f (y * x * y⁻¹) ∂μ‖ₑ ^ 2 ∂μ) *
        μ (e ⁻¹' Set.univ.pi Y) := by
  rw [lintegral_preimage_pi_conj_eq he ht hf Y hY, lintegral_preimage_pi_conj_eq he ht hf W hW,
    measure_preimage_pi_eq he ht Y, measure_preimage_pi_eq he ht W]
  calc _ = ‖t.toReal‖ₑ ^ 2 * t * t * ∏ i,
        (∫⁻ z, ‖∫ y in Y i, g i (y * z * y⁻¹) ∂ν i‖ₑ ^ 2 ∂ν i) * ν i (W i) * c i := by
        simp only [prod_mul_distrib]
        ring
    _ ≤ ‖t.toReal‖ₑ ^ 2 * t * t * ∏ i,
        (∫⁻ z, ‖∫ y in W i, g i (y * z * y⁻¹) ∂ν i‖ₑ ^ 2 ∂ν i) * ν i (Y i) := by
        gcongr ‖t.toReal‖ₑ ^ 2 * t * t * ?_
        exact Finset.prod_le_prod fun i _ ↦ h_le i
    _ = _ := by
        simp only [prod_mul_distrib]
        ring

end TauCeti
