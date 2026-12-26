/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.LpSeminorm.Reflection
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Real and circular Gaussian sums

In a complex normed space, the moment norms of sums with independent real standard Gaussian
coefficients and independent standard circular Gaussian coefficients differ by at most a
factor `√2`, for every exponent at least one. No completeness assumption is needed.

The circular coefficients have second absolute moment one: they are `(g + i h) / √2`
for independent real standard Gaussians `g` and `h`. The product representation is supplied by
`TauCeti.Probability.properComplexGaussianMeasure_zero_one_eq_map_pi_gaussianReal`, and
`TauCeti.eLpNorm_complexGaussianSum_eq_inv_sqrt_two_mul` (equivalently
`TauCeti.sqrt_two_mul_eLpNorm_complexGaussianSum_eq`) expresses circular moment norms in these
real coordinates. The two bounds allow moment estimates
for one Gaussian randomization to be transported to the other.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Real coordinates of circular Gaussian sums.** The moment norm of a sum with independent
standard circular Gaussian coefficients is `1 / √2` times the moment norm of
`∑ gᵢ xᵢ + i ∑ hᵢ xᵢ`, where `g` and `h` are independent vectors of independent real standard
Gaussian coordinates. -/
theorem eLpNorm_complexGaussianSum_eq_inv_sqrt_two_mul (x : ι → E) (p : ℝ≥0∞) :
    eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) =
      ENNReal.ofReal ((Real.sqrt 2)⁻¹) *
        eLpNorm (fun z : (ι → ℝ) × (ι → ℝ) ↦
          (∑ i, z.1 i • x i) + Complex.I • ∑ i, z.2 i • x i) p
          ((Measure.pi fun _ ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  classical
  have hm : StronglyMeasurable (fun z : ι → ℂ ↦ ∑ i, z i • x i) := by fun_prop
  rw [← Probability.properComplexGaussianMeasure_zero_one_eq_pi,
    Probability.properComplexGaussianMeasure_zero_one_eq_map_pi_gaussianReal,
    eLpNorm_map_measure hm.aestronglyMeasurable (by fun_prop)]
  have hpair : Measurable (fun z : ι ⊕ ι → ℝ ↦ fun i ↦
      (Real.sqrt 2)⁻¹ • ((z (.inl i) : ℂ) + z (.inr i) * Complex.I)) := by fun_prop
  have hr := hm.comp_measurable hpair
  have he := eLpNorm_comp_measurePreserving hr.aestronglyMeasurable
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ ι ↦ gaussianReal 0 1))
    (p := p)
  rw [← he]
  have hsum : (((fun z : ι → ℂ ↦ ∑ i, z i • x i) ∘
      (fun z : ι ⊕ ι → ℝ ↦ fun i ↦
        (Real.sqrt 2)⁻¹ • ((z (.inl i) : ℂ) + z (.inr i) * Complex.I))) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ ℝ)).symm) =
      (Real.sqrt 2)⁻¹ • (fun z : (ι → ℝ) × (ι → ℝ) ↦
        (∑ i, z.1 i • x i) + Complex.I • ∑ i, z.2 i • x i) := by
    ext z
    -- Evaluate the concatenation equivalence before normalizing the scalar actions.
    simp only [Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.sumPiEquivProdPi_symm_apply, Pi.smul_apply]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [Finset.smul_sum, smul_eq_mul, smul_smul, mul_add, add_smul, smul_add,
      Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    simp [mul_comm, mul_left_comm]
  rw [hsum, eLpNorm_const_smul', ← ofReal_norm]
  simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]

/-- **Real coordinates of circular Gaussian sums, normalized.** `√2` times the moment norm of a
sum with independent standard circular Gaussian coefficients is the moment norm of
`∑ gᵢ xᵢ + i ∑ hᵢ xᵢ`, where `g` and `h` are independent vectors of independent real standard
Gaussian coordinates. -/
theorem sqrt_two_mul_eLpNorm_complexGaussianSum_eq (x : ι → E) (p : ℝ≥0∞) :
    ENNReal.ofReal (Real.sqrt 2) *
        eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) p
          (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) =
      eLpNorm (fun z : (ι → ℝ) × (ι → ℝ) ↦
          (∑ i, z.1 i • x i) + Complex.I • ∑ i, z.2 i • x i) p
        ((Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  rw [eLpNorm_complexGaussianSum_eq_inv_sqrt_two_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0),
    ENNReal.ofReal_one, one_mul]

/-- Circular Gaussian sums are dominated by real Gaussian sums with factor `√2`,
for every exponent at least one, in an arbitrary complex normed space. -/
theorem eLpNorm_complexGaussianSum_le_sqrt_two_mul (x : ι → E) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        eLpNorm (fun g : ι → ℝ ↦ ∑ i, g i • x i) p
          (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  classical
  let γ : Measure (ι → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let S : (ι → ℝ) → E := fun g ↦ ∑ i, g i • x i
  have hS : AEStronglyMeasurable S γ :=
    StronglyMeasurable.aestronglyMeasurable (by fun_prop)
  have hf := eLpNorm_comp_measurePreserving hS (measurePreserving_fst (ν := γ)) (p := p)
  have hs := eLpNorm_comp_measurePreserving hS (measurePreserving_snd (μ := γ)) (p := p)
  have hI : eLpNorm (Complex.I • (S ∘ Prod.snd)) p (γ.prod γ) = eLpNorm S p γ := by
    rw [eLpNorm_const_smul', ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul, hs]
  have hconstant : ENNReal.ofReal ((Real.sqrt 2)⁻¹) * 2 = ENNReal.ofReal (Real.sqrt 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp
    nlinarith [Real.sqrt_nonneg 2]
  rw [eLpNorm_complexGaussianSum_eq_inv_sqrt_two_mul]
  calc
    _ ≤ ENNReal.ofReal ((Real.sqrt 2)⁻¹) *
        (eLpNorm (S ∘ Prod.fst) p (γ.prod γ) +
          eLpNorm (Complex.I • (S ∘ Prod.snd)) p (γ.prod γ)) := by
      gcongr
      exact eLpNorm_add_le hp
    _ = _ := by rw [hf, hI, ← two_mul, ← mul_assoc, hconstant]

/-- Real Gaussian sums are dominated by circular Gaussian sums with factor `√2`,
for every exponent at least one, in an arbitrary complex normed space. -/
theorem eLpNorm_realGaussianSum_le_sqrt_two_mul (x : ι → E) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun g : ι → ℝ ↦ ∑ i, g i • x i) p
        (Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) p
          (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) := by
  classical
  let γ : Measure (ι → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let S : (ι → ℝ) → E := fun g ↦ ∑ i, g i • x i
  have hS : StronglyMeasurable S := by fun_prop
  have hneg : MeasurePreserving (fun g : ι → ℝ ↦ -g) γ γ :=
    measurePreserving_pi _ _ (fun _ ↦ Measure.measurePreserving_neg (gaussianReal 0 1))
  have hle : eLpNorm S p γ ≤
      eLpNorm (fun z : (ι → ℝ) × (ι → ℝ) ↦ S z.1 + Complex.I • S z.2) p (γ.prod γ) := by
    rw [← eLpNorm_comp_measurePreserving hS.aestronglyMeasurable
      (measurePreserving_fst (ν := γ))]
    exact eLpNorm_le_eLpNorm_add_of_measurePreserving hp
      ((MeasurePreserving.id γ).prod hneg) (.of_forall fun _ ↦ rfl)
      (.of_forall fun z ↦ by simp [S, Finset.sum_neg_distrib])
  rw [sqrt_two_mul_eLpNorm_complexGaussianSum_eq]
  exact hle

end TauCeti
