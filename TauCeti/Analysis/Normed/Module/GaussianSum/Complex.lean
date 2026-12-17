/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Algebra.Module.Basic

/-!
# Real and circular Gaussian sums

In a complex normed space, the moment norms of sums with independent real standard Gaussian
coefficients and independent standard circular Gaussian coefficients differ by at most a
factor `√2`, for every exponent at least one. No completeness assumption is needed.

The circular coefficients have second absolute moment one: they are `(g + i h) / √2`
for independent real standard Gaussians `g` and `h`. The product representation is supplied by
`TauCeti.Probability.properComplexGaussianMeasure_zero_one_eq_map_pi_gaussianReal`.
The two bounds allow moment estimates
for one Gaussian randomization to be transported to the other.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem complexGaussian_eLpNorm_eq (x : ι → E) (p : ℝ≥0∞) :
    eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) =
      ENNReal.ofReal ((Real.sqrt 2)⁻¹) *
        eLpNorm (fun z : (ι → ℝ) × (ι → ℝ) ↦
          (∑ i, z.1 i • x i) + Complex.I • ∑ i, z.2 i • x i) p
          ((Measure.pi fun _ ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  classical
  have hm : StronglyMeasurable (fun z : ι → ℂ ↦ ∑ i, z i • x i) := by
    simpa only [Finset.sum_fn] using
      Finset.stronglyMeasurable_sum Finset.univ (fun i _ ↦
        (measurable_pi_apply i).stronglyMeasurable.smul_const (x i))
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
      Equiv.sumPiEquivProdPi, Equiv.coe_fn_symm_mk, Pi.smul_apply]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [Finset.smul_sum, smul_eq_mul, smul_smul, mul_add, add_smul, smul_add,
      Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    simp [mul_comm, mul_left_comm]
  rw [hsum, eLpNorm_const_smul, ← ofReal_norm]
  simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]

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
  have hS : AEStronglyMeasurable S γ := by
    simpa only [Finset.sum_fn] using
      Finset.aestronglyMeasurable_sum Finset.univ (fun i _ ↦
        (measurable_pi_apply i).aestronglyMeasurable.smul_const (x i))
  have hf := eLpNorm_comp_measurePreserving hS (measurePreserving_fst (ν := γ)) (p := p)
  have hs := eLpNorm_comp_measurePreserving hS (measurePreserving_snd (μ := γ)) (p := p)
  have hI : eLpNorm (Complex.I • (S ∘ Prod.snd)) p (γ.prod γ) = eLpNorm S p γ := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul, hs]
  have hconstant : ENNReal.ofReal ((Real.sqrt 2)⁻¹) * 2 = ENNReal.ofReal (Real.sqrt 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp
    nlinarith [Real.sqrt_nonneg 2]
  rw [complexGaussian_eLpNorm_eq]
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
  let T : (ι → ℝ) × (ι → ℝ) → E := fun z ↦ S z.1 + Complex.I • S z.2
  have hS : StronglyMeasurable S := by
    simpa only [Finset.sum_fn] using
      Finset.stronglyMeasurable_sum Finset.univ (fun i _ ↦
        (measurable_pi_apply i).stronglyMeasurable.smul_const (x i))
  have hT : AEStronglyMeasurable T (γ.prod γ) :=
    ((hS.comp_measurable measurable_fst).add
      ((hS.comp_measurable measurable_snd).const_smul Complex.I)).aestronglyMeasurable
  have hscalar : MeasurePreserving (fun t : ℝ ↦ -t) (gaussianReal 0 1)
      (gaussianReal 0 1) :=
    ⟨measurable_neg, by simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))⟩
  have hneg : MeasurePreserving (fun g : ι → ℝ ↦ -g) γ γ :=
    measurePreserving_pi _ _ (fun _ ↦ hscalar)
  have hreflect := eLpNorm_comp_measurePreserving hT
    ((MeasurePreserving.id γ).prod hneg) (p := p)
  have hsum : (S ∘ Prod.fst : (ι → ℝ) × (ι → ℝ) → E) =
      (2⁻¹ : ℝ) • (T + T ∘ Prod.map id (fun g : ι → ℝ ↦ -g)) := by
    ext z
    simpa [T, S, Finset.sum_neg_distrib, smul_add, sub_eq_add_neg] using
      (inv_two_smul_add_add_inv_two_smul_sub (R := ℝ)
        (S z.1) (Complex.I • S z.2)).symm
  have hle : eLpNorm S p γ ≤ eLpNorm T p (γ.prod γ) := by
    rw [← eLpNorm_comp_measurePreserving hS.aestronglyMeasurable
      (measurePreserving_fst (ν := γ)), hsum, eLpNorm_const_smul]
    calc
      _ ≤ ‖(2⁻¹ : ℝ)‖ₑ * (eLpNorm T p (γ.prod γ) +
          eLpNorm (T ∘ Prod.map id (fun g : ι → ℝ ↦ -g)) p (γ.prod γ)) := by
        gcongr
        exact eLpNorm_add_le hp
      _ = _ := by
        rw [hreflect, ← two_mul, ← mul_assoc, ← ofReal_norm, Real.norm_eq_abs,
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
        norm_num
  rw [complexGaussian_eLpNorm_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), ENNReal.ofReal_one, one_mul]
  exact hle

end TauCeti
