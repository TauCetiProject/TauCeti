/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance

/-!
# Ordinary importance sampling

The proposal sees the absolutely continuous part of the target measure. The expectation of a
weighted observable therefore misses exactly its integral on the singular part. The sample
average is unbiased whenever the proposal dominates the target weighted by the norm of the
observable; absolute continuity of the entire target is unnecessary.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 9, Theorem 9.1.
-/

public section

open MeasureTheory Measure
open scoped ENNReal Function

namespace ProbabilityTheory

variable {α Ω E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordinary importance sampling averages the observable with real Radon–Nikodym weights. -/
noncomputable def isEstimator (p q : Measure α) (f : α → E) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (p.rnDeriv q (X i ω)).toReal • f (X i ω)

/-- The formula for the importance sampling estimate, including the empty sample. -/
theorem isEstimator_def (p q : Measure α) (f : α → E) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    isEstimator p q f X n ω =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (p.rnDeriv q (X i ω)).toReal • f (X i ω) := by
  rw [isEstimator]

/-- The expected weighted observable misses precisely the integral over the singular part. -/
theorem integral_rnDeriv_smul_eq_sub_integral_singularPart {p q : Measure α}
    [SigmaFinite p] [p.HaveLebesgueDecomposition q] {f : α → E} (hf : Integrable f p) :
    ∫ x, (p.rnDeriv q x).toReal • f x ∂q = (∫ x, f x ∂p) - ∫ x, f x ∂p.singularPart q := by
  rw [← integral_withDensity_eq_integral_toReal_smul (measurable_rnDeriv p q) (rnDeriv_lt_top p q)]
  apply eq_sub_of_add_eq
  rw [← integral_add_measure (hf.mono_measure (withDensity_rnDeriv_le p q))
    (hf.mono_measure (singularPart_le p q)), rnDeriv_add_singularPart]

omit [NormedSpace ℝ E] in
private theorem ae_zero_singularPart_of_support {p q : Measure α}
    [p.HaveLebesgueDecomposition q]
    {f : α → E} (hf : AEStronglyMeasurable f p) (hs : p.withDensity (fun x ↦ ‖f x‖ₑ) ≪ q) :
    f =ᵐ[p.singularPart q] 0 := by
  let d := fun x ↦ ‖f x‖ₑ
  have hle : (p.singularPart q).withDensity d ≤ p.withDensity d := by
    conv_rhs => rw [← rnDeriv_add_singularPart p q, withDensity_add_measure]
    exact fun _ ↦ le_add_self
  have hz := eq_zero_of_absolutelyContinuous_of_mutuallySingular (hle.absolutelyContinuous.trans hs)
    (mutuallySingular_singularPart p q).withDensity
  have hm := (hf.mono_measure (singularPart_le p q)).eNorm
  filter_upwards [(withDensity_eq_zero_iff hm).1 hz] with x hx
  simpa [d] using hx

/-- A nonempty importance sample is unbiased if the proposal dominates the norm-weighted target.
The samples only need the specified marginal law. -/
theorem integral_isEstimator [MeasurableSpace Ω] {p q : Measure α} [SigmaFinite p]
    [p.HaveLebesgueDecomposition q] {f : α → E} (hf : Integrable f p)
    (hs : p.withDensity (fun x ↦ ‖f x‖ₑ) ≪ q)
    {P : Measure Ω} {X : ℕ → Ω → α} {n : ℕ} (hn : n ≠ 0)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) :
    ∫ ω, isEstimator p q f X n ω ∂P = ∫ x, f x ∂p := by
  let g := fun x ↦ (p.rnDeriv q x).toReal • f x
  have hg : Integrable g q := (integrable_withDensity_iff_integrable_smul'
    (measurable_rnDeriv p q) (rnDeriv_lt_top p q)).1 (hf.mono_measure (withDensity_rnDeriv_le p q))
  have hmean : ∫ x, g x ∂q = ∫ x, f x ∂p := by
    rw [show (∫ x, g x ∂q) = _ from integral_rnDeriv_smul_eq_sub_integral_singularPart hf,
      integral_congr_ae (ae_zero_singularPart_of_support hf.aestronglyMeasurable hs)]
    simp
  have hex (i : ℕ) (hi : i ∈ Finset.range n) : ∫ ω, g (X i ω) ∂P = ∫ x, f x ∂p :=
    ((hX i hi).integral_comp hg.aestronglyMeasurable).trans hmean
  change (∫ ω, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) ∂P) = _
  rw [integral_smul, integral_finsetSum (f := fun i ω ↦ g (X i ω)) _ (fun i hi ↦
    (hX i hi).integrable_comp hg), Finset.sum_congr rfl hex]
  simp only [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0), one_smul]

private theorem integral_weighted_of_ae_zero_singular {p q : Measure α}
    [SigmaFinite p] [p.HaveLebesgueDecomposition q] {f : α → ℝ} (hz : f =ᵐ[p.singularPart q] 0)
    (hg : Integrable (fun x ↦ (p.rnDeriv q x).toReal * f x) q) :
    (∫ x, (p.rnDeriv q x).toReal * f x ∂q) = ∫ x, f x ∂p := by
  have ha := (integrable_withDensity_iff_integrable_smul'
    (measurable_rnDeriv p q) (rnDeriv_lt_top p q)).2 hg
  have hb : Integrable f (p.singularPart q) := (integrable_zero _ _ _).congr hz.symm
  have hf : Integrable f p := by
    conv_rhs => rw [← rnDeriv_add_singularPart p q]
    exact ha.add_measure hb
  change (∫ x, (p.rnDeriv q x).toReal • f x ∂q) = _
  rw [integral_rnDeriv_smul_eq_sub_integral_singularPart hf, integral_congr_ae hz]
  simp

/-- Under pairwise independent sampling, the variance is the difference of the target weighted
second moment and the squared target integral, divided by the sample size. At sample size zero
both sides vanish. The target need only be dominated on the support of the observable. -/
theorem variance_isEstimator [MeasurableSpace Ω] {p q : Measure α} [SigmaFinite p]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α} (n : ℕ)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P)
    (hind : Set.Pairwise (↑(Finset.range n) : Set ℕ) ((· ⟂ᵢ[P] ·) on X))
    {f : α → ℝ} (hf : AEStronglyMeasurable f p)
    (hs : p.withDensity (fun x ↦ ‖f x‖ₑ) ≪ q)
    (h₂ : MemLp (fun x ↦ (p.rnDeriv q x).toReal * f x) 2 q) :
    variance (isEstimator p q f X n) P =
      ((∫ x, (p.rnDeriv q x).toReal * f x ^ 2 ∂p) - (∫ x, f x ∂p) ^ 2) / n := by
  by_cases hn : n = 0
  · subst n
    have he : isEstimator p q f X 0 = 0 := by ext ω; simp [isEstimator]
    simp [he, variance_zero]
  have : IsProbabilityMeasure q :=
    (hX 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))).isProbabilityMeasure_iff.1 inferInstance
  let w := fun x ↦ (p.rnDeriv q x).toReal
  let g := fun x ↦ w x * f x
  have hz := ae_zero_singularPart_of_support hf hs
  have hm := integral_weighted_of_ae_zero_singular hz (h₂.integrable (by norm_num))
  have hsquare : (∫ x, (g x) ^ 2 ∂q) = ∫ x, w x * f x ^ 2 ∂p := by
    have e (x) : g x ^ 2 = w x * (w x * f x ^ 2) := by dsimp [g]; ring
    simp_rw [e]
    apply integral_weighted_of_ae_zero_singular
    · filter_upwards [hz] with x hx
      simp [show f x = 0 from hx]
    · change Integrable (fun x ↦ w x * (w x * f x ^ 2)) q
      simp_rw [← e]
      exact h₂.integrable_sq
  have hv : variance g q = (∫ x, w x * f x ^ 2 ∂p) - (∫ x, f x ∂p) ^ 2 := by
    rw [variance_eq_sub h₂, ← hsquare, ← hm]
    rfl
  have hgm (i : ℕ) (hi : i ∈ Finset.range n) : AEMeasurable g (P.map (X i)) := by
    rw [(hX i hi).map_eq]
    exact h₂.aemeasurable
  have hvX (i) (hi : i ∈ Finset.range n) : variance (g ∘ X i) P = variance g q := by
    rw [← variance_map (hgm i hi) (hX i hi).aemeasurable, (hX i hi).map_eq]
  have hev : isEstimator p q f X n = fun ω ↦ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g ∘ X i) ω := by
    funext ω
    simp [isEstimator_def, g, w]
  rw [hev, variance_const_mul, IndepFun.variance_sum (X := fun i ↦ g ∘ X i)
    (fun i hi ↦ (hX i hi).memLp_comp h₂)
    (fun i hi j hj hij ↦ (hind hi hj hij).comp₀ (hX i hi).aemeasurable (hX j hj).aemeasurable
      (hgm i hi) (hgm j hj)), Finset.sum_congr rfl hvX]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hv, div_eq_mul_inv]
  field_simp
  rfl

end ProbabilityTheory
