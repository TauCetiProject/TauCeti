/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance

/-!
# Ordinary importance sampling

The proposal sees the absolutely continuous part of the target measure. The expectation of a
weighted observable therefore misses exactly its integral on the singular part. The sample
average is unbiased whenever the proposal dominates the target weighted by the norm of the
observable. Under this domination condition, for pairwise independent proposal draws and a
square-integrable weighted observable, the variance is `(∫ w f² dp − (∫ f dp)²) / n`.
Both vanish at size zero.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 9, Theorem 9.1.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Function

namespace TauCeti.Probability

variable {α Ω E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The importance weight is the real density of the target relative to the proposal. -/
noncomputable def isWeight (p q : Measure α) (x : α) : ℝ := (p.rnDeriv q x).toReal

/-- The weight evaluated at an observation is the real Radon–Nikodym derivative. -/
theorem isWeight_def (p q : Measure α) (x : α) : isWeight p q x = (p.rnDeriv q x).toReal := by
  rfl

/-- Importance weights are nonnegative. -/
theorem isWeight_nonneg (p q : Measure α) (x : α) : 0 ≤ isWeight p q x := ENNReal.toReal_nonneg

/-- The target integral minus its singular contribution is the expected weighted observation. -/
theorem integral_mul_isWeight (p q : Measure α) [SigmaFinite p] [p.HaveLebesgueDecomposition q]
    {f : α → ℝ} (hf : Integrable f p) :
    ∫ x, f x * isWeight p q x ∂q = (∫ x, f x ∂p) - ∫ x, f x ∂p.singularPart q := by
  simpa only [isWeight_def, mul_comm, smul_eq_mul] using
    (integral_rnDeriv_smul_eq_sub_integral_singularPart (q := q) hf)

/-- An integrable target observable gives an integrable weighted proposal observable. -/
theorem integrable_isWeight_smul {p q : Measure α} [SigmaFinite p]
    {f : α → E} (hf : Integrable f p) : Integrable (fun x ↦ isWeight p q x • f x) q := by
  simp only [isWeight_def]
  exact (integrable_withDensity_iff_integrable_smul' (measurable_rnDeriv p q)
    (rnDeriv_lt_top p q)).1 (hf.mono_measure (withDensity_rnDeriv_le p q))

/-- A vector-valued observable vanishing on the singular part has the same integral under
the target as its weighted value under the proposal. -/
theorem integral_isWeight_smul_eq_integral_of_ae_zero_singularPart {p q : Measure α}
    [SigmaFinite p] [p.HaveLebesgueDecomposition q] {f : α → E} (hz : f =ᵐ[p.singularPart q] 0)
    (hg : Integrable (fun x ↦ isWeight p q x • f x) q) :
    ∫ x, isWeight p q x • f x ∂q = ∫ x, f x ∂p := by
  simpa only [isWeight_def] using integral_rnDeriv_smul_eq_integral_of_ae_zero_singularPart hz
    (by simpa only [isWeight_def] using hg)

/-- If the observable vanishes on the singular part, weighting recovers its target integral. -/
theorem integral_mul_isWeight_eq_integral_of_ae_zero_singularPart {p q : Measure α}
    [SigmaFinite p] [p.HaveLebesgueDecomposition q] {f : α → ℝ} (hz : f =ᵐ[p.singularPart q] 0)
    (hg : Integrable (fun x ↦ f x * isWeight p q x) q) :
    ∫ x, f x * isWeight p q x ∂q = ∫ x, f x ∂p := by
  simpa only [smul_eq_mul, mul_comm] using
    (integral_isWeight_smul_eq_integral_of_ae_zero_singularPart hz
      (by simpa only [smul_eq_mul, mul_comm] using hg))

/-- The ordinary importance-sampling (IS) estimate of the target integral averages
`isWeight p q (X i ω) • f (X i ω)` over the first `n` proposal draws. It is zero when `n = 0`. -/
noncomputable def isEstimator (p q : Measure α) (f : α → E) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, isWeight p q (X i ω) • f (X i ω)

/-- The formula for the importance sampling estimate, including the empty sample. -/
theorem isEstimator_def (p q : Measure α) (f : α → E) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    isEstimator p q f X n ω =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, isWeight p q (X i ω) • f (X i ω) := by
  rw [isEstimator]

/-- The estimator is identically zero at sample size zero. -/
@[simp] theorem isEstimator_zero (p q : Measure α) (f : α → E) (X : ℕ → Ω → α) :
    isEstimator p q f X 0 = 0 := by
  funext ω
  simp [isEstimator_def]

/-- A nonempty importance sample is unbiased if the proposal dominates the norm-weighted target.
The samples only need the specified marginal law. -/
theorem integral_isEstimator [MeasurableSpace Ω] {p q : Measure α} [SigmaFinite p]
    [p.HaveLebesgueDecomposition q] {f : α → E} (hf : Integrable f p)
    (hs : p.withDensity (fun x ↦ ‖f x‖ₑ) ≪ q)
    {P : Measure Ω} {X : ℕ → Ω → α} {n : ℕ} (hn : n ≠ 0)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) :
    ∫ ω, isEstimator p q f X n ω ∂P = ∫ x, f x ∂p := by
  let g := fun x ↦ isWeight p q x • f x
  have hg : Integrable g q := integrable_isWeight_smul hf
  have hmean : ∫ x, g x ∂q = ∫ x, f x ∂p := by
    have hz := ae_eq_zero_singularPart_of_withDensity_enorm_absolutelyContinuous
      hf.aestronglyMeasurable hs
    exact integral_isWeight_smul_eq_integral_of_ae_zero_singularPart hz hg
  have hex (i : ℕ) (hi : i ∈ Finset.range n) : ∫ ω, g (X i ω) ∂P = ∫ x, f x ∂p :=
    ((hX i hi).integral_comp hg.aestronglyMeasurable).trans hmean
  simp only [isEstimator_def]
  -- Fold the weighted observable before applying linearity.
  change (∫ ω, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (X i ω) ∂P) = _
  rw [integral_smul, integral_finsetSum (f := fun i ω ↦ g (X i ω)) _ (fun i hi ↦
    (hX i hi).integrable_comp hg), Finset.sum_congr rfl hex]
  simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn]

/-- Under pairwise independent sampling, the variance is the difference of the target weighted
second moment and the squared target integral, divided by the sample size. At sample size zero
both sides vanish. The target need only be dominated on the support of the observable. -/
theorem variance_isEstimator [MeasurableSpace Ω] {p q : Measure α} [SigmaFinite p]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α} (n : ℕ)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P)
    (hind : Set.Pairwise (↑(Finset.range n) : Set ℕ) ((· ⟂ᵢ[P] ·) on X))
    {f : α → ℝ} (hf : AEStronglyMeasurable f p)
    (hs : p.withDensity (fun x ↦ ‖f x‖ₑ) ≪ q)
    (h₂ : MemLp (fun x ↦ f x * isWeight p q x) 2 q) :
    variance (isEstimator p q f X n) P =
      ((∫ x, f x ^ 2 * isWeight p q x ∂p) - (∫ x, f x ∂p) ^ 2) / n := by
  by_cases hn : n = 0
  · subst n
    simp [variance_zero]
  have : IsProbabilityMeasure q :=
    (hX 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))).isProbabilityMeasure_iff.1 inferInstance
  let w := fun x ↦ isWeight p q x
  let g := fun x ↦ f x * w x
  have hz := ae_eq_zero_singularPart_of_withDensity_enorm_absolutelyContinuous hf hs
  have hm := integral_mul_isWeight_eq_integral_of_ae_zero_singularPart hz
    (h₂.integrable (by norm_num))
  have hsquare : (∫ x, (g x) ^ 2 ∂q) = ∫ x, f x ^ 2 * w x ∂p := by
    have e (x) : g x ^ 2 = (f x ^ 2 * w x) * w x := by dsimp [g]; ring
    simp_rw [e]
    apply integral_mul_isWeight_eq_integral_of_ae_zero_singularPart
    · filter_upwards [hz] with x hx
      simp [show f x = 0 from hx]
    · -- Fold the importance weight to rewrite this integrand as the square of g.
      change Integrable (fun x ↦ (f x ^ 2 * w x) * w x) q
      simp_rw [← e]
      exact h₂.integrable_sq
  have hv : variance g q = (∫ x, f x ^ 2 * w x ∂p) - (∫ x, f x ∂p) ^ 2 := by
    rw [variance_eq_sub h₂, ← hsquare, ← hm]
    simp only [g, w, Pi.pow_apply]
  have hgm (i : ℕ) (hi : i ∈ Finset.range n) : AEMeasurable g (P.map (X i)) := by
    rw [(hX i hi).map_eq]
    exact h₂.aemeasurable
  have hvX (i) (hi : i ∈ Finset.range n) : variance (g ∘ X i) P = variance g q := by
    rw [← variance_map (hgm i hi) (hX i hi).aemeasurable, (hX i hi).map_eq]
  have hev : isEstimator p q f X n = fun ω ↦ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g ∘ X i) ω := by
    funext ω
    simp [isEstimator_def, g, w, mul_comm]
  rw [hev, variance_const_mul, IndepFun.variance_sum (X := fun i ↦ g ∘ X i)
    (fun i hi ↦ (hX i hi).memLp_comp h₂)
    (fun i hi j hj hij ↦ (hind hi hj hij).comp₀ (hX i hi).aemeasurable (hX j hj).aemeasurable
      (hgm i hi) (hgm j hj)), Finset.sum_congr rfl hvX]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hv, div_eq_mul_inv]
  field_simp
  -- Unfold the local weight to recover the stated second moment.
  simp only [w]

end TauCeti.Probability
