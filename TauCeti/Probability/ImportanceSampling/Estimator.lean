/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.Probability.ImportanceSampling.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.SingularPart

/-!
# Vector-valued importance sampling

For a nonempty sample, the expected estimate equals the target integral minus the integral
over the singular part of the target relative to the proposal. This holds for vector-valued
observables and uses only the marginal laws of the sampled coordinates. The estimate agrees
with the ordinary scalar importance estimator on real-valued observables.
-/

public section

open MeasureTheory Measure ProbabilityTheory

namespace TauCeti

variable {α Ω E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An integrable target observable gives an integrable weighted proposal observable. -/
theorem integrable_isWeight_smul {p q : Measure α} [SigmaFinite p]
    {f : α → E} (hf : Integrable f p) : Integrable (fun x ↦ isWeight p q x • f x) q := by
  simp only [isWeight_def]
  exact (integrable_withDensity_iff_integrable_smul' (measurable_rnDeriv p q)
    (rnDeriv_lt_top p q)).1 (hf.mono_measure (withDensity_rnDeriv_le p q))

/-- The ordinary importance-sampling (IS) estimate of the target integral averages
`isWeight p q (X i ω) • f (X i ω)` over the first `n` proposal draws. It is zero when `n = 0`. -/
noncomputable def vectorIsEstimator (p q : Measure α) (f : α → E) (X : ℕ → Ω → α)
    (n : ℕ) (ω : Ω) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, isWeight p q (X i ω) • f (X i ω)

/-- The formula for the importance sampling estimate, including the empty sample. -/
theorem vectorIsEstimator_def (p q : Measure α) (f : α → E) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    vectorIsEstimator p q f X n ω =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, isWeight p q (X i ω) • f (X i ω) := by
  rw [vectorIsEstimator]

/-- The estimator is identically zero at sample size zero. -/
@[simp] theorem vectorIsEstimator_zero (p q : Measure α) (f : α → E) (X : ℕ → Ω → α) :
    vectorIsEstimator p q f X 0 = 0 := by
  funext ω
  simp [vectorIsEstimator_def]

/-- The real-valued specialization agrees with the scalar importance estimator. -/
theorem vectorIsEstimator_real (p q : Measure α) (f : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) :
    vectorIsEstimator p q f X n = isEstimator p q f X n := by
  funext ω
  simp only [vectorIsEstimator_def, isEstimator_def, smul_eq_mul, mul_comm]

/-- The bias of a nonempty vector importance sample is precisely the missing singular integral. -/
theorem integral_vectorIsEstimator_eq_sub [MeasurableSpace Ω] {p q : Measure α} [SigmaFinite p]
    [p.HaveLebesgueDecomposition q] {f : α → E} (hf : Integrable f p)
    {P : Measure Ω} {X : ℕ → Ω → α} {n : ℕ} (hn : n ≠ 0)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) :
    ∫ ω, vectorIsEstimator p q f X n ω ∂P = (∫ x, f x ∂p) - ∫ x, f x ∂p.singularPart q := by
  have hg : Integrable (fun x ↦ isWeight p q x • f x) q := integrable_isWeight_smul hf
  have hex (i : ℕ) (hi : i ∈ Finset.range n) :
      ∫ ω, isWeight p q (X i ω) • f (X i ω) ∂P = ∫ x, isWeight p q x • f x ∂q :=
    (hX i hi).integral_comp hg.aestronglyMeasurable
  simp only [vectorIsEstimator_def]
  rw [integral_smul, integral_finsetSum (f := fun i ω ↦ isWeight p q (X i ω) • f (X i ω)) _
    (fun i hi ↦ (hX i hi).integrable_comp hg), Finset.sum_congr rfl hex]
  simpa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn, isWeight_def] using
    (integral_rnDeriv_smul_eq_sub_integral_singularPart (q := q) hf)

/-- Domination on the support of the observable suffices for unbiasedness. -/
theorem integral_vectorIsEstimator [MeasurableSpace Ω] {p q : Measure α} [SigmaFinite p]
    [p.HaveLebesgueDecomposition q] {f : α → E} (hf : Integrable f p)
    (hs : p.withDensity (fun x ↦ ‖f x‖ₑ) ≪ q)
    {P : Measure Ω} {X : ℕ → Ω → α} {n : ℕ} (hn : n ≠ 0)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) :
    ∫ ω, vectorIsEstimator p q f X n ω ∂P = ∫ x, f x ∂p := by
  rw [integral_vectorIsEstimator_eq_sub hf hn hX, integral_singularPart_eq_zero hs, sub_zero]

/-- Unbiasedness is equivalent to cancellation of the singular integral. This permits a
nonzero observable on unsampled atoms when their vector contributions sum to zero. -/
theorem integral_vectorIsEstimator_eq_iff [MeasurableSpace Ω] {p q : Measure α} [SigmaFinite p]
    [p.HaveLebesgueDecomposition q] {f : α → E} (hf : Integrable f p)
    {P : Measure Ω} {X : ℕ → Ω → α} {n : ℕ} (hn : n ≠ 0)
    (hX : ∀ i ∈ Finset.range n, HasLaw (X i) q P) :
    (∫ ω, vectorIsEstimator p q f X n ω ∂P) = (∫ x, f x ∂p) ↔
      (∫ x, f x ∂p.singularPart q) = 0 := by
  rw [integral_vectorIsEstimator_eq_sub hf hn hX, sub_eq_self]

end TauCeti
