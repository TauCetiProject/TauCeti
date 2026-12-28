/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals against Dirac measures

A finite nonnegative combination `∑ i ∈ s, cᵢ δ_{xᵢ}` of Dirac measures integrates a strongly
measurable function to the weighted sum `∑ i ∈ s, cᵢ f(xᵢ)` of its values at the atoms. Mathlib's
`MeasureTheory.integral_sum_dirac` asks for measurable singletons (and a finite-dimensional
target) instead, which fails for the coarse σ-algebras of a filtration on a finite probability
space.

For a measure `μ`, a set `s` and a point `a`, the measure `μ|_s + μ(sᶜ) δₐ` keeps `μ` on `s` and
moves the mass of `μ` outside `s` to the point `a`. It vanishes outside every measurable set
containing `s` and `a`, its integrals are `∫_s f dμ + μ(sᶜ) f(a)`, and for `‖f‖ ≤ C` they differ
from the integrals against `μ` by at most `2 C μ(sᶜ)`. Moving the tails of a measure on `ℂ` to the
origin in this way gives a measure carried by a disc, which is how the compact moment lemma of
`TauCeti.MeasureTheory.Measure.NewtonMoments` is extended to measures with small tails.

Additional mass at `a`, even infinite, does not change the integrals of functions vanishing at `a`.

## Main results

* `MeasureTheory.StronglyMeasurable.integral_finsetSum_smul_dirac`:
  `∫ f d(∑ i ∈ s, cᵢ δ_{xᵢ}) = ∑ i ∈ s, cᵢ f(xᵢ)` for a strongly measurable `f`.
* `TauCeti.integral_add_smul_dirac_of_eq_zero` and
  `TauCeti.setIntegral_add_smul_dirac_of_eq_zero`: `∫ f d(μ + c δₐ) = ∫ f dμ` if `f a = 0`, over
  the whole space and over any set.
* `TauCeti.restrict_add_smul_dirac_apply_compl_eq_zero`: `μ|_s + c δₐ` vanishes outside every
  measurable set containing `s` and `a`.
* `TauCeti.measureReal_univ_restrict_add_smul_dirac`: `μ|_s + μ(sᶜ) δₐ` has the same total mass
  as `μ`.
* `TauCeti.integral_restrict_add_smul_dirac`:
  `∫ f d(μ|_s + μ(sᶜ) δₐ) = ∫_s f dμ + μ(sᶜ) f(a)`.
* `TauCeti.norm_integral_sub_integral_restrict_add_smul_dirac_le`: the integrals of `f` against `μ`
  and against `μ|_s + μ(sᶜ) δₐ` differ by at most `‖∫_{sᶜ} f dμ‖ + μ(sᶜ) ‖f(a)‖`.
* `TauCeti.norm_integral_sub_integral_restrict_add_smul_dirac_le_of_norm_le`: for `‖f‖ ≤ C`, they
  differ by at most `2 C μ(sᶜ)`.
* `TauCeti.integral_ofReal_smul_add_ofReal_smul_dirac`: integrals against the contamination
  `(1 - ε) μ + ε δₐ` of `μ` at `a`, `0 ≤ ε ≤ 1`, are `(1 - ε) ∫ f dμ + ε f(a)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} {a : α}

/-- The measure `μ|_s + c δₐ` vanishes outside every measurable set `t` containing `s` and `a`. -/
theorem restrict_add_smul_dirac_apply_compl_eq_zero (c : ℝ≥0) {t : Set α} (ht : MeasurableSet t)
    (hst : s ⊆ t) (ha : a ∈ t) : (μ.restrict s + c • Measure.dirac a) tᶜ = 0 := by
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ ht.compl, indicator_of_notMem (notMem_compl_iff.2 ha), smul_zero,
    add_zero, Measure.restrict_apply ht.compl]
  exact measure_mono_null (fun w hw => hw.1 (hst hw.2)) measure_empty

/-- Moving the mass of a finite measure `μ` outside a measurable set `s` to a point preserves the
total mass: `(μ|_s + μ(sᶜ) δₐ)(univ) = μ(univ)`. -/
theorem measureReal_univ_restrict_add_smul_dirac [IsFiniteMeasure μ] (hs : MeasurableSet s) :
    (μ.restrict s + (μ sᶜ).toNNReal • Measure.dirac a).real univ = μ.real univ := by
  simp [measureReal_def, ENNReal.coe_toNNReal (measure_ne_top μ _), measure_add_measure_compl hs]

variable [MeasurableSingletonClass α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : α → E}

/-- Additional mass `c ≤ ∞` at a point `a` does not change the integral of a function vanishing at
`a`: `∫ f d(μ + c δₐ) = ∫ f dμ`. The function need not be integrable. -/
theorem integral_add_smul_dirac_of_eq_zero (c : ℝ≥0∞) (hf : f a = 0) :
    ∫ x, f x ∂(μ + c • Measure.dirac a) = ∫ x, f x ∂μ := by
  classical
  have h (ν : Measure α) : ∫ x in {a}ᶜ, f x ∂ν = ∫ x, f x ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rwa [not_not.1 hx]
  rw [← h, ← h μ, Measure.restrict_add, Measure.restrict_smul, restrict_dirac,
    ite_eq_right (by simp), smul_zero, add_zero]

/-- Additional mass `c ≤ ∞` at a point `a` does not change the integral over a set `s` of a function
vanishing at `a`: `∫_s f d(μ + c δₐ) = ∫_s f dμ`. Neither integrability of the function nor
measurability of the set is needed. -/
theorem setIntegral_add_smul_dirac_of_eq_zero (c : ℝ≥0∞) (hf : f a = 0) :
    ∫ x in s, f x ∂(μ + c • Measure.dirac a) = ∫ x in s, f x ∂μ := by
  rw [Measure.restrict_add, Measure.restrict_smul, restrict_dirac_eq_smul, smul_smul,
    integral_add_smul_dirac_of_eq_zero _ hf]

variable [CompleteSpace E]

/-- Integrals against `μ` with its mass outside `s` moved to the point `a`:
`∫ f d(μ|_s + μ(sᶜ) δₐ) = ∫_s f dμ + μ(sᶜ) f(a)`. -/
theorem integral_restrict_add_smul_dirac (hf : IntegrableOn f s μ) :
    ∫ x, f x ∂(μ.restrict s + (μ sᶜ).toNNReal • Measure.dirac a) =
      ∫ x in s, f x ∂μ + μ.real sᶜ • f a := by
  rw [integral_add_measure hf ((integrable_dirac (by simp)).smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, ENNReal.coe_toNNReal_eq_toReal,
    measureReal_def]

/-- Moving the mass of `μ` outside a measurable set `s` to the point `a` changes the integral of
`f` by at most `‖∫_{sᶜ} f dμ‖ + μ(sᶜ) ‖f(a)‖`. -/
theorem norm_integral_sub_integral_restrict_add_smul_dirac_le (hs : MeasurableSet s)
    (hf : Integrable f μ) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂(μ.restrict s + (μ sᶜ).toNNReal • Measure.dirac a)‖ ≤
      ‖∫ x in sᶜ, f x ∂μ‖ + μ.real sᶜ * ‖f a‖ := by
  rw [integral_restrict_add_smul_dirac hf.integrableOn, ← integral_add_compl hs hf,
    add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]

/-- If `‖f‖ ≤ C`, moving the mass of a finite measure `μ` outside a measurable set `s` to a point
changes the integral of `f` by at most `2 C μ(sᶜ)`. -/
theorem norm_integral_sub_integral_restrict_add_smul_dirac_le_of_norm_le [IsFiniteMeasure μ]
    (hs : MeasurableSet s) {C : ℝ} (hf : Integrable f μ) (hfC : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂(μ.restrict s + (μ sᶜ).toNNReal • Measure.dirac a)‖ ≤
      2 * C * μ.real sᶜ := by
  refine (norm_integral_sub_integral_restrict_add_smul_dirac_le hs hf).trans ?_
  rw [two_mul, add_mul]
  exact add_le_add (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) fun x _ => hfC x)
    ((mul_le_mul_of_nonneg_left (hfC a) measureReal_nonneg).trans_eq (mul_comm _ _))

/-- Integrals against the contamination `(1 - ε) μ + ε δₐ` of `μ` at the point `a`, for
`0 ≤ ε ≤ 1`: `∫ f d((1 - ε) μ + ε δₐ) = (1 - ε) ∫ f dμ + ε f(a)`. -/
theorem integral_ofReal_smul_add_ofReal_smul_dirac (hf : Integrable f μ) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε ≤ 1) :
    ∫ x, f x ∂(ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • Measure.dirac a) =
      (1 - ε) • ∫ x, f x ∂μ + ε • f a := by
  rw [integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, hε₀, sub_nonneg.2 hε₁]

end TauCeti

/-- Integrals against a finite nonnegative combination of Dirac measures are the weighted sums of
the values at the atoms: `∫ f d(∑ i ∈ s, cᵢ δ_{xᵢ}) = ∑ i ∈ s, cᵢ f(xᵢ)`. Unlike Mathlib's
`MeasureTheory.integral_sum_dirac`, this needs no measurable singletons, only a strongly
measurable `f`. -/
theorem MeasureTheory.StronglyMeasurable.integral_finsetSum_smul_dirac {α E ι : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : α → E}
    (hf : StronglyMeasurable f) (s : Finset ι) (c : ι → ℝ≥0) (x : ι → α) :
    ∫ y, f y ∂(∑ i ∈ s, c i • Measure.dirac (x i)) = ∑ i ∈ s, (c i : ℝ) • f (x i) := by
  rw [integral_finsetSum_measure fun i _ ↦
    (integrable_dirac' hf eNorm_lt_top).smul_measure_nnreal]
  simp [integral_smul_nnreal_measure, integral_dirac' _ _ hf, NNReal.smul_def]
