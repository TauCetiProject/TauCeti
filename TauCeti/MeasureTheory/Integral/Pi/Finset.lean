/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Integrals of products over a finite set of coordinates

For a finite product of σ-finite measures, the integral of a product `∏ i ∈ s, f i (x i)` over a
finite set `s` of coordinates is the product of the integrals over the coordinates in `s`, times
the masses of the remaining factors, which are one for probability measures. This is the companion
for a subset of the coordinates of Mathlib's `MeasureTheory.integral_fintype_prod_eq_prod`.

## Main results

* `TauCeti.integral_finset_prod_eq_smul_prod`: the product formula for σ-finite measures.
* `TauCeti.integral_finset_prod_eq_prod`: the product formula for probability measures.
* `TauCeti.integral_finset_prod_volume_eq_prod`: the same for the volume.
-/

public section

open MeasureTheory

namespace TauCeti

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {E : ι → Type*}

/-- For a finite product of σ-finite measures, the integral of `∏ i ∈ s, f i (x i)` is the product
over `s` of the integrals of the factors, times the product of the masses of the other measures. -/
theorem integral_finset_prod_eq_smul_prod [DecidableEq ι] {mE : ∀ i, MeasurableSpace (E i)}
    {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)] (s : Finset ι)
    (f : (i : ι) → E i → 𝕜) :
    ∫ x, ∏ i ∈ s, f i (x i) ∂Measure.pi μ =
      (∏ i ∈ sᶜ, (μ i).real Set.univ) • ∏ i ∈ s, ∫ x, f i x ∂μ i := by
  have h := integral_fintype_prod_eq_prod (μ := μ) fun i x ↦ if i ∈ s then f i x else 1
  simp only [Finset.prod_ite_mem, Finset.univ_inter] at h
  rw [h, ← Finset.prod_mul_prod_compl s, RCLike.real_smul_eq_coe_mul, mul_comm, RCLike.ofReal_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.mem_compl.1 hi, RCLike.real_smul_eq_coe_mul]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]

/-- For a finite product of probability measures, the integral of `∏ i ∈ s, f i (x i)` is the
product over `s` of the integrals of the factors. -/
theorem integral_finset_prod_eq_prod {mE : ∀ i, MeasurableSpace (E i)}
    {μ : (i : ι) → Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)] (s : Finset ι)
    (f : (i : ι) → E i → 𝕜) :
    ∫ x, ∏ i ∈ s, f i (x i) ∂Measure.pi μ = ∏ i ∈ s, ∫ x, f i x ∂μ i := by
  classical
  simp [integral_finset_prod_eq_smul_prod]

/-- For a finite product of probability spaces, the integral of `∏ i ∈ s, f i (x i)` is the product
over `s` of the integrals of the factors. -/
theorem integral_finset_prod_volume_eq_prod [∀ i, MeasureSpace (E i)]
    [∀ i, IsProbabilityMeasure (volume : Measure (E i))] (s : Finset ι)
    (f : (i : ι) → E i → 𝕜) :
    ∫ x : (i : ι) → E i, ∏ i ∈ s, f i (x i) = ∏ i ∈ s, ∫ x, f i x :=
  integral_finset_prod_eq_prod s f

end TauCeti
