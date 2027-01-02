/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Mixtures of probability measures and closed convex sets

Let `K` be a set of probability measures on a topological space, convex as a set of measures (with
weights in `ℝ≥0∞`). If a probability measure `μ` is a mixture `∫ κ ω dP(ω)` of measures `κ ω`
which belong to `K` for `P`-almost every `ω`, then `μ` is in the closure of `K` for the weak
topology (`MeasureTheory.ProbabilityMeasure.mem_closure_of_bind_eq`). In particular a weakly closed
convex set of probability measures contains the mixtures of its elements.

To apply this to the convex hull of a set `L` of probability measures, note that the elements of the
convex hull in the measures are probability measures
(`MeasureTheory.ProbabilityMeasure.image_setOf_mem_convexHull`).

The space of probability measures is not a subset of a normed space in Mathlib, so the theorem
`Convex.integral_mem` on Bochner integrals does not apply to `κ` itself. It is applied to the
integrals of finitely many bounded continuous functions, which are vectors in a finite-dimensional
space. No separability or metrizability is needed.
-/

public section

open Filter ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

namespace MeasureTheory.ProbabilityMeasure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The convex hull of a set of probability measures, taken in the measures with weights in `ℝ≥0∞`,
consists of probability measures. -/
theorem image_setOf_mem_convexHull (L : Set (ProbabilityMeasure X)) :
    ((↑) '' {ρ : ProbabilityMeasure X | (ρ : Measure X) ∈ convexHull ℝ≥0∞ ((↑) '' L)} :
      Set (Measure X)) = convexHull ℝ≥0∞ ((↑) '' L) := by
  refine Subset.antisymm (image_subset_iff.2 fun _ h ↦ h) fun ρ hρ ↦ ?_
  have hconv : Convex ℝ≥0∞ {ν : Measure X | IsProbabilityMeasure ν} := fun μ hμ ν hν a b _ _ hab ↦
    have : IsProbabilityMeasure μ := hμ
    have : IsProbabilityMeasure ν := hν
    TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab μ ν
  have hρ' : IsProbabilityMeasure ρ :=
    convexHull_min (image_subset_iff.2 fun ν _ ↦ ν.property) hconv hρ
  exact ⟨⟨ρ, hρ'⟩, hρ, rfl⟩

variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- The vectors of the integrals of finitely many bounded continuous functions against the elements
of a convex set of probability measures form a convex set. -/
private theorem convex_image_integral {K : Set (ProbabilityMeasure X)}
    (hK : Convex ℝ≥0∞ ((↑) '' K : Set (Measure X))) (J : Finset (X →ᵇ ℝ)) :
    Convex ℝ ((fun (ν : ProbabilityMeasure X) (f : J) ↦ ∫ x, f.val x ∂(ν : Measure X)) '' K) := by
  rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
  obtain ⟨ν, hν, hνeq⟩ := hK (mem_image_of_mem _ hν₁) (mem_image_of_mem _ hν₂)
    (zero_le (a := ENNReal.ofReal a)) (zero_le (a := ENNReal.ofReal b))
    (by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one])
  refine ⟨ν, hν, funext fun f ↦ ?_⟩
  have (ρ : ProbabilityMeasure X) (c : ℝ) :
      Integrable f.val (ENNReal.ofReal c • (ρ : Measure X)) :=
    (f.val.integrable _).smul_measure ENNReal.ofReal_ne_top
  simp only [hνeq, integral_add_measure (this _ _) (this _ _), integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, Pi.add_apply, Pi.smul_apply]

/-- The integrals of finitely many bounded continuous functions against a mixture of elements of a
convex set `K` of probability measures are approximated by those against one element of `K`. -/
private theorem exists_mem_forall_abs_integral_sub_lt {K : Set (ProbabilityMeasure X)}
    (hK : Convex ℝ≥0∞ ((↑) '' K : Set (Measure X))) {P : Measure Ω} {κ : Ω → Measure X}
    (hκm : AEMeasurable κ P) (hκ : ∀ᵐ ω ∂P, κ ω ∈ ((↑) '' K : Set (Measure X)))
    {μ : ProbabilityMeasure X} (hμ : P.bind κ = μ) (J : Finset (X →ᵇ ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν ∈ K, ∀ f ∈ J, |∫ x, f x ∂(ν : Measure X) - ∫ x, f x ∂(μ : Measure X)| < ε := by
  have hprob : ∀ᵐ ω ∂P, IsProbabilityMeasure (κ ω) := by
    filter_upwards [hκ] with ω ⟨ν, _, hν⟩
    exact hν ▸ inferInstance
  have hP : IsProbabilityMeasure P := ⟨by
    have h : (μ : Measure X) univ = 1 := measure_univ
    rw [← hμ, Measure.bind_apply .univ hκm,
      lintegral_congr_ae (hprob.mono fun ω _ ↦ measure_univ), lintegral_one] at h
    exact h⟩
  have hint (f : X →ᵇ ℝ) : Integrable (fun ω ↦ ∫ x, f x ∂κ ω) P :=
    Measure.integrable_integral_bind hκm (by rw [hμ]; exact f.integrable _)
  have hmem := (convex_image_integral hK J).closure.integral_mem isClosed_closure
    (μ := P) (f := fun ω (f : J) ↦ ∫ x, f.val x ∂κ ω)
    (by filter_upwards [hκ] with ω ⟨ν, hν, hνκ⟩ using subset_closure ⟨ν, hν, by simp only [hνκ]⟩)
    (.of_eval fun f ↦ hint f.val)
  obtain ⟨_, ⟨ν, hν, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hmem ε hε
  refine ⟨ν, hν, fun f hf ↦ ?_⟩
  have h := (dist_le_pi_dist _ _ ⟨f, hf⟩).trans_lt hdist
  rwa [eval_integral fun f : J ↦ hint f.val, dist_comm, Real.dist_eq,
    ← Measure.integral_bind hκm (by rw [hμ]; exact f.integrable _), hμ] at h

/-- **Mixtures lie in closed convex hulls.** Let `K` be a set of probability measures which is
convex as a set of measures. If the probability measure `μ` is the mixture `∫ κ ω dP(ω)` of
measures `κ ω` that belong to `K` for `P`-almost every `ω`, then `μ` is in the weak closure
of `K`. -/
theorem mem_closure_of_bind_eq {K : Set (ProbabilityMeasure X)}
    (hK : Convex ℝ≥0∞ ((↑) '' K : Set (Measure X))) {P : Measure Ω} {κ : Ω → Measure X}
    (hκm : AEMeasurable κ P) (hκ : ∀ᵐ ω ∂P, κ ω ∈ ((↑) '' K : Set (Measure X)))
    {μ : ProbabilityMeasure X} (hμ : P.bind κ = μ) : μ ∈ closure K := by
  classical
  choose ν hνK hν using fun p : Finset (X →ᵇ ℝ) × ℕ ↦
    exists_mem_forall_abs_integral_sub_lt hK hκm hκ hμ p.1
      (Nat.one_div_pos_of_nat (α := ℝ) (n := p.2))
  refine mem_closure_of_tendsto (f := ν) (b := atTop) ?_ (.of_forall hνK)
  refine tendsto_iff_forall_integral_tendsto.2 fun f ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have hsnd : Tendsto (Prod.snd : Finset (X →ᵇ ℝ) × ℕ → ℕ) atTop atTop :=
    prod_atTop_atTop_eq (α := Finset (X →ᵇ ℝ)) (β := ℕ) ▸ tendsto_snd
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd)
  filter_upwards [eventually_ge_atTop ({f}, 0)] with p hp
  exact (hν p f (hp.1 (Finset.mem_singleton_self f))).le

end MeasureTheory.ProbabilityMeasure
