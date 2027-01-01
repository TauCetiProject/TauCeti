/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Probability.Gibbs.Potential.Coding.Basic
public import TauCeti.Probability.Moments.Covariance.Basic

/-!
# Conditional covariance sums on coding sets

For measurable vector observables the sum of their single-site covariance matrices is
measurable in the boundary condition. For local observables on an independent set it is
almost surely constant under the corresponding Gibbs kernel.
-/

public section

open MeasureTheory ProbabilityTheory Set Function

namespace TauCeti.Potential

variable {I E κ : Type*} [MeasurableSpace E] [DecidableEq I] [Countable I]
  {Φ : Potential I E} (ρ : Measure E) {G : SimpleGraph I}
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

/-- The conditional covariance sum of measurable observables over a finite set is measurable in
the boundary condition. -/
theorem measurable_sum_covMatrix (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I}
    {Y : I → (I → E) → EuclideanSpace ℝ κ} (hmeas : ∀ i ∈ Λ, Measurable (Y i)) :
    Measurable fun ω : (⊤ : Subshift Γ I E) ↦ ∑ i ∈ Λ,
      covMatrix ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y)) := by
  refine Matrix.measurable_iff.2 fun a b ↦ ?_
  simp only [Matrix.sum_apply]
  refine Finset.measurable_sum _ fun i hi ↦ ?_
  have hcoord (c : κ) : Measurable fun z : EuclideanSpace ℝ κ ↦ z c :=
    (measurable_pi_apply c).comp (WithLp.measurable_ofLp 2 _)
  have hY (c : κ) : Measurable fun x ↦ Y i x c := (hcoord c).comp (hmeas i hi)
  -- the mean of the coordinate `c`, as a function of the configuration that ignores the spin at `i`
  let m (c : κ) (x : I → E) : ℝ := ∫ y, Y i (update x i y) c ∂Φ.singleSiteLaw ρ i x
  have hm (c : κ) : Measurable (m c) :=
    (hΦ.stronglyMeasurable_integral_update_singleSiteLaw i (hY c).stronglyMeasurable).measurable
  convert (hΦ.stronglyMeasurable_integral_update_singleSiteLaw i
    (((hY a).sub (hm a)).mul ((hY b).sub (hm b))).stronglyMeasurable).measurable.comp
      (measurable_subtypeVal (p := (· ∈ (⊤ : Subshift Γ I E)))) using 1
  funext ω
  rw [covMatrix_apply, covariance_map_fun (hcoord a).aestronglyMeasurable
    (hcoord b).aestronglyMeasurable
    (Z := fun y ↦ Y i (update ω.val i y)) ((hmeas i hi).comp (measurable_update _)).aemeasurable]
  simp [covariance, m]

variable [SigmaFinite ρ] in
/-- Under the kernel of a coding set the conditional covariance sum keeps its value at the boundary
condition. -/
theorem ae_sum_covMatrix_eq [Countable κ] (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) {Λ : Finset I} (hΛ : G.IsIndepSet (Λ : Set I))
    {Y : I → (I → E) → EuclideanSpace ℝ κ}
    (hmeas : ∀ i ∈ Λ, Measurable (Y i))
    (hloc : ∀ i ∈ Λ, DependsOn (Y i) (insert i (G.neighborSet i)))
    (ω : (⊤ : Subshift Γ I E)) :
    ∀ᵐ x ∂gibbsKernelWith Γ hΦ Λ ω,
      ∑ i ∈ Λ, covMatrix ((Φ.singleSiteLaw ρ i x.val).map fun y ↦ Y i (update x.val i y)) =
        ∑ i ∈ Λ, covMatrix ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y)) := by
  classical
  rcases eq_zero_or_neZero ρ with rfl | hρ
  · simp [singleSiteLaw_def]
  have hset := measurable_sum_covMatrix ρ Γ hΦ hmeas (measurableSet_singleton
    (∑ i ∈ Λ, covMatrix ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y))))
  simp only [preimage, mem_singleton_iff] at hset
  rw [gibbsKernelWith_eq_map_pi_of_isIndepSet ρ Γ hΦ hnn hΛ,
    ae_map_iff measurable_updateFinset.subtype_mk.aemeasurable hset]
  refine ae_of_all _ fun ζ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  dsimp only
  rw [singleSiteLaw_updateFinset_of_isIndepSet ρ hnn hΛ hi]
  congr 2
  funext y
  exact (hloc i hi).apply_update_updateFinset_of_isIndepSet hΛ hi ω.val ζ y

end TauCeti.Potential
