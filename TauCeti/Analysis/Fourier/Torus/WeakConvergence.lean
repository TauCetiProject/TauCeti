/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Weak convergence via Fourier characters

On a compact space a family of complex continuous functions whose linear span
is dense tests weak convergence of probability measures. The integration maps
have norm at most one, so convergence on the span extends to all continuous functions.

This applies to characters on the circle and finite tori. In particular a probability
law on a torus is determined by its character integrals. When the target is Haar
probability it suffices to check vanishing at every nonzero frequency.

## References

* T. Tao, *Higher Order Fourier Analysis*, §1.1.1, proof of Proposition 1.1.2.
-/

public section

open MeasureTheory Filter Set UnitAddTorus
open scoped Topology

namespace TauCeti

section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

omit [OpensMeasurableSpace X] in
private theorem mean_bound (μ : ProbabilityMeasure X) (f : C(X, ℂ)) :
    ‖∫ x, f x ∂(μ : Measure X)‖ ≤ 1 * ‖f‖ := by
  simpa using norm_integral_le_of_norm_le_const
    (μ := (μ : Measure X)) (f := fun x ↦ f x) (ae_of_all _ f.norm_coe_le_norm)

open scoped ComplexOrder in
private noncomputable def meanMap (μ : ProbabilityMeasure X) : C(X, ℂ) →L[ℂ] ℂ :=
  (ContinuousMap.integralPositiveLinearMap (𝕜 := ℂ) (μ : Measure X)).toLinearMap.mkContinuous
    1 (fun f ↦ by
      change ‖ContinuousMap.integralPositiveLinearMap (μ : Measure X) f‖ ≤ _
      rw [ContinuousMap.integralPositiveLinearMap_apply]
      exact mean_bound μ f)

open scoped ComplexOrder in
private theorem meanMap_apply (μ : ProbabilityMeasure X) (f : C(X, ℂ)) :
    meanMap μ f = ∫ x, f x ∂(μ : Measure X) :=
  ContinuousMap.integralPositiveLinearMap_apply _ _

/-- A family with dense complex linear span tests weak convergence of probabilities. -/
theorem tendsto_probability_iff_of_dense_span {ι γ : Type*} {l : Filter γ}
    {p : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (φ : ι → C(X, ℂ)) (hd : (Submodule.span ℂ (range φ)).topologicalClosure = ⊤) :
    Tendsto p l (𝓝 μ) ↔ ∀ k, Tendsto (fun n ↦ ∫ x, φ k x ∂(p n : Measure X)) l
      (𝓝 (∫ x, φ k x ∂(μ : Measure X))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  refine ⟨fun h k ↦ h (BoundedContinuousFunction.mkOfCompact (φ k)),
    fun h f ↦ ?_⟩
  have hd' : Dense (Submodule.span ℂ (range φ) : Set C(X, ℂ)) := by
    intro g
    rw [← Submodule.topologicalClosure_coe, hd]
    trivial
  suffices Tendsto (fun n ↦ meanMap (p n) f.toContinuousMap) l
      (𝓝 (meanMap μ f.toContinuousMap)) by
    simp only [meanMap_apply] at this
    exact this
  refine ContinuousLinearMap.tendsto_apply_of_dense hd' (f := fun n ↦ meanMap (p n))
    (g := meanMap μ) (C := 1) (.of_forall fun n ↦
      (meanMap (p n)).opNorm_le_bound zero_le_one fun g ↦ by
        rw [meanMap_apply]
        exact mean_bound (p n) g) ?_ f.toContinuousMap
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, rfl⟩ := hg
    simpa only [meanMap_apply] using h k
  | zero =>
    simp only [map_zero]
    exact tendsto_const_nhds
  | add g g' _ _ hg hg' =>
    simp only [map_add]
    exact hg.add hg'
  | smul c g _ hg =>
    simp only [map_smul]
    exact hg.const_smul c
end

/-- Character integrals test weak convergence on a circle of any positive period. -/
theorem tendsto_probability_iff_fourier {T : ℝ} [Fact (0 < T)] {γ : Type*} {l : Filter γ}
    {p : γ → ProbabilityMeasure (AddCircle T)} {μ : ProbabilityMeasure (AddCircle T)} :
    Tendsto p l (𝓝 μ) ↔ ∀ k : ℤ, Tendsto
      (fun n ↦ ∫ x, AddCircle.fourier (T := T) k x ∂(p n : Measure _)) l
      (𝓝 (∫ x, AddCircle.fourier (T := T) k x ∂(μ : Measure _))) :=
  tendsto_probability_iff_of_dense_span AddCircle.fourier AddCircle.span_fourier_closure_eq_top

variable {d : Type*} [Fintype d]

/-- Character integrals test weak convergence to any probability on a finite torus. -/
theorem tendsto_probability_iff_mFourier {γ : Type*} {l : Filter γ}
    {p : γ → ProbabilityMeasure (UnitAddTorus d)} {μ : ProbabilityMeasure (UnitAddTorus d)} :
    Tendsto p l (𝓝 μ) ↔ ∀ k : d → ℤ, Tendsto
      (fun n ↦ ∫ x, mFourier k x ∂(p n : Measure _)) l
      (𝓝 (∫ x, mFourier k x ∂(μ : Measure _))) :=
  tendsto_probability_iff_of_dense_span mFourier span_mFourier_closure_eq_top

/-- Two probability laws on the torus agreeing on all characters coincide. -/
theorem probability_ext_mFourier {μ ν : ProbabilityMeasure (UnitAddTorus d)}
    (h : ∀ k : d → ℤ, (∫ x, mFourier k x ∂(μ : Measure _)) =
      ∫ x, mFourier k x ∂(ν : Measure _)) : μ = ν := by
  have ht : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 ν) := by
    refine tendsto_probability_iff_mFourier.mpr fun k ↦ ?_
    rw [← h k]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- Weak convergence to Haar probability amounts to decay at every nonzero frequency. -/
theorem tendsto_probability_haar_iff_mFourier {γ : Type*} {l : Filter γ}
    {p : γ → ProbabilityMeasure (UnitAddTorus d)} :
    Tendsto p l (𝓝 (⟨volume, inferInstance⟩ : ProbabilityMeasure (UnitAddTorus d))) ↔
      ∀ k : d → ℤ, k ≠ 0 → Tendsto
        (fun n ↦ ∫ x, mFourier k x ∂(p n : Measure _)) l (𝓝 0) := by
  refine (tendsto_probability_iff_mFourier (p := p) (μ := ⟨volume, inferInstance⟩)).trans ?_
  change (∀ k : d → ℤ, Tendsto (fun n ↦ ∫ x, mFourier k x ∂(p n : Measure _)) l
    (𝓝 (∫ x, mFourier k x))) ↔ _
  simp_rw [UnitAddTorus.integral_mFourier]
  refine ⟨fun h k hk ↦ by simpa only [ite_eq_right hk] using h k, fun h k ↦ ?_⟩
  split_ifs with hk
  · subst k
    simp only [mFourier_zero, ContinuousMap.one_apply, integral_const, probReal_univ, one_smul]
    exact tendsto_const_nhds
  · exact h k hk

end TauCeti
