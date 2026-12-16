/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Weak compactness of order intervals in the dual of continuous functions

The Riesz measure of the positive endpoint gives a map into a real Hilbert space.
Cauchy–Schwarz and Hahn–Banach put the interval in the adjoint image of a ball.
This supplies the order-interval step for the weak compactness criteria in the thesis.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Theorems 2.24 and 2.26.
* The author's Apache-2.0 Lean formalization:
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>.
-/

public section

open Set Metric MeasureTheory NormedSpace TauCeti

namespace PositiveContinuousLinearMap

universe u

/-- The Riesz measure of a positive functional on continuous real functions gives a map into
a real Hilbert space, with the multiplication inner product and its modulus bound. -/
theorem exists_innerProductSpace_factorization
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (μ : C(K, ℝ) →P[ℝ] ℝ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (T : C(K, ℝ) →L[ℝ] H), (∀ f g, inner ℝ (T f) (T g) = μ (f * g)) ∧
        ∀ f, μ |f| ≤ ‖T 1‖ * ‖T f‖ := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  obtain ⟨m, hm, hrep⟩ := μ.toContinuousLinearMap.toLinearMap.exists_regular_integral_eq
    fun _ hf ↦ μ.map_nonneg hf
  -- The underlying linear map in the Riesz representation evaluates as the positive map.
  have hrep' (f : C(K, ℝ)) : (∫ x, f x ∂m) = μ f := hrep f
  let : m.Regular := hm
  let : IsFiniteMeasure m := ⟨hm.lt_top_of_isCompact isCompact_univ⟩
  let T : C(K, ℝ) →L[ℝ] Lp ℝ 2 m := ContinuousMap.toLp (E := ℝ) 2 m ℝ
  have hinner (f g : C(K, ℝ)) : inner ℝ (T f) (T g) = μ (f * g) := by
    rw [← hrep', ContinuousMap.inner_toLp]
    congr 1
    funext x
    simp [mul_comm]
  have hnormsq (f : C(K, ℝ)) : ‖T f‖ ^ 2 = μ (f * f) := by
    rw [← real_inner_self_eq_norm_sq, hinner]
  have habs (f : C(K, ℝ)) : ‖T |f|‖ = ‖T f‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    rw [hnormsq, hnormsq]
    congr 1
    ext x
    simp [abs_mul_abs_self]
  let c := ‖T 1‖
  have hc : 0 ≤ c := norm_nonneg _
  have hCS (f : C(K, ℝ)) : μ |f| ≤ c * ‖T f‖ := by
    have h := real_inner_le_norm (T 1) (T |f|)
    rwa [hinner, one_mul, habs] at h
  exact ⟨Lp ℝ 2 m, inferInstance, inferInstance, inferInstance, T, hinner, hCS⟩

/-- The interval of real continuous functionals between `-μ` and `μ`, expressed by domination
on the modulus of each test function, is relatively compact in the weak topology. -/
theorem isCompact_closure_toWeakSpace_image_setOf_abs_le
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (μ : C(K, ℝ) →P[ℝ] ℝ) :
    IsCompact (closure (toWeakSpace ℝ (StrongDual ℝ C(K, ℝ)) ''
      {ν : StrongDual ℝ C(K, ℝ) | ∀ f, |ν f| ≤ μ |f|})) := by
  obtain ⟨H, _, _, _, T, _, hCS⟩ := μ.exists_innerProductSpace_factorization
  let c := ‖T 1‖
  have hc : 0 ≤ c := norm_nonneg _
  have hT : T.IsWeaklyCompact := by
    rw [ContinuousLinearMap.isWeaklyCompact_iff_range_subset]
    exact fun _ _ => surjective_inclusionInDoubleDual_of_innerProductSpace _
  let S : StrongDual ℝ H →L[ℝ] StrongDual ℝ C(K, ℝ) :=
    ContinuousLinearMap.precomp ℝ T
  have hS := hT.precomp
  have hK := ContinuousLinearMap.isWeaklyCompact_def.1 (hS.smul c)
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_mono
  rintro _ ⟨ν, hν, rfl⟩
  obtain ⟨g, hpair, hg⟩ := LinearMap.exists_comp_eq_of_norm_le ν.toLinearMap T.toLinearMap hc
    (fun f => by rw [Real.norm_eq_abs]; exact (hν f).trans (hCS f))
  have hgν : S g = ν := ContinuousLinearMap.ext fun f ↦ by
    simpa only [S, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using
      LinearMap.congr_fun hpair f
  by_cases hc0 : c = 0
  · have hg0 : g = 0 := norm_le_zero_iff.1 (hg.trans hc0.le)
    exact ⟨ν, ⟨0, mem_closedBall_self zero_le_one, by simp [hc0, ← hgν, hg0]⟩, rfl⟩
  · refine ⟨ν, ⟨c⁻¹ • g, ?_, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc)]
      exact (mul_le_mul_of_nonneg_left hg (inv_nonneg.2 hc)).trans_eq (inv_mul_cancel₀ hc0)
    · rw [smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul, hgν]

end PositiveContinuousLinearMap
