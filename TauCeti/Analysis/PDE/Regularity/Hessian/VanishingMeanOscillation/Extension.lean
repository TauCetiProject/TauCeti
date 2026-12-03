/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Bilinear

/-!
# Extending an elliptic coefficient of vanishing mean oscillation to the whole space

The interior `W^{2,p}` regularity for coefficients `A` of vanishing mean oscillation asks for `A`
to be elliptic everywhere, while the coefficients of a boundary value problem are often elliptic
only on a neighbourhood `W` of the closure of the domain. This file replaces such a coefficient by
one elliptic everywhere that agrees with it on a compact set `K ⊆ W`: the blend `(1 - ψ) I + ψ A`
for a continuous cutoff `0 ≤ ψ ≤ 1` equal to `1` on `K` with compact support in `W`
(`TauCeti.MemVMO.exists_memVMO_forall_inner_and_eqOn`). It keeps vanishing mean oscillation, since
`(1 - ψ) I + ψ A = I + ψ (A - I)` and `ψ (A - I)` is the product of a bounded function of vanishing
mean oscillation with a uniformly continuous one (`TauCeti.MemVMO.bilinear`).

## Main declarations

* `TauCeti.MemVMO.exists_memVMO_forall_inner_and_eqOn`: a bounded coefficient of vanishing mean
  oscillation, elliptic on an open set `W ⊇ K` with `K` compact, agrees on `K` with a bounded
  coefficient of vanishing mean oscillation that is elliptic everywhere.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set
open scoped NNReal

namespace TauCeti

variable {X V : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [LocallyCompactSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A coefficient `A` of vanishing mean oscillation, bounded by `Λ` and elliptic with constant `λ`
on an open set `W` containing a compact set `K`, agrees on `K` with a coefficient of vanishing mean
oscillation that is elliptic with constant `min 1 λ` and bounded by `max 1 Λ` everywhere: the
blend `(1 - ψ) I + ψ A` for a continuous cutoff `0 ≤ ψ ≤ 1` equal to `1` on `K` with compact
support in `W`. -/
theorem MemVMO.exists_memVMO_forall_inner_and_eqOn {A : X → V →L[ℝ] V} (hA : MemVMO A μ)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {K W : Set X} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {lam : ℝ} (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) :
    ∃ A' : X → V →L[ℝ] V, MemVMO A' μ ∧ (∀ y ξ, min 1 lam * ‖ξ‖ ^ 2 ≤ ⟪A' y ξ, ξ⟫_ℝ) ∧
      (∀ y, ‖A' y‖ ≤ max 1 (Λ : ℝ)) ∧ EqOn A' A K := by
  obtain ⟨ψ, hψK, hψW, hψc, hψ01⟩ := exists_continuous_one_zero_of_isCompact hK hW.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKW)
  refine ⟨fun y => (1 - ψ y) • ContinuousLinearMap.id ℝ V + ψ y • A y, ?_, fun y ξ => ?_,
    fun y => ?_, fun y hy => ?_⟩
  · -- `(1 - ψ) I + ψ A = I + ψ (A - I)`, and `ψ (A - I)` is a product of a bounded function of
    -- vanishing mean oscillation with a uniformly continuous one.
    have hI : MemVMO (fun _ : X => ContinuousLinearMap.id ℝ V) μ := memVMO_const _
    have hB := (hA.sub hI).bilinear
      (ContinuousLinearMap.lsmul ℝ ℝ).flip (M := Λ + 1)
      (ae_of_all _ fun y => (norm_sub_le _ _).trans (by
        push_cast
        exact add_le_add (hAΛ y) ContinuousLinearMap.norm_id_le))
      (hψc.uniformContinuous_of_continuous ψ.continuous) (N := 1)
      (fun y => by simpa [abs_of_nonneg (hψ01 y).1] using (hψ01 y).2)
    convert hI.add hB using 1
    funext y
    simp only [Pi.add_apply, Pi.sub_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply]
    module
  · by_cases hy : y ∈ W
    · exact ContinuousLinearMap.min_one_mul_norm_sq_le_inner_one_sub_smul_id_add_smul_apply
        (hell y hy) (hψ01 y) ξ
    · -- Off `W` the blend is the identity.
      have h0 :
          (1 - ψ y) • ContinuousLinearMap.id ℝ V + ψ y • A y = ContinuousLinearMap.id ℝ V := by
        rw [show ψ y = 0 from hψW hy]
        module
      beta_reduce
      rw [h0, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
      exact mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
  · -- A convex combination of `I` and `A y`, both in the closed ball of radius `max 1 Λ`.
    have h := (convex_closedBall (0 : V →L[ℝ] V) (max 1 Λ))
      (mem_closedBall_zero_iff.2 (ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)))
      (mem_closedBall_zero_iff.2 ((hAΛ y).trans (le_max_right _ _)))
      (sub_nonneg.2 (hψ01 y).2) (hψ01 y).1 (sub_add_cancel 1 (ψ y))
    exact mem_closedBall_zero_iff.1 h
  · beta_reduce
    rw [show ψ y = 1 from hψK hy]
    module

end TauCeti

end
