/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedEval.Absolute
public import TauCeti.RingTheory.MvPowerSeries.HomogeneousRelations
public import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Analytic.MultiIndex.Coeff

/-!
# Descent of homogeneous equations of an analytic image

On a neighbourhood of zero where a tuple of formal power series converges
absolutely, its homogeneous relations as functions are exactly its formal
ones. For series defined over a subfield this identifies the homogeneous
vanishing ideal over the complete field with the extension of a single
ideal over the subfield.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), Lemma 3.2.
-/

public section

open Topology Filter TauCeti.Huber

variable {k : ℕ} {σ 𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- An absolutely convergent multivariate series whose values vanish in a
neighbourhood of zero is zero as a formal power series. -/
theorem MvPowerSeries.eq_zero_of_weightedEval_eventuallyEq_zero
    {f : MvPowerSeries (Fin k) 𝕜}
    (hs : ∀ᶠ z in 𝓝 (0 : Fin k → 𝕜),
      Summable fun d ↦ ‖weightedEvalTerm (RingHom.id 𝕜) z f d‖)
    (hz : (fun z ↦ weightedEval (RingHom.id 𝕜) z f) =ᶠ[𝓝 0] 0) : f = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨x, hx, hxε⟩ := NormedField.exists_norm_lt 𝕜 hε
  have hxB : (fun _ : Fin k ↦ x) ∈ Metric.ball (0 : Fin k → 𝕜) ε := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    exact fun _ ↦ hxε
  let e := Finsupp.equivFunOnFinite (α := Fin k) (M := ℕ)
  let c := fun a : Fin k → ℕ ↦ coeff (e.symm a) f
  have hterm (a : Fin k → ℕ) :
      ‖weightedEvalTerm (RingHom.id 𝕜) (fun _ ↦ x) f (e.symm a)‖ =
        ‖c a‖ * ‖x‖ ^ (∑ i, a i) := by
    simp [weightedEvalTerm_def, c, e, norm_mul, Finset.prod_pow_eq_pow_sum]
  have hc : Summable fun a ↦ ‖c a‖ * ‖x‖ ^ (∑ i, a i) := by
    exact (summable_congr hterm).mp (e.symm.summable_iff.mpr (hball hxB))
  have h0 : (fun z : Fin k → 𝕜 ↦ ∑' a : Fin k → ℕ, (∏ i, z i ^ a i) • c a) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hz] with z h
    rw [← e.tsum_eq]
    simpa [weightedEval_def, smul_eq_mul, c, e, mul_comm] using h
  apply MvPowerSeries.ext
  intro d
  rw [map_zero]
  simpa [c] using TauCeti.eq_zero_of_tsum_prod_pow_smul_eventuallyEq_zero
    (r := ‖x‖₊) hx hc h0 (e d)

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {U : Set (Fin k → 𝕜)} (hU : U ∈ 𝓝 0)
  (F : σ → MvPowerSeries (Fin k) 𝕜)
  (hf : ∀ z ∈ U, ∀ i, Summable fun d ↦ ‖weightedEvalTerm (RingHom.id 𝕜) z (F i) d‖)
include hU hf

/-- A polynomial vanishes on the image exactly when its formal substitution is zero. -/
theorem aeval_weightedEval_eq_zero_iff (p : MvPolynomial σ 𝕜) :
    aeval (fun i (z : U) ↦ weightedEval (RingHom.id 𝕜) z.val (F i)) p = 0 ↔
      aeval F p = 0 := by
  have hev (z : U) :
      aeval (fun i (w : U) ↦ weightedEval (RingHom.id 𝕜) w.val (F i)) p z =
        weightedEval (RingHom.id 𝕜) z.val (aeval F p) := by
    rw [weightedEval_aeval_of_summable_norm (hf z z.property) p]
    exact comp_aeval_apply _ (Pi.evalAlgHom 𝕜 (fun _ : U ↦ 𝕜) z) p
  constructor
  · intro h
    apply MvPowerSeries.eq_zero_of_weightedEval_eventuallyEq_zero
    · exact eventually_of_mem hU fun z hz ↦
        summable_norm_weightedEvalTerm_aeval (hf z hz) p
    · filter_upwards [hU] with z hz
      exact (hev ⟨z, hz⟩).symm.trans (congrFun h ⟨z, hz⟩)
  · intro h
    funext z
    rw [hev, h, weightedEval_zero, Pi.zero_apply]

/-- The ideal of homogeneous equations of the analytic image agrees with
the ideal of homogeneous formal relations. -/
theorem homogeneousRelations_weightedEval :
    homogeneousRelations 𝕜 (fun i (z : U) ↦ weightedEval (RingHom.id 𝕜) z.val (F i)) =
      homogeneousRelations 𝕜 F := by
  apply HomogeneousIdeal.toIdeal_injective
  refine SetLike.ext fun p ↦ ?_
  rw [mem_homogeneousRelations_iff, mem_homogeneousRelations_iff]
  exact forall_congr' fun n ↦ aeval_weightedEval_eq_zero_iff hU F hf (homogeneousComponent n p)

omit hf in
/-- The homogeneous vanishing ideal of the analytic image is obtained by
extending the formal ideal of relations over the field of definition. -/
theorem map_homogeneousRelations_weightedEval {K : Type*} [Field K] [Algebra K 𝕜]
    (B : σ → MvPowerSeries (Fin k) K)
    (hs : ∀ z ∈ U, ∀ i, Summable fun d ↦ ‖weightedEvalTerm (algebraMap K 𝕜) z (B i) d‖) :
    (homogeneousRelations K B).toIdeal.map (map (algebraMap K 𝕜)) =
      (homogeneousRelations 𝕜
        (fun i (z : U) ↦ weightedEval (algebraMap K 𝕜) z.val (B i))).toIdeal := by
  let G := fun i ↦ MvPowerSeries.map (algebraMap K 𝕜) (B i)
  have he (z : Fin k → 𝕜) (i : σ) : weightedEvalTerm (RingHom.id 𝕜) z (G i) =
      weightedEvalTerm (algebraMap K 𝕜) z (B i) := by
    funext d
    simp [G, MvPowerSeries.coeff_map]
  have hG (z) (hz : z ∈ U) (i : σ) :
      Summable fun d ↦ ‖weightedEvalTerm (RingHom.id 𝕜) z (G i) d‖ := by
    rw [he]
    exact hs z hz i
  rw [map_homogeneousRelations_mvPowerSeries]
  rw [← homogeneousRelations_weightedEval hU G hG]
  simp only [weightedEval_def, he]

end MvPolynomial
