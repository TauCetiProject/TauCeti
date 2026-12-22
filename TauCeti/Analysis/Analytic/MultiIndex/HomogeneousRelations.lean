/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedEval.Absolute
public import TauCeti.RingTheory.MvPowerSeries.HomogeneousRelations
public import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Analytic.MultiIndex.WeightedEval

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

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

attribute [local instance] _root_.MvPolynomial.gradedAlgebra

variable {U : Set (Fin k → 𝕜)} (hU : U ∈ 𝓝 0)
  (F : σ → MvPowerSeries (Fin k) 𝕜)
  (hf : ∀ z ∈ U, ∀ i, Summable fun d ↦ ‖weightedEvalTerm (RingHom.id 𝕜) z (F i) d‖)
include hU hf

/-- A polynomial vanishes on the image exactly when its formal substitution is zero. -/
theorem _root_.MvPolynomial.aeval_weightedEval_eq_zero_iff (p : MvPolynomial σ 𝕜) :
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
    (hs : ∀ z ∈ U, ∀ i,
      Summable fun d ↦ ‖weightedEvalTerm (algebraMap K 𝕜) z (B i) d‖) :
    (homogeneousRelations K B).toIdeal.map (map (algebraMap K 𝕜)) =
      (homogeneousRelations 𝕜
        (fun i (z : U) ↦ weightedEval (algebraMap K 𝕜) z.val (B i))).toIdeal := by
  let G := fun i ↦ MvPowerSeries.map (algebraMap K 𝕜) (B i)
  have hG (z) (hz : z ∈ U) (i : σ) :
      Summable fun d ↦ ‖weightedEvalTerm (RingHom.id 𝕜) z (G i) d‖ := by
    simpa only [G, weightedEvalTerm_map, RingHom.id_comp] using hs z hz i
  rw [map_homogeneousRelations_mvPowerSeries]
  rw [← homogeneousRelations_weightedEval hU G hG]
  simp only [G, weightedEval_map, RingHom.id_comp]

end TauCeti.MvPolynomial
