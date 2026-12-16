/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.MultiIndex.HomogeneousRelations
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.ZeroLocus
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Projective closure of a power-series image

Use homogeneous coordinates in the projective spectrum of the polynomial
ring. The closure of the analytic image is irreducible and is the zero
locus of the extended homogeneous ideal of formal relations.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), Lemma 3.2.
-/

public section

open ProjectiveSpectrum Topology TauCeti.Huber

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type*}
variable {k : ℕ} {K 𝕜 : Type*} [Field K] [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜] [Algebra K 𝕜] {U : Set (Fin k → 𝕜)} (hU : U ∈ 𝓝 0)
  (B : σ → MvPowerSeries (Fin k) K)
  (hs : ∀ z ∈ U, ∀ i, Summable fun d ↦ ‖weightedEvalTerm (algebraMap K 𝕜) z (B i) d‖)
  (hn : ∀ z ∈ U, (fun i ↦ weightedEval (algebraMap K 𝕜) z (B i)) ≠ 0)

include hU hs in
/-- The projective Zariski closure of an absolutely convergent family
without common zeros is cut out by the formal relations over the ground field. -/
theorem closure_range_projectivePoint_weightedEval :
    closure (Set.range fun z : U ↦ projectivePoint 𝕜
      (fun i ↦ weightedEval (algebraMap K 𝕜) z.val (B i)) (hn z z.property)) =
      zeroLocus (homogeneousSubmodule σ 𝕜)
        ((homogeneousRelations K B).toIdeal.map (map (algebraMap K 𝕜))) := by
  rw [← zeroLocus_vanishingIdeal_eq_closure, vanishingIdeal_range_projectivePoint,
    map_homogeneousRelations_weightedEval hU B hs]
  -- Both coercions to a set use the carrier of the same homogeneous ideal.
  rfl

include hU hs in
/-- The image of the analytic family of projective points is irreducible. -/
theorem isIrreducible_range_projectivePoint_weightedEval :
    IsIrreducible (Set.range fun z : U ↦ projectivePoint 𝕜
      (fun i ↦ weightedEval (algebraMap K 𝕜) z.val (B i)) (hn z z.property)) := by
  let G := fun i ↦ MvPowerSeries.map (algebraMap K 𝕜) (B i)
  have hG : G ≠ 0 := by
    intro h
    apply hn 0 (mem_of_mem_nhds hU)
    funext i
    have hi : G i = 0 := congrFun h i
    have he : weightedEval (RingHom.id 𝕜) 0 (G i) = 0 := by rw [hi, weightedEval_zero]
    simpa only [G, weightedEval_map, RingHom.id_comp, Pi.zero_apply] using he
  rw [← isIrreducible_iff_closure, closure_range_projectivePoint_weightedEval hU B hs hn,
    map_homogeneousRelations_mvPowerSeries]
  exact ProjectiveSpectrum.isIrreducible_zeroLocus_of_isPrime (homogeneousRelations 𝕜 G)
    (irrelevant_not_le_homogeneousRelations hG)

end MvPolynomial
