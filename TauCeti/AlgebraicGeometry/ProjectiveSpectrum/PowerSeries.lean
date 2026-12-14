/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.MultiIndex.HomogeneousRelations
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Projective closure of a power-series image

Use homogeneous coordinates in the projective spectrum of the polynomial
ring. The closure of the analytic image is irreducible and is the zero
locus of the extended homogeneous ideal of formal relations.
-/

public section

open ProjectiveSpectrum Topology TauCeti.Huber

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ T : Type*}

section

variable (R : Type*) [CommRing R] {A : Type*} [CommSemiring A] [Algebra R A]
  [Nontrivial A] [NoZeroDivisors A]

/-- The projective point of a nonzero coordinate family in a semiring without zero divisors,
viewed over the coefficient ring. -/
noncomputable def projectivePoint (v : σ → A) (hv : v ≠ 0) :
    ProjectiveSpectrum (homogeneousSubmodule σ R) :=
  ⟨homogeneousRelations R v, inferInstance, irrelevant_not_le_homogeneousRelations hv⟩

/-- The equations of a family of projective points are the homogeneous
relations of the coordinate functions, including for an infinite family. -/
theorem vanishingIdeal_range_projectivePoint (v : T → σ → A) (hv : ∀ t, v t ≠ 0) :
    vanishingIdeal (Set.range fun t ↦ projectivePoint R (v t) (hv t)) =
      homogeneousRelations R (fun i t ↦ v t i) := by
  ext p
  rw [HomogeneousIdeal.mem_iff, mem_vanishingIdeal, Set.forall_mem_range]
  change (∀ t, p ∈ (homogeneousRelations R (v t)).toIdeal) ↔
    p ∈ (homogeneousRelations R (fun i t ↦ v t i)).toIdeal
  simp only [mem_homogeneousRelations_iff]
  rw [forall_comm]
  apply forall_congr'
  intro n
  have he (t : T) : aeval (fun i t ↦ v t i) (homogeneousComponent n p) t =
      aeval (v t) (homogeneousComponent n p) :=
    comp_aeval_apply _ (Pi.evalAlgHom R (fun _ : T ↦ A) t) _
  constructor
  · intro h
    funext t
    exact (he t).trans (h t)
  · intro h t
    exact (he t).symm.trans (congrFun h t)

end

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
  rfl

include hU hs in
/-- The projective image is irreducible. Its generic point in the closure
is given by the prime ideal of the series after scalar extension. -/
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
    simpa [weightedEval_def, G, MvPowerSeries.coeff_map] using he
  rw [← isIrreducible_iff_closure, closure_range_projectivePoint_weightedEval hU B hs hn,
    map_homogeneousRelations_mvPowerSeries]
  have hc := (isIrreducible_singleton (x := projectivePoint 𝕜 G hG)).closure
  rw [← zeroLocus_vanishingIdeal_eq_closure, vanishingIdeal_singleton] at hc
  exact hc

end MvPolynomial
