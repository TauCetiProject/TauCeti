/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.DistanceCut
public import TauCeti.Topology.MetricSpace.CyclicDistanceCut

/-!
# Examples: Kragh's non-generic cut-offs of the distance cut in the plane

Abouzaid's finite-dimensional approximation of the free loop space cuts the cyclic tuples
`(q₀, …, qₙ)` of points by bounds `d(qᵢ, qᵢ₋₁) ≤ δᵢ` on the consecutive distances
(`TauCeti.cyclicDistanceCut`). The cut is a manifold with corners where, at each tuple, the lengths
of the saturated edges have linearly independent differentials, and this holds for almost every
choice of cut-offs (`TauCeti.Manifold.ae_forall_isRegularPoint_dist_sub_one`). Kragh's example
(Abouzaid, Exercise 3.2.7) shows that "almost every" cannot be replaced by "every": in the
Euclidean plane `ℝ²`, the cut-offs `(1, 1, 1, 1)` fail.

Let `e = (1, 0)`. The tuple `(0, e, 0, e)` lies in the cut with cut-offs `(1, 1, 1, 1)` and
saturates all four edges
(`TauCeti.Examples.KraghDistanceCut.dist_sub_one_eq_one`,
`TauCeti.Examples.KraghDistanceCut.mem_cyclicDistanceCut_one`). Its four edges are `±e`, pointing
alternately in the two directions, so the alternating sum of the edge lengths has zero
differential there and the tuple is not a regular point of the edge lengths
(`TauCeti.Examples.KraghDistanceCut.not_isRegularPoint`). In the plane every tangent ball is a
normal domain (`TauCeti.Manifold.isNormalDomain_ball_model_space`), so the hypothesis of the
genericity theorem holds with `ρ = 2`, and yet its conclusion fails for the cut-offs
`(1, 1, 1, 1)` (`TauCeti.Examples.KraghDistanceCut.not_forall_isRegularPoint`).

The failure is not isolated: every positive cut-off with a vanishing signed sum `∑ᵢ ±δᵢ = 0`,
for instance every one with `δ₀ + δ₂ = δ₁ + δ₃`, fails in the same way, in every nonzero inner
product space (`TauCeti.Manifold.exists_forall_dist_sub_one_eq_and_not_isRegularPoint`).

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry
  and topology*, IRMA Lect. Math. Theor. Phys. 24 (2015), Lemma 3.2.6 and Exercise 3.2.7, due to
  Kragh.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti.Examples.KraghDistanceCut

/-- The tuple `(0, e, 0, e)` of Kragh's example, for `e = (1, 0)` in the Euclidean plane, saturates
every edge for the cut-offs `(1, 1, 1, 1)`. -/
theorem dist_sub_one_eq_one (i : Fin 4) :
    dist ((![0, EuclideanSpace.single 0 1, 0, EuclideanSpace.single 0 1] :
        Fin 4 → EuclideanSpace ℝ (Fin 2)) i)
      (![0, EuclideanSpace.single 0 1, 0, EuclideanSpace.single 0 1] (i - 1)) = 1 := by
  have he : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 0
  fin_cases i <;> simp [dist_eq_norm, he]

/-- The tuple `(0, e, 0, e)` of Kragh's example lies in the distance cut with cut-offs
`(1, 1, 1, 1)`. -/
theorem mem_cyclicDistanceCut_one :
    (![0, EuclideanSpace.single 0 1, 0, EuclideanSpace.single 0 1] :
        Fin 4 → EuclideanSpace ℝ (Fin 2)) ∈ cyclicDistanceCut fun _ ↦ 1 :=
  mem_cyclicDistanceCut.2 fun i ↦ (dist_sub_one_eq_one i).le

/-- **Kragh's example.** The tuple `(0, e, 0, e)` of the Euclidean plane, for `e = (1, 0)`, is not a
regular point of its four edge lengths: its edges are `-e, e, -e, e`. -/
theorem not_isRegularPoint :
    ¬ IsRegularPoint (ModelWithCorners.pi fun _ : Fin 4 ↦ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, ↥(Finset.univ : Finset (Fin 4)) → ℝ)
      (fun q : Fin 4 → EuclideanSpace ℝ (Fin 2) ↦ fun i : ↥(Finset.univ : Finset (Fin 4)) ↦
        dist (q i) (q (i - 1)))
      ![0, EuclideanSpace.single 0 1, 0, EuclideanSpace.single 0 1] := by
  refine Manifold.not_isRegularPoint_dist_sub_one_of_eq_smul (x := EuclideanSpace.single 0 1)
    (t := ![-1, 1, -1, 1]) (by simp) (fun i ↦ by fin_cases i <;> simp) fun i ↦ ?_
  fin_cases i <;> simp

/-- **The cut-offs `(1, 1, 1, 1)` are not generic.** In the Euclidean plane, where every tangent
ball of radius `2` is a normal domain (`TauCeti.Manifold.isNormalDomain_ball_model_space`), the
conclusion of `TauCeti.Manifold.ae_forall_isRegularPoint_dist_sub_one` fails for the cut-offs
`(1, 1, 1, 1)`: some tuple saturating a set of edges of length `1 < 2` is not a regular point of
their lengths. So that theorem holds for almost every cut-off, and not for every one. -/
theorem not_forall_isRegularPoint :
    ¬ ∀ (S : Finset (Fin 4)) (q : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ i ∈ S, dist (q i) (q (i - 1)) = 1 ∧ (1 : ℝ) < 2) →
        IsRegularPoint (ModelWithCorners.pi fun _ : Fin 4 ↦ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, S → ℝ) (fun q : Fin 4 → EuclideanSpace ℝ (Fin 2) ↦ fun i : S ↦
            dist (q i) (q (i - 1))) q :=
  fun h ↦ not_isRegularPoint <| h _ _ fun i _ ↦ ⟨dist_sub_one_eq_one i, one_lt_two⟩

end TauCeti.Examples.KraghDistanceCut
