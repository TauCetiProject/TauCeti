/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Sobolev.Reflection

/-!
# Regularity of the end data of a pair of pants in positive end charts

Let `H_q` be a Hamiltonian and `J_q` a family of almost complex structures on a symplectic vector
space `(V, ω)`, both of period one in time, attached to an end `q` of the pair of pants. In the
positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`) they become `H'_q(t, x) = ±H_q(±t, x)`
(`TauCeti.Floer.positiveEndHamiltonian`) and `J_q(±t, x)`, with the sign of the end. This file shows
that if the linearized operators of the nonstationary connecting trajectories of `(H_q, J_q)` in a
set `B` are onto, so are those of the data in the positive end chart
(`IsConnectingTrajectory.surjective_floerSobolevOperator_of_positiveEndHamiltonian`, in the
namespace `TauCeti.SymplecticForm`). On the input ends the two sets of data agree, and on the output
end the trajectories are the point reflections of those of `(H_q, J_q)`.

The corresponding statements for nondegenerate orbits and Lipschitz bounds are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the ends of the pair of pants and their Floer data.
-/

public section

open Function TauCeti.Floer TauCeti.ThricePuncturedSphere

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {p : ENNReal} [Fact (1 ≤ p)]

/-- **Regularity in the positive end chart.** Let `H_q` and `J_q` have period one in time, and
suppose that the linearized operator of every nonstationary connecting trajectory of `(H_q, J_q)` in
`B` is onto. Then so is that of every nonstationary connecting trajectory in `B` of the data
`(H'_q, J_q(±t))` read in the positive end chart of `q`. -/
theorem IsConnectingTrajectory.surjective_floerSobolevOperator_of_positiveEndHamiltonian
    {H : Puncture → ℝ → V → ℝ} {q : Puncture} {Jq : ℝ → V → AlmostComplexStructure V} {B : Set V}
    {y₀ y₁ : ℝ → V} {v : ℝ × ℝ → V}
    (hv : ω.IsConnectingTrajectory (positiveEndHamiltonian H q) (fun t ↦ Jq (q.endSign * t)) B
      y₀ y₁ v) (hns : ∃ s t, v (s, t) ≠ v (0, t)) (hH : Periodic (H q) 1) (hJq : Periodic Jq 1)
    (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory (H q) Jq B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator p
        (fun w y ↦ (Jq w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H q w.2) v)) :
    Surjective (ω.floerSobolevOperator p
      (fun w y ↦ (Jq (q.endSign * w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2) v) := by
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  · simp only [positiveEndHamiltonian_of_endSign_eq_one H h, h, one_mul] at hv ⊢
    exact hreg _ _ _ hv hns
  · simp only [positiveEndHamiltonian_of_endSign_eq_neg_one H h, h, neg_one_mul] at hv ⊢
    exact hv.surjective_floerSobolevOperator_of_neg_comp_neg hns hH hJq hreg

end TauCeti.SymplecticForm
