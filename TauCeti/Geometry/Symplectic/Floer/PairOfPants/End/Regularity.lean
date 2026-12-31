/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Reflection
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
end the trajectories are the point reflections of those of `(H_q, J_q)`
(`TauCeti.SymplecticForm.isConnectingTrajectory_of_positiveEndHamiltonian`).

If `(H_q, J_q)` are the values far out on the ends of a perturbation `K` and of almost complex
structures `J` on the pair of pants, they are as smooth as `K` and `J`, and `J_q` has period one and
is compatible with `ω` if `J` is
(`TauCeti.SymplecticForm.contDiff_and_periodic_and_compatible_endData`).

The corresponding statements for nondegenerate orbits and Lipschitz bounds are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the ends of the pair of pants and their Floer data.
-/

public section

open Function Set TauCeti.Floer TauCeti.ThricePuncturedSphere

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {p : ENNReal} [Fact (1 ≤ p)]

/-- A connecting trajectory of the end data in the positive end chart is a connecting trajectory of
the data at the end, for an input, and the reflection of one in the other direction, for the
output. -/
theorem isConnectingTrajectory_of_positiveEndHamiltonian {H : Puncture → ℝ → V → ℝ}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {B : Set V} {r : Puncture}
    (hH : Periodic (H r) 1) {x y : ℝ → V} {v : ℝ × ℝ → V}
    (hv : ω.IsConnectingTrajectory (positiveEndHamiltonian H r) (fun t ↦ Je r (r.endSign * t)) B
      (fun t ↦ x (r.endSign * t)) (fun t ↦ y (r.endSign * t)) v) :
    (r.endSign = 1 → ω.IsConnectingTrajectory (H r) (Je r) B x y v) ∧
      (r.endSign = -1 → ω.IsConnectingTrajectory (H r) (Je r) B y x fun z ↦ v (-z)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isConnectingTrajectory_comp_neg_iff hH).1 ?_⟩
  · simpa only [positiveEndHamiltonian_of_endSign_eq_one H h, h, one_mul] using hv
  · simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H h, h, neg_one_mul, neg_neg] using hv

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

/-- **The end data are as regular as the data on the pair of pants.** Beyond the height `T₀` of
every end `q`, let the perturbation `K` be `H_q(t) dt`, for `H_q` of period one, and let the
structures `J(z, x)`, read in the end chart `φ_q`, be `J_q(t, x)`. If `K` is `Cⁿ` and `J` is `Cᵐ`
on `S × V`, and `J` is compatible with `ω`, then `H_q` is `Cⁿ` and `J_q` is `Cᵐ`, and `J_q` has
period one and is compatible with `ω`. -/
theorem contDiff_and_periodic_and_compatible_endData {K : ℂ → V → ℂ →L[ℝ] ℝ}
    {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {m n : WithTop ℕ∞}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hJeq : ∀ q, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q (q.endSign * ζ.2))
    (hKs : ContDiffOn ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ m (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x)) (q : Puncture) :
    ContDiff ℝ n (uncurry (H q)) ∧
      ContDiff ℝ m (fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      Periodic (Je q) 1 ∧ ∀ t x, ω.Compatible (Je q t x) :=
  ⟨contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) hKs hKt,
    contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq_endSign_mul hJ (hJeq q),
    periodic_of_forall_positiveEndChart_eq_endSign_mul q (hJeq q), fun t x ↦
      forall_apply_of_forall_positiveEndChart_eq_endSign_mul (B := univ) ω.Compatible
        (fun z hz x _ ↦ hJc z hz x) (hJeq q) t x (mem_univ x)⟩

end TauCeti.SymplecticForm
