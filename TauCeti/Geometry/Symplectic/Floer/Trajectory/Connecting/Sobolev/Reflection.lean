/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Reflection

/-!
# Regularity of connecting trajectories under a point reflection of the cylinder

Let `H` be a Hamiltonian and `J` a family of almost complex structures on a symplectic vector space
`(V, ω)`, both of period one in time. The point reflection `z ↦ -z` of the cylinder exchanges the
connecting trajectories of `(H, J)` with those of the reversed data `(-H_{-t}, J_{-t})`, and it
conjugates their linearized operators up to sign
(`TauCeti.SymplecticForm.surjective_floerSobolevOperator_comp_const_sub_iff`). Hence, if the
linearized operators of the nonstationary connecting trajectories of `(H, J)` in a set `B` are onto,
so are those of the reversed data
(`TauCeti.SymplecticForm.IsConnectingTrajectory.surjective_floerSobolevOperator_of_neg_comp_neg`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1,
  on the linearized operator and its behaviour under reparametrizations of the domain.
-/

public section

open Filter Function Set

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {p : ENNReal} [Fact (1 ≤ p)]

/-- The reflection `z ↦ v (-z)` of a connecting trajectory of the reversed data `(-H_{-t}, J_{-t})`
is a connecting trajectory of `(H, J)`, with the two ends exchanged and read backwards. -/
private theorem isConnectingTrajectory_comp_neg_of_reversed {H : ℝ → V → ℝ}
    {J : ℝ → V → AlmostComplexStructure V} {B : Set V} {y₀ y₁ : ℝ → V} {v : ℝ × ℝ → V}
    (hv : ω.IsConnectingTrajectory (fun t x ↦ -H (-t) x) (fun t ↦ J (-t)) B y₀ y₁ v)
    (hH : Periodic H 1) :
    ω.IsConnectingTrajectory H J B (fun t ↦ y₁ (-t)) (fun t ↦ y₀ (-t)) fun z ↦ v (-z) where
  contDiff := hv.contDiff.comp contDiff_neg
  periodic s := Periodic.comp_neg (hv.periodic (-s))
  mem _ := hv.mem _
  isComplexLinearMap z := by
    have hz := hv.isComplexLinearMap (-z)
    rw [← toLinearMap_perturbedMFDeriv_constSmooth] at hz ⊢
    have h := (ω.constSmooth.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff
      (Kt' := fun w ↦ H w.2) v z _ (fun _ _ ↦ neg_zero.symm) fun _ _ ↦ by simp).2 hz
    simp only [Prod.snd_neg, neg_neg] at h
    exact h
  lintegral_floerEnergyDensity_ne_top := by
    have hE := ω.constSmooth.setLIntegral_floerEnergyDensity_comp_neg_univ_prod_Icc
      (Ks := fun _ _ ↦ 0) (Ks' := fun _ _ ↦ 0) (Kt := fun w x ↦ -H (-w.2) x)
      (Kt' := fun w ↦ H w.2) v (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hv.periodic
      (fun _ _ ↦ rfl) fun _ ↦ (Periodic.comp_neg hH).comp Neg.neg
    simp only [floerEnergyDensity_constSmooth] at hE
    exact hE.trans_ne hv.lintegral_floerEnergyDensity_ne_top
  tendstoUniformly_atBot U hU := (tendsto_neg_atBot_atTop.eventually
    (hv.tendstoUniformly_atTop U hU)).mono fun _ hs t ↦ hs (-t)
  tendstoUniformly_atTop U hU := (tendsto_neg_atTop_atBot.eventually
    (hv.tendstoUniformly_atBot U hU)).mono fun _ hs t ↦ hs (-t)

/-- **Regularity of the reversed data.** Let `H` and `J` have period one in time, and suppose that
the linearized operator of every nonstationary connecting trajectory of `(H, J)` in `B` is onto.
Then so is that of every nonstationary connecting trajectory in `B` of the reversed data
`(-H_{-t}, J_{-t})`, since its reflection `z ↦ v (-z)` is a connecting trajectory of `(H, J)`. -/
theorem IsConnectingTrajectory.surjective_floerSobolevOperator_of_neg_comp_neg {H : ℝ → V → ℝ}
    {J : ℝ → V → AlmostComplexStructure V} {B : Set V} {y₀ y₁ : ℝ → V} {v : ℝ × ℝ → V}
    (hv : ω.IsConnectingTrajectory (fun t x ↦ -H (-t) x) (fun t ↦ J (-t)) B y₀ y₁ v)
    (hns : ∃ s t, v (s, t) ≠ v (0, t)) (hH : Periodic H 1) (hJ : Periodic J 1)
    (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J B y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator p
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v)) :
    Surjective (ω.floerSobolevOperator p
      (fun w y ↦ (J (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w x ↦ -H (-w.2) x) v) := by
  obtain ⟨s, t, hst⟩ := hns
  have h := (surjective_floerSobolevOperator_comp_const_sub_iff ω p 0 _ _ _ _).2
    (hreg _ _ _ (isConnectingTrajectory_comp_neg_of_reversed hv hH) ⟨-s, -t, by simpa using hst⟩)
  -- By periodicity, the reflection `(s, t) ↦ (-s, 1 - t)` acts on the data as `(s, t) ↦ (-s, -t)`.
  have hsub (t : ℝ) : 1 - t = -t + 1 := by ring
  have hvp : (fun z : ℝ × ℝ ↦ v (-((0, 1) - z))) = v := funext fun ⟨s, t⟩ ↦ by
    simpa using (hv.periodic s).sub_eq t
  have hzero : -(fun _ : V ↦ (0 : ℝ)) = fun _ ↦ 0 := neg_zero
  simp only [Prod.snd_sub, hsub, hJ _, hH _, hvp, hzero] at h
  exact h

end TauCeti.SymplecticForm
