/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Basic
import TauCeti.Geometry.Symplectic.Floer.Stationary

/-!
# The translation flow on the space of Floer cylinders

Let `ω` be a two-form on a manifold `M`, `H` a time-dependent Hamiltonian, `J_t` a family of almost
complex structures and `Q ⊆ M`. The translations `u ↦ u(· + c, ·)` form a flow on the space of Floer
cylinders with values in `Q` (`TauCeti.SmoothTwoForm.floerCylinderSpace`). Its orbits are the Floer
cylinders up to translation, and its rest points are the cylinders that do not depend on `s`. For a
nondegenerate form these are the stationary cylinders over the one-periodic orbits of `H` in `Q`.

## Main definitions

* `TauCeti.SmoothTwoForm.floerCylinderFlow`: the translation flow.
* `TauCeti.SmoothTwoForm.IsNondegenerate.stationaryCylinderEquiv`: the bijection between the rest
  points and the one-periodic orbits with values in `Q`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the translations of the space of connecting trajectories.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapters 6 and 9, on the space of solutions of the Floer equation and its translations.
-/

public section

open Filter Function Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-- **The translation flow** along `s` on the space of Floer cylinders with values in `Q`. -/
noncomputable def floerCylinderFlow (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    Flow ℝ (floerCylinderSpace ω H J Q) :=
  (translationFlow ((1, 0) : ℝ × ℝ)).restrict isInvariant_translationFlow_floerCylinderSpace

variable {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M}

/-- The flow is the restriction of the translation flow of `C(ℝ × ℝ, M)`. -/
theorem coe_floerCylinderFlow (c : ℝ) (u : floerCylinderSpace ω H J Q) :
    (floerCylinderFlow ω H J Q c u).val = translationFlow ((1, 0) : ℝ × ℝ) c u.val :=
  Flow.coe_restrict_apply _ _ c u

/-- Translating by `c` replaces the cylinder `u` by `u(· + c, ·)`. -/
@[simp]
theorem coe_floerCylinderFlow_apply (c : ℝ) (u : floerCylinderSpace ω H J Q) (z : ℝ × ℝ) :
    (floerCylinderFlow ω H J Q c u).val z = u.val (z + (c, 0)) := by
  simp [coe_floerCylinderFlow]

/-- The rest points of the translation flow are the cylinders that do not depend on `s`. -/
theorem forall_floerCylinderFlow_eq_iff {u : floerCylinderSpace ω H J Q} :
    (∀ c, floerCylinderFlow ω H J Q c u = u) ↔ ∀ s t, u.val (s, t) = u.val (0, t) := by
  simp only [Subtype.ext_iff, coe_floerCylinderFlow]
  exact ContinuousMap.forall_translationFlow_apply_eq_iff

/-- The loops of a Floer cylinder converge along `l`, locally uniformly, when its translates do. -/
theorem tendsto_of_tendsto_floerCylinderFlow {l : Filter ℝ} {u v : floerCylinderSpace ω H J Q}
    (h : Tendsto (fun c ↦ floerCylinderFlow ω H J Q c u) l (𝓝 v)) (t : ℝ) :
    Tendsto u.val (l ×ˢ 𝓝 t) (𝓝 (v.val (0, t))) :=
  ContinuousMap.tendsto_of_tendsto_translationFlow (by
    simpa only [comp_def, coe_floerCylinderFlow] using (continuous_subtypeVal.tendsto v).comp h) t

/-- The loop of a rest point of the translation flow is a one-periodic orbit. -/
theorem mem_periodicSolutions_of_floerCylinderFlow_eq {u : floerCylinderSpace ω H J Q}
    (hu : ∀ c, floerCylinderFlow ω H J Q c u = u) :
    (fun t ↦ u.val (0, t)) ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  have hu' := (mem_floerCylinderSpace.1 u.property).1
  mem_periodicSolutions_of_forall_apply_eq (hu'.contMDiff_one.mdifferentiable one_ne_zero)
    hu'.apply_add_one hu'.isComplexLinearMap (forall_floerCylinderFlow_eq_iff.1 hu)

/-- **The rest points of the translation flow are the one-periodic orbits** of `H` with values in
`Q`: a rest point is sent to its loop, and an orbit to the stationary cylinder over it. -/
noncomputable def IsNondegenerate.stationaryCylinderEquiv [FiniteDimensional ℝ E] [I.Boundaryless]
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    {u : floerCylinderSpace ω H J Q | ∀ c, floerCylinderFlow ω H J Q c u = u} ≃
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∀ t, x t ∈ Q} where
  toFun u := ⟨fun t ↦ u.val.val (0, t), mem_periodicSolutions_of_floerCylinderFlow_eq u.property,
    fun _ ↦ (mem_floerCylinderSpace.1 u.val.property).2 _⟩
  invFun x :=
    have hx := isFreeLoopFloerTrajectory_comp_snd (J := J) hω hH x.property.1
    ⟨⟨⟨fun z ↦ x.val z.2, hx.contMDiff_one.continuous⟩,
      mem_floerCylinderSpace.2 ⟨hx.toIsFloerCylinder, fun z ↦ x.property.2 z.2⟩⟩,
      forall_floerCylinderFlow_eq_iff.2 fun _ _ ↦ rfl⟩
  left_inv u := Subtype.ext <| Subtype.ext <| ContinuousMap.ext fun z ↦
    (forall_floerCylinderFlow_eq_iff.1 u.property z.1 z.2).symm
  right_inv _ := rfl

section

variable [FiniteDimensional ℝ E] [I.Boundaryless] (hω : ω.IsNondegenerate)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))

/-- The orbit of a rest point is its loop. -/
@[simp]
theorem IsNondegenerate.coe_stationaryCylinderEquiv_apply
    (u : {u : floerCylinderSpace ω H J Q | ∀ c, floerCylinderFlow ω H J Q c u = u}) (t : ℝ) :
    (hω.stationaryCylinderEquiv hH J Q u).val t = u.val.val (0, t) :=
  (rfl)

/-- The rest point of an orbit is the stationary cylinder over it. -/
@[simp]
theorem IsNondegenerate.coe_stationaryCylinderEquiv_symm_apply
    (x : {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∀ t, x t ∈ Q})
    (z : ℝ × ℝ) : ((hω.stationaryCylinderEquiv hH J Q).symm x).val.val z = x.val z.2 :=
  (rfl)

end

end TauCeti.SmoothTwoForm
