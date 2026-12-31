/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Convergence
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Regularity
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Basic
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Levels
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Velocity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.Sequences
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# Moduli spaces of Floer trajectories in a closed weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold. Let `H` be a smooth Hamiltonian and `J_t` a smooth family of
almost complex structures tamed by `ω`, both of period one in time. A **Floer trajectory** from a
loop `x₀` to a loop `x₁` is a map `u : ℝ × ℝ → M` of period one in `t`, with contractible loops
`u(s, ·)` and finite energy, that solves

`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`

and whose loops converge to `x₀` as `s → -∞` and to `x₁` as `s → ∞`
(`TauCeti.SmoothTwoForm.IsFloerTrajectory`). This file studies the space of these trajectories
(`TauCeti.SmoothTwoForm.floerTrajectorySpace`), with the compact-open topology of `C(ℝ × ℝ, M)`,
and its quotient by the translations `u ↦ u(· + c, ·)`, the space of unparametrized trajectories
(`TauCeti.SmoothTwoForm.FloerModuliSpace`).

* **The ends.** The loops `x₀` and `x₁` at the ends of a trajectory are contractible one-periodic
  orbits of `H`, the action `A_H` of the loops `u(s, ·)` (`TauCeti.contractibleLoopAction`) tends
  to `A_H(x₀)` and to `A_H(x₁)` at the two ends, and the energy of `u` is `A_H(x₀) - A_H(x₁)`.
  Indeed, by compactness a sequence of translates of `u` going to an end has a subsequence that
  converges in `C¹` on compact sets, and its limit is the stationary cylinder over `x₀` or `x₁`.
* **The action is continuous on the space of trajectories.** The topology only records the values
  of the maps, but the action of a loop involves its derivative. All trajectories from `x₀` to `x₁`
  have the same energy, so a sequence of them that converges in the compact-open topology
  converges in `C¹` on compact sets, by the compactness theorem for a weakly exact target.
* **Level slices.** If `x₀ ≠ x₁`, the action decreases strictly along each trajectory and takes
  exactly the values in `(A_H(x₁), A_H(x₀))`. So each trajectory has exactly one translate whose
  loop at `s = 0` has a given action `c` in this interval, and this translate depends continuously
  on the trajectory. Hence the space of trajectories is the product of `ℝ` with the level slice
  `{A_H(u(0, ·)) = c}`, the translations act properly, and the moduli space is homeomorphic to the
  level slice, for every such `c`. In particular the moduli space is metrizable.
* **Compactness.** If all one-periodic orbits are nondegenerate, a sequence of trajectories from
  `x₀` to `x₁ ≠ x₀` has a subsequence converging, after translations, to trajectories from
  `x₀ = y_0` to `y_1`, from `y_1` to `y_2`, …, and from `y_ℓ` to `y_{ℓ+1} = x₁`, with
  `A_H(y_0) > A_H(y_1) > ⋯ > A_H(y_{ℓ+1})`. If no contractible one-periodic orbit has action
  strictly between `A_H(x₁)` and `A_H(x₀)`, there is only one level, so the moduli space is compact.

No transversality is assumed: these statements concern the zero set of the Floer equation as a
topological space, not as a manifold.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerTrajectory ω H J x₀ x₁ u`: `u` is a Floer trajectory from `x₀` to `x₁`.
* `floerTrajectorySpace ω H J x₀ x₁`: the set of Floer trajectories from `x₀` to `x₁` in
  `C(ℝ × ℝ, M)`.
* `FloerModuliSpace ω H J x₀ x₁`: its quotient by the translations along `s`.
* `floerTrajectorySpaceHomeomorphProd`: the space of trajectories is `ℝ` times a level slice.
* `floerModuliSpaceHomeomorph`: the moduli space is homeomorphic to a level slice.

## Main results

* `isFloerTrajectory_comp_snd`, `floerTrajectorySpace_self`: the stationary cylinder over a
  contractible one-periodic orbit is the only Floer trajectory from the orbit to itself.
* `IsFloerTrajectory.contMDiff`: Floer trajectories are smooth.
* `IsFloerTrajectory.left_mem_periodicSolutions`, `IsFloerTrajectory.right_mem_periodicSolutions`:
  the ends of a trajectory are one-periodic orbits, whether or not `ω` is weakly exact.
* `IsFloerTrajectory.exists_isCap_left`, `IsFloerTrajectory.exists_isCap_right`: these orbits are
  contractible, whether or not `ω` is weakly exact.
* `IsFloerTrajectory.tendsto_tangentBundle_mfderiv_atBot`,
  `IsFloerTrajectory.tendsto_tangentBundle_mfderiv_atTop`: a trajectory converges to its ends in
  `C¹`, whether or not `ω` is weakly exact.
* `IsFloerTrajectory.comp_neg`: `(s, t) ↦ u(-s, -t)` is a trajectory of `-H(-t)` between the ends
  run backwards.
* `IsFloerTrajectory.tendstoUniformly_atBot`, `IsFloerTrajectory.tendstoUniformly_atTop`: the loops
  of a trajectory converge uniformly to its ends.
* `IsFloerTrajectory.setIntegral_floerEnergyDensity_pos_of_exists_ne`: a trajectory which depends
  on `s` has positive energy.
* `IsFloerTrajectory.setIntegral_floerEnergyDensity`: the energy of a trajectory is the difference
  of the actions of its ends.
* `IsFloerTrajectory.eq_or_contractibleLoopAction_lt_of_reflTransGen`: the action drops strictly
  along a nontrivial chain of trajectories.
* `continuousOn_contractibleLoopAction_floerTrajectorySpace`: the action of the loop at height `s`
  is continuous on the space of trajectories, and
  `continuousWithinAt_contractibleLoopAction_floerTrajectorySpace`: it passes to limits of
  trajectories in `C(ℝ × ℝ, M)`.
* `exists_tendsto_translationFlow_of_contractibleLoopAction_eq`: if trajectories converge, so do
  their translates whose loop at `s = 0` has a given action, even when the ends of the limit differ
  from those of the trajectories.
* `isProperMap_translationFlow_floerTrajectorySpace`: the translations act properly if `x₀ ≠ x₁`.
* `metrizableSpace_floerModuliSpace`: the moduli space is metrizable.
* `exists_subseq_forall_tendsto_translationFlow`: if `x₀ ≠ x₁`, sequences of trajectories converge
  to broken trajectories, along a subsequence and after translations.
* `compactSpace_floerModuliSpace`: the moduli space is compact if no contractible one-periodic orbit
  has action strictly between those of its ends.
* `isCompact_closure_floerTrajectorySpace`: the space of Floer trajectories is relatively compact
  in `C(ℝ × ℝ, M)`, and
  `stationary_or_strictAnti_of_mem_closure_floerTrajectorySpace`: each of its limits is stationary
  over a contractible one-periodic orbit, or the action drops strictly along it.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the spaces of connecting trajectories of symplectically aspherical manifolds.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the energy identity, and Lecture 3, on compactness up to
  breaking.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapters 6 and 9, on the space of solutions of the Floer equation and its quotient by the
  translations.
-/

public section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-- **Floer trajectories.** The map `u : ℝ × ℝ → M` is a Floer trajectory from the loop `x₀` to the
loop `x₁`, for the Hamiltonian `H` and the almost complex structures `J_t`: it is `C¹`, of period
one in `t`, solves `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, has finite energy and contractible loops
`u(s, ·)`, and its loops converge to `x₀` as `s → -∞` and to `x₁` as `s → ∞`, locally uniformly. For
smooth data such a map is smooth (`TauCeti.SmoothTwoForm.IsFloerTrajectory.contMDiff`). -/
structure IsFloerTrajectory (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x₀ x₁ : ℝ → M)
    (u : ℝ × ℝ → M) : Prop where
  /-- The map is `C¹`. -/
  contMDiff_one : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u
  /-- The map has period one in `t`. -/
  apply_add_one : ∀ s t, u (s, t + 1) = u (s, t)
  /-- The map solves the Floer equation, `(du - X_H dt)^{0,1} = 0`. -/
  isComplexLinearMap : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap
  /-- The energy density is integrable over the strip `ℝ × [0, 1)`. -/
  integrableOn : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u)
    (univ ×ˢ Ico 0 1)
  /-- Some loop `u(s, ·)` is contractible: it has a cap. Hence every one is, for smooth data
  (`TauCeti.SmoothTwoForm.IsFloerTrajectory.exists_isCap_apply`). -/
  exists_isCap : ∃ s w, IsCap I w fun t ↦ u (s, t)
  /-- The loops converge to `x₀` as `s → -∞`, locally uniformly in `t`. -/
  tendsto_atBot : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (x₀ t))
  /-- The loops converge to `x₁` as `s → ∞`, locally uniformly in `t`. -/
  tendsto_atTop : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x₁ t))

variable {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x₀ x₁ : ℝ → M} {u : ℝ × ℝ → M}

namespace IsFloerTrajectory

/-- The loops of a Floer trajectory converge pointwise to `x₀` as `s → -∞`. -/
theorem tendsto_apply_atBot (hu : IsFloerTrajectory ω H J x₀ x₁ u) (t : ℝ) :
    Tendsto (fun s ↦ u (s, t)) atBot (𝓝 (x₀ t)) :=
  (hu.tendsto_atBot t).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The loops of a Floer trajectory converge pointwise to `x₁` as `s → ∞`. -/
theorem tendsto_apply_atTop (hu : IsFloerTrajectory ω H J x₀ x₁ u) (t : ℝ) :
    Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (x₁ t)) :=
  (hu.tendsto_atTop t).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- A Floer trajectory determines the loop from which it starts. -/
theorem left_unique [T2Space M] {y₀ y₁ : ℝ → M} (hu : IsFloerTrajectory ω H J x₀ x₁ u)
    (hu' : IsFloerTrajectory ω H J y₀ y₁ u) : x₀ = y₀ :=
  funext fun t ↦ tendsto_nhds_unique (hu.tendsto_apply_atBot t) (hu'.tendsto_apply_atBot t)

/-- A Floer trajectory determines the loop at which it ends. -/
theorem right_unique [T2Space M] {y₀ y₁ : ℝ → M} (hu : IsFloerTrajectory ω H J x₀ x₁ u)
    (hu' : IsFloerTrajectory ω H J y₀ y₁ u) : x₁ = y₁ :=
  funext fun t ↦ tendsto_nhds_unique (hu.tendsto_apply_atTop t) (hu'.tendsto_apply_atTop t)

/-- The loops of a Floer trajectory converge to `x₀` uniformly as `s → -∞`, after any continuous
map `e` to a uniform space. -/
theorem tendstoUniformly_atBot (hu : IsFloerTrajectory ω H J x₀ x₁ u)
    {F : Type*} [UniformSpace F] {e : M → F} (he : Continuous e) :
    TendstoUniformly (fun s t ↦ e (u (s, t))) (e ∘ x₀) atBot :=
  tendstoUniformly_of_forall_tendsto_prod (u := e ∘ u) one_pos
    (fun s t ↦ congrArg e (hu.apply_add_one s t))
    fun t ↦ (he.tendsto _).comp (hu.tendsto_atBot t)

/-- The loops of a Floer trajectory converge to `x₁` uniformly as `s → ∞`, after any continuous
map `e` to a uniform space. -/
theorem tendstoUniformly_atTop (hu : IsFloerTrajectory ω H J x₀ x₁ u)
    {F : Type*} [UniformSpace F] {e : M → F} (he : Continuous e) :
    TendstoUniformly (fun s t ↦ e (u (s, t))) (e ∘ x₁) atTop :=
  tendstoUniformly_of_forall_tendsto_prod (u := e ∘ u) one_pos
    (fun s t ↦ congrArg e (hu.apply_add_one s t))
    fun t ↦ (he.tendsto _).comp (hu.tendsto_atTop t)

/-- The translates `(s, t) ↦ u (s + c, t)` of a Floer trajectory are Floer trajectories between the
same loops, since the data do not depend on `s`. -/
theorem comp_add (hu : IsFloerTrajectory ω H J x₀ x₁ u) (c : ℝ) :
    IsFloerTrajectory ω H J x₀ x₁ fun z ↦ u (z + (c, 0)) where
  contMDiff_one := hu.contMDiff_one.comp
    ((contDiff_id.add contDiff_const).contMDiff.of_le le_top)
  apply_add_one s t := by simpa using hu.apply_add_one (s + c) t
  isComplexLinearMap z := ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl (by simp) <| by
    have h := hu.isComplexLinearMap (z + (c, 0))
    rwa [Prod.snd_add, add_zero] at h
  integrableOn := by
    -- The strip `ℝ × [0, 1)` is invariant under the translations along `s`.
    have hS : (· + ((c, 0) : ℝ × ℝ)) ⁻¹' (univ ×ˢ Ico 0 1) = univ ×ˢ Ico 0 1 := by ext; simp
    exact hS ▸
      (ω.integrableOn_floerEnergyDensity_cylindrical_comp_add_right_iff H _ _ _).2 hu.integrableOn
  exists_isCap := by
    obtain ⟨s, w, hw⟩ := hu.exists_isCap
    exact ⟨s - c, w, by simpa using hw⟩
  tendsto_atBot t := (hu.tendsto_atBot t).comp <|
    ((tendsto_atBot_add_const_right atBot c tendsto_id).prodMap tendsto_id).congr fun z ↦
      Prod.ext (by simp) (by simp)
  tendsto_atTop t := (hu.tendsto_atTop t).comp <|
    ((tendsto_atTop_add_const_right atTop c tendsto_id).prodMap tendsto_id).congr fun z ↦
      Prod.ext (by simp) (by simp)

/-- A Floer trajectory which does not depend on `s` starts and ends at the same loop, and is the
stationary cylinder over it. -/
theorem eq_of_forall_apply_eq [T2Space M] (hu : IsFloerTrajectory ω H J x₀ x₁ u)
    (hst : ∀ s t, u (s, t) = u (0, t)) :
    x₀ = x₁ ∧ u = fun z ↦ x₀ z.2 := by
  have h₀ (t : ℝ) : x₀ t = u (0, t) := tendsto_nhds_unique (hu.tendsto_apply_atBot t)
    (tendsto_const_nhds.congr fun s ↦ (hst s t).symm)
  have h₁ (t : ℝ) : x₁ t = u (0, t) := tendsto_nhds_unique (hu.tendsto_apply_atTop t)
    (tendsto_const_nhds.congr fun s ↦ (hst s t).symm)
  exact ⟨funext fun t ↦ (h₀ t).trans (h₁ t).symm, funext fun z ↦ (hst z.1 z.2).trans (h₀ z.2).symm⟩

/-- A Floer trajectory between different loops depends on `s`. -/
theorem exists_apply_ne [T2Space M] (hu : IsFloerTrajectory ω H J x₀ x₁ u) (hne : x₀ ≠ x₁) :
    ∃ s t, u (s, t) ≠ u (0, t) := by
  by_contra! hst
  exact hne (hu.eq_of_forall_apply_eq hst).1

/-- The lower integral of the energy density of a Floer trajectory over `ℝ × [0, 1]` is its energy,
the integral over the strip `ℝ × [0, 1)`. -/
theorem setLIntegral_ofReal_floerEnergyDensity_eq (hω : ω.IsNondegenerate)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    ∫⁻ z in univ ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal
        (∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) := by
  have hae : ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] univ ×ˢ Ico 0 1 :=
    Measure.set_prod_ae_eq .rfl Ico_ae_eq_Icc.symm
  rw [setLIntegral_congr hae, ← ofReal_integral_eq_lintegral_ofReal hu.integrableOn
    (.of_forall fun z ↦ floerEnergyDensity_nonneg hω (hJt z.2 _) (hu.isComplexLinearMap z))]

/-- **A Floer trajectory which depends on `s` has positive energy.** -/
theorem setIntegral_floerEnergyDensity_pos_of_exists_ne [FiniteDimensional ℝ E]
    (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hu : IsFloerTrajectory ω H J x₀ x₁ u) (hns : ∃ s t, u (s, t) ≠ u (0, t)) :
    0 < ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z := by
  refine (integral_nonneg fun z ↦ floerEnergyDensity_nonneg hω (hJt z.2 _)
    (hu.isComplexLinearMap z)).lt_of_ne' fun h₀ ↦ ?_
  -- A trajectory of zero energy is stationary.
  obtain ⟨s, t, hst⟩ := hns
  refine hst (hω.forall_apply_eq_of_lintegral_floerEnergyDensity_eq_zero hH hu.contMDiff_one
    hu.apply_add_one _ (fun z _ ↦ hJt z.2 _)
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hu.isComplexLinearMap z)) ?_
    s t)
  rw [hu.setLIntegral_ofReal_floerEnergyDensity_eq hω hJt, h₀, ENNReal.ofReal_zero]

end IsFloerTrajectory

/-- The **space of Floer trajectories** from `x₀` to `x₁`, a subset of the space `C(ℝ × ℝ, M)` of
continuous maps with the compact-open topology. -/
def floerTrajectorySpace (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x₀ x₁ : ℝ → M) :
    Set C(ℝ × ℝ, M) :=
  {u | IsFloerTrajectory ω H J x₀ x₁ u}

@[simp]
theorem mem_floerTrajectorySpace {u : C(ℝ × ℝ, M)} :
    u ∈ floerTrajectorySpace ω H J x₀ x₁ ↔ IsFloerTrajectory ω H J x₀ x₁ u :=
  Iff.rfl

/-- The translations along `s` preserve the space of Floer trajectories. -/
theorem isInvariant_translationFlow_floerTrajectorySpace :
    IsInvariant (translationFlow ((1, 0) : ℝ × ℝ)) (floerTrajectorySpace ω H J x₀ x₁) := by
  intro c u hu
  have h : ⇑(translationFlow ((1, 0) : ℝ × ℝ) c u) = fun z ↦ u (z + (c, 0)) :=
    funext fun z ↦ by simp
  rw [mem_floerTrajectorySpace, h]
  exact hu.comp_add c

/-- The **moduli space of Floer trajectories** from `x₀` to `x₁`: the quotient of the space of Floer
trajectories by the translations `u ↦ u(· + c, ·)`, with the quotient topology. -/
abbrev FloerModuliSpace (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x₀ x₁ : ℝ → M) : Type _ :=
  Quotient (Flow.orbitRelOn (translationFlow ((1, 0) : ℝ × ℝ))
    (floerTrajectorySpace ω H J x₀ x₁))

/-- Two Floer trajectories have the same class in the moduli space exactly when one is a translate
of the other. -/
theorem FloerModuliSpace.mk_eq_mk_iff {u v : floerTrajectorySpace ω H J x₀ x₁} :
    (Quotient.mk _ u : FloerModuliSpace ω H J x₀ x₁) = Quotient.mk _ v ↔
      ∃ s : ℝ, translationFlow ((1, 0) : ℝ × ℝ) s v.val = u.val :=
  Quotient.eq.trans (Flow.orbitRelOn_apply _ _)

/-- The ends of a Floer trajectory differ when some action lies strictly between theirs. -/
private theorem ne_of_mem_Ioo_contractibleLoopAction {c : ℝ}
    (hc : c ∈ Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀)) :
    x₀ ≠ x₁ := by
  rintro rfl
  exact (hc.1.trans hc.2).false

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **The stationary trajectory.** The stationary cylinder `(s, t) ↦ x t` over a contractible
one-periodic orbit `x` of `H` is a Floer trajectory from `x` to itself. -/
theorem isFloerTrajectory_comp_snd (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {x : ℝ → M}
    (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hcap : ∃ w, IsCap I w x) : IsFloerTrajectory ω H J x x fun z ↦ x z.2 where
  contMDiff_one := (hω.contMDiff_of_forall_hasMFDerivAt_hamiltonianVectorField 0
    (by simpa using hH) (mem_periodicSolutions.1 hx).1).comp contDiff_snd.contMDiff
  apply_add_one _ t := periodic_of_mem_periodicSolutions hx t
  isComplexLinearMap z :=
    isComplexLinearMap_perturbedMFDeriv_comp_snd_of_mem_periodicSolutions hx z _
  integrableOn := by
    simp only [funext fun z ↦ floerEnergyDensity_comp_snd (ω := ω) (H := H) (x := x) (z := z)]
    exact integrableOn_zero
  exists_isCap := ⟨0, hcap⟩
  tendsto_atBot t := ((continuous_of_mem_periodicSolutions hx).tendsto t).comp tendsto_snd
  tendsto_atTop t := ((continuous_of_mem_periodicSolutions hx).tendsto t).comp tendsto_snd

/-- **Floer trajectories are smooth**, for smooth `H` and `J`, by elliptic regularity. -/
theorem IsFloerTrajectory.contMDiff (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)) (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u :=
  hω.contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical (n := ⊤) hH hJ
    hu.contMDiff_one hu.isComplexLinearMap

/-- Every loop `u(s, ·)` of a Floer trajectory is contractible, for smooth `H` and `J`: it has a
cap. -/
theorem IsFloerTrajectory.exists_isCap_apply (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)) (hu : IsFloerTrajectory ω H J x₀ x₁ u) (s : ℝ) :
    ∃ w, IsCap I w fun t ↦ u (s, t) :=
  exists_isCap_of_exists_isCap ((hu.contMDiff hω hH hJ).of_le (by simp))
    (fun z ↦ hu.apply_add_one z.1 z.2) hu.exists_isCap s

/-! ### The ends in a closed manifold

These results do not need `ω` to be weakly exact, nor the orbits of `H` to be nondegenerate. -/

section Asymptotics

variable [T2Space M] [CompactSpace M] (hω : ω.IsNondegenerate)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))

namespace IsFloerTrajectory

include hω hH hHper hJ hJper hJt

/-- The positive end of a Floer trajectory: `x₁` is an orbit, and the derivatives of `u` converge
to those of the stationary cylinder over it. -/
private theorem asymptotics_atTop (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
      ∀ (t : ℝ) (w : ℝ × ℝ), Tendsto (fun z ↦ (⟨u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w⟩ :
        TangentBundle I M)) (atTop ×ˢ 𝓝 t)
          (𝓝 ⟨x₁ t, w.2 • ω.hamiltonianVectorField (H t) (x₁ t)⟩) := by
  have hH₃ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H) := hH.of_le (by norm_num)
  have hJ₂ (α : M) := (hJ α).of_le (m := 2) (by norm_num)
  have hu' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u (Ioi 0 ×ˢ univ) :=
    (hu.contMDiff hω hH hJ).contMDiffOn
  have hint := hu.integrableOn.mono_set (prod_mono_left (subset_univ (Ici (0 : ℝ))))
  exact ⟨hω.mem_periodicSolutions_of_floer_of_tendsto_atTop hH₃ hHper hJ₂ hJt hJper hu'
      hu.apply_add_one (fun z _ ↦ hu.isComplexLinearMap z) hint hu.tendsto_apply_atTop,
    hω.tendsto_tangentBundle_mfderiv_atTop_of_floer hH₃ hHper hJ₂ hJt hJper hu'
      hu.apply_add_one (fun z _ ↦ hu.isComplexLinearMap z) hint hu.tendsto_apply_atTop⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] hω hH hHper hJ hJper hJt
in
/-- **Reflecting a Floer trajectory.** If `u` is a Floer trajectory of `H` and `J` from `x₀` to
`x₁`, then `(s, t) ↦ u (-s, -t)` is a Floer trajectory of `-H(-t)` and `J(-t)` from `x₁` to `x₀`,
both run backwards. -/
theorem comp_neg (hHper : Periodic H 1) (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    IsFloerTrajectory ω (fun t x ↦ -H (-t) x) (fun t ↦ J (-t)) (fun t ↦ x₁ (-t))
      (fun t ↦ x₀ (-t)) fun z ↦ u (-z) where
  contMDiff_one := hu.contMDiff_one.comp contDiff_neg.contMDiff
  apply_add_one s := Periodic.comp_neg (f := fun t ↦ u (-s, t)) (hu.apply_add_one (-s))
  isComplexLinearMap z := (ω.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff u z _
    (by simp) fun _ _ ↦ rfl).2 (hu.isComplexLinearMap (-z))
  integrableOn := (ω.integrableOn_floerEnergyDensity_comp_neg_univ_prod_Ico_iff u (by simp)
    (fun _ _ ↦ rfl) hu.apply_add_one (fun _ _ ↦ rfl) fun _ t ↦ hHper t).2 hu.integrableOn
  exists_isCap := by
    obtain ⟨s, w, hw⟩ := hu.exists_isCap
    exact ⟨-s, _, by simpa using hw.comp_prodMap_id_one_sub⟩
  tendsto_atBot t := (hu.tendsto_atTop (-t)).comp
    (tendsto_neg_atBot_atTop.prodMap (continuous_neg.tendsto t))
  tendsto_atTop t := (hu.tendsto_atBot (-t)).comp
    (tendsto_neg_atTop_atBot.prodMap (continuous_neg.tendsto t))

/-- A Floer trajectory ends at a one-periodic orbit. -/
theorem right_mem_periodicSolutions (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  (hu.asymptotics_atTop hω hH hHper hJ hJper hJt).1

/-- **Floer trajectories converge to their orbits in `C¹` as `s → ∞`**: the derivatives of `u`
converge in the tangent bundle to those of the stationary cylinder over `x₁`, jointly as `s → ∞` and
in `t`. By definition only the loops of `u` converge, in `C⁰`. -/
theorem tendsto_tangentBundle_mfderiv_atTop (hu : IsFloerTrajectory ω H J x₀ x₁ u) (t : ℝ)
    (w : ℝ × ℝ) : Tendsto (fun z ↦ (⟨u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t) (𝓝 ⟨x₁ t, w.2 • ω.hamiltonianVectorField (H t) (x₁ t)⟩) :=
  (hu.asymptotics_atTop hω hH hHper hJ hJper hJt).2 t w

/-- The positive end of the reflected trajectory: `t ↦ x₀ (-t)` is a one-periodic orbit of the
reflected Hamiltonian, and the derivatives of `z ↦ u (-z)` converge to those of the stationary
cylinder over it. -/
private theorem asymptotics_comp_neg (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    (fun t ↦ x₀ (-t)) ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField fun x ↦ -H (-t) x) 1 ∧
      ∀ (t : ℝ) (w : ℝ × ℝ), Tendsto
        (fun z ↦ (⟨u (-z), mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ u (-z)) z w⟩ : TangentBundle I M))
          (atTop ×ˢ 𝓝 t)
          (𝓝 ⟨x₀ (-t), w.2 • ω.hamiltonianVectorField (fun x ↦ -H (-t) x) (x₀ (-t))⟩) := by
  obtain ⟨hH', hHper', hJ'⟩ :=
    Floer.contMDiff_and_periodic_and_contDiffOn_almostComplexInChartAt_neg hH hHper
      (J := fun z ↦ J z.2) (a := 0) fun α ↦ Floer.contDiffOn_almostComplexInChartAt_comp
        (f := Prod.snd) (hJ α) contDiff_snd fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  exact (hu.comp_neg hHper).asymptotics_atTop hω hH' hHper' hJ' (Periodic.comp_neg hJper)
    fun t ↦ hJt (-t)

/-- A Floer trajectory starts at a one-periodic orbit. -/
theorem left_mem_periodicSolutions (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  simpa only [neg_neg] using (ω.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff H).2
    (hu.asymptotics_comp_neg hω hH hHper hJ hJper hJt).1

/-- The orbit at which a Floer trajectory ends is contractible, in every closed manifold: the loops
of the trajectory are freely homotopic to it. -/
theorem exists_isCap_right (hu : IsFloerTrajectory ω H J x₀ x₁ u) : ∃ w, IsCap I w x₁ := by
  have hx := hu.right_mem_periodicSolutions hω hH hHper hJ hJper hJt
  have hxs := contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH) (mem_periodicSolutions.1 hx).1
  exact (exists_isCap_iff_of_tendsto_atTop (hu.contMDiff hω hH hJ) hu.apply_add_one hxs
    (periodic_of_mem_periodicSolutions hx) hu.tendsto_atTop 0).2 (hu.exists_isCap_apply hω hH hJ 0)

/-- The orbit at which a Floer trajectory starts is contractible, in every closed manifold: the
loops of the trajectory are freely homotopic to it. -/
theorem exists_isCap_left (hu : IsFloerTrajectory ω H J x₀ x₁ u) : ∃ w, IsCap I w x₀ := by
  have hx := hu.left_mem_periodicSolutions hω hH hHper hJ hJper hJt
  have hxs : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) x₀ :=
    contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent
      (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH) (mem_periodicSolutions.1 hx).1
  -- Run backwards, the trajectory ends at the reversed orbit.
  have hu' := hu.comp_neg hHper
  obtain ⟨w, hw⟩ := hu.exists_isCap_apply hω hH hJ 0
  obtain ⟨w', hw'⟩ := (exists_isCap_iff_of_tendsto_atTop
    ((hu.contMDiff hω hH hJ).comp contDiff_neg.contMDiff) hu'.apply_add_one
    (hxs.comp contDiff_neg.contMDiff) (periodic_of_mem_periodicSolutions hx).comp_neg
    hu'.tendsto_atTop 0).2 ⟨_, by simpa using hw.comp_prodMap_id_one_sub⟩
  exact ⟨_, by simpa using hw'.comp_prodMap_id_one_sub⟩

/-- **Floer trajectories converge to their orbits in `C¹` as `s → -∞`**: the derivatives of `u`
converge in the tangent bundle to those of the stationary cylinder over `x₀`, jointly as `s → -∞`
and in `t`. -/
theorem tendsto_tangentBundle_mfderiv_atBot (hu : IsFloerTrajectory ω H J x₀ x₁ u) (t : ℝ)
    (w : ℝ × ℝ) : Tendsto (fun z ↦ (⟨u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 t) (𝓝 ⟨x₀ t, w.2 • ω.hamiltonianVectorField (H t) (x₀ t)⟩) := by
  have h := ((hu.asymptotics_comp_neg hω hH hHper hJ hJper hJt).2 (-t) (-w)).comp
    (tendsto_neg_atBot_atTop.prodMap (continuous_neg.tendsto t))
  have hlim : (⟨x₀ (- -t), (-w).2 • ω.hamiltonianVectorField (fun x ↦ -H (- -t) x) (x₀ (- -t))⟩ :
      TangentBundle I M) = ⟨x₀ t, w.2 • ω.hamiltonianVectorField (H t) (x₀ t)⟩ := by
    rw [neg_neg]
    have hX : ω.hamiltonianVectorField (fun x ↦ -H t x) (x₀ t) =
        -ω.hamiltonianVectorField (H t) (x₀ t) := hamiltonianVectorField_neg (f := H t) _
    rw [hX, Prod.snd_neg, neg_smul_neg]
  rw [hlim] at h
  refine h.congr fun z ↦ ?_
  -- The derivative of the reflected map at `-z` on `-w` is that of `u` at `z` on `w`.
  have hz (y : ℝ × ℝ) : (⟨u (-y), mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ u (-z)) y (-w)⟩ :
      TangentBundle I M) = ⟨u (-y), mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-y) w⟩ := by
    refine congrArg (Bundle.TotalSpace.mk _) ?_
    rw [mfderiv_comp_neg]
    exact neg_eq_iff_eq_neg.2 (map_neg (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-y)) w)
  refine (hz (-z)).trans ?_
  rw [neg_neg]

end IsFloerTrajectory

end Asymptotics

section Closed

variable [T2Space M] [CompactSpace M] (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
  (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)

include hω hωe hH hHper hJ hJper hJt hJ₀

/-- Let `u k` be Floer trajectories from `x₀` to `x₁` of bounded energy, and `σ k` shifts. Along a
subsequence, the translates of `u k` by `σ k` converge to a map `v`, pointwise and locally uniformly
through an embedding of `M` into a Euclidean space. The limit `v` is a `C²` solution of the Floer
equation of period one in `t` with contractible loops, and the actions of the loops of the
translates tend to those of the loops of `v`, at every height. -/
private theorem exists_subseq_tendsto_comp_add {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerTrajectory ω H J x₀ x₁ (u k)) {E₀ : ℝ}
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) (σ : ℕ → ℝ) :
    ∃ (v : ℝ × ℝ → M) (φ : ℕ → ℕ), StrictMono φ ∧
      (∃ (N : ℕ) (e : M → EuclideanSpace ℝ (Fin N)), IsEmbedding e ∧
        TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))) (e ∘ v) atTop) ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) (z + (σ (φ n), 0))) atTop (𝓝 (v z))) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (v z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z).toLinearMap) ∧
      (∀ s, ∃ w, IsCap I w fun t ↦ v (s, t)) ∧
      ∀ s, Tendsto (fun n ↦ contractibleLoopAction ω.val H
        fun t ↦ u (φ n) (σ (φ n) + s, t)) atTop
          (𝓝 (contractibleLoopAction ω.val H fun t ↦ v (s, t))) := by
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hsm (k : ℕ) := (hu k).contMDiff hω hH hJ
  obtain ⟨φ, v, hφ, hv, hvper, hconv, hpt, hd, hvfl, -, -⟩ :=
    hω.exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact hωe
      (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num)) hJper hJt hJ₀
      (he.of_le (by simp)) hemb.injective hsm (fun k ↦ (hu k).apply_add_one)
      (fun k ↦ (hu k).isComplexLinearMap) (fun k ↦ (hu k).integrableOn) hE σ
  have hA := exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly hωe
    hH.continuous hemb.continuous hemb.injective (fun n ↦ (hsm (φ n)).of_le (by simp))
    (fun n ↦ (hu (φ n)).apply_add_one) (fun n ↦ (hu (φ n)).exists_isCap) hv hvper hconv hd
  exact ⟨v, φ, hφ, ⟨N, e, hemb.isEmbedding, hconv⟩, hpt, hv, hvper, hvfl, fun s ↦ (hA s).1,
    fun s ↦ (hA s).2⟩

/-- Let `u k` be Floer trajectories from `x₀` to `x₁` of bounded energy, whose translates by `σ k`
converge pointwise to a map `v`. Then `v` is a `C²` solution of the Floer equation of period one in
`t` with contractible loops, and along a subsequence the actions of the loops of the translates tend
to those of the loops of `v`, at every height. -/
private theorem exists_subseq_tendsto_contractibleLoopAction_comp_add {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerTrajectory ω H J x₀ x₁ (u k)) {E₀ : ℝ}
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀)
    {σ : ℕ → ℝ} {v : ℝ × ℝ → M}
    (hσ : ∀ z, Tendsto (fun k ↦ u k (z + (σ k, 0))) atTop (𝓝 (v z))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (v z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z).toLinearMap) ∧
      (∀ s, ∃ w, IsCap I w fun t ↦ v (s, t)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s, Tendsto (fun n ↦ contractibleLoopAction ω.val H
        fun t ↦ u (φ n) (σ (φ n) + s, t)) atTop
          (𝓝 (contractibleLoopAction ω.val H fun t ↦ v (s, t))) := by
  obtain ⟨v', φ, hφ, -, hpt, hv, hvper, hvfl, hcap, hA⟩ :=
    exists_subseq_tendsto_comp_add hω hωe hH hHper hJ hJper hJt hJ₀ hu hE σ
  obtain rfl : v' = v := funext fun z ↦
    tendsto_nhds_unique (hpt z) ((hσ z).comp hφ.tendsto_atTop)
  exact ⟨hv, hvper, hvfl, hcap, φ, hφ, hA⟩

/-- If the translates of a Floer trajectory `u` by `σ k` converge pointwise to a loop `x`, then
along a subsequence the actions of the loops `u(σ k, ·)` tend to that of `x`. -/
private theorem IsFloerTrajectory.exists_subseq_tendsto_contractibleLoopAction_of_tendsto
    (hu : IsFloerTrajectory ω H J x₀ x₁ u) {σ : ℕ → ℝ} {x : ℝ → M}
    (hσ : ∀ s t, Tendsto (fun k ↦ u (s + σ k, t)) atTop (𝓝 (x t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ contractibleLoopAction ω.val H fun t ↦ u (σ (φ n), t)) atTop
        (𝓝 (contractibleLoopAction ω.val H x)) := by
  obtain ⟨-, -, -, -, φ, hφ, hA⟩ :=
    exists_subseq_tendsto_contractibleLoopAction_comp_add hω hωe hH hHper hJ hJper hJt hJ₀
      (fun _ ↦ hu) (fun _ ↦ le_rfl) (σ := σ) (v := fun z ↦ x z.2) fun ⟨s, t⟩ ↦ by simpa using hσ s t
  exact ⟨φ, hφ, by simpa using hA 0⟩

namespace IsFloerTrajectory

/-- The action of the loops of a Floer trajectory tends to that of `x₀` as `s → -∞` and to that of
`x₁` as `s → ∞`. -/
private theorem ends_aux (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot
        (𝓝 (contractibleLoopAction ω.val H x₀)) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H x₁)) := by
  obtain ⟨L₀, L₁, hL₀, hL₁⟩ := hω.exists_tendsto_contractibleLoopAction_atBot_and_atTop hωe
    (hH.of_le (by norm_num)) ((hu.contMDiff hω hH hJ).of_le (by simp))
    (fun z ↦ hu.apply_add_one z.1 z.2) _ (fun z _ ↦ hJt _ _)
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hu.isComplexLinearMap z))
    hu.integrableOn hu.exists_isCap
  -- At an end reached along shifts `σ k`, the limit of the action is the action of the end.
  have key {l : Filter ℝ} {σ : ℕ → ℝ} {x : ℝ → M} {L : ℝ} (hσ : Tendsto σ atTop l)
      (hσs : ∀ s, Tendsto (fun k ↦ s + σ k) atTop l)
      (hx : ∀ t, Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t)))
      (hL : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) l (𝓝 L)) :
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) l
        (𝓝 (contractibleLoopAction ω.val H x)) := by
    obtain ⟨φ, hφ, hA⟩ := hu.exists_subseq_tendsto_contractibleLoopAction_of_tendsto hω hωe hH hHper
      hJ hJper hJt hJ₀ fun s t ↦ (hx t).comp (hσs s)
    exact tendsto_nhds_unique hA (hL.comp (hσ.comp hφ.tendsto_atTop)) ▸ hL
  have hσ : Tendsto (fun k : ℕ ↦ -(k : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  exact ⟨key hσ (fun s ↦ tendsto_atBot_add_const_left _ s hσ) hu.tendsto_apply_atBot hL₀,
    key tendsto_natCast_atTop_atTop
      (fun s ↦ tendsto_atTop_add_const_left _ s tendsto_natCast_atTop_atTop)
      hu.tendsto_apply_atTop hL₁⟩

/-- The action of the loops of a Floer trajectory tends to the action of `x₀` as `s → -∞`. -/
theorem tendsto_contractibleLoopAction_atBot (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot
      (𝓝 (contractibleLoopAction ω.val H x₀)) :=
  (hu.ends_aux hω hωe hH hHper hJ hJper hJt hJ₀).1

/-- The action of the loops of a Floer trajectory tends to the action of `x₁` as `s → ∞`. -/
theorem tendsto_contractibleLoopAction_atTop (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop
      (𝓝 (contractibleLoopAction ω.val H x₁)) :=
  (hu.ends_aux hω hωe hH hHper hJ hJper hJt hJ₀).2

/-- **The energy identity.** The energy of a Floer trajectory from `x₀` to `x₁` is the difference
`A_H(x₀) - A_H(x₁)` of the actions of its ends. -/
theorem setIntegral_floerEnergyDensity (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      contractibleLoopAction ω.val H x₀ - contractibleLoopAction ω.val H x₁ :=
  hω.setIntegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction hωe
    (hH.of_le (by norm_num)) ((hu.contMDiff hω hH hJ).of_le (by simp))
    (fun z ↦ hu.apply_add_one z.1 z.2) _ (fun z _ ↦ hJt _ _)
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hu.isComplexLinearMap z))
    hu.integrableOn hu.exists_isCap
    (hu.tendsto_contractibleLoopAction_atBot hω hωe hH hHper hJ hJper hJt hJ₀)
    (hu.tendsto_contractibleLoopAction_atTop hω hωe hH hHper hJ hJper hJt hJ₀)

/-- The action drops strictly from the start to the end of a Floer trajectory that depends on
`s`. -/
theorem contractibleLoopAction_lt_of_exists_ne (hu : IsFloerTrajectory ω H J x₀ x₁ u)
    (hns : ∃ s t, u (s, t) ≠ u (0, t)) :
    contractibleLoopAction ω.val H x₁ < contractibleLoopAction ω.val H x₀ :=
  hω.lt_of_tendsto_contractibleLoopAction hωe (hH.of_le (by norm_num))
    ((hu.contMDiff hω hH hJ).of_le (by simp)) hu.apply_add_one _ (fun z _ ↦ hJt _ _)
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hu.isComplexLinearMap z))
    hu.exists_isCap (hu.tendsto_contractibleLoopAction_atBot hω hωe hH hHper hJ hJper hJt hJ₀)
    (hu.tendsto_contractibleLoopAction_atTop hω hωe hH hHper hJ hJper hJt hJ₀) hns

/-- The action drops strictly from the start to the end of a Floer trajectory between different
loops. -/
theorem contractibleLoopAction_lt (hu : IsFloerTrajectory ω H J x₀ x₁ u) (hne : x₀ ≠ x₁) :
    contractibleLoopAction ω.val H x₁ < contractibleLoopAction ω.val H x₀ :=
  hu.contractibleLoopAction_lt_of_exists_ne hω hωe hH hHper hJ hJper hJt hJ₀
    (hu.exists_apply_ne hne)

/-- **The action along a chain of Floer trajectories.** A chain of Floer trajectories from `a` to
`b` is trivial, or it starts at a contractible one-periodic orbit of larger action than `b`. -/
theorem eq_or_contractibleLoopAction_lt_of_reflTransGen {a b : ℝ → M}
    (h : Relation.ReflTransGen (fun a b ↦ ∃ w : ℝ × ℝ → M, IsFloerTrajectory ω H J a b w) a b) :
    a = b ∨ (a ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
      (∃ w, IsCap I w a) ∧
        contractibleLoopAction ω.val H b < contractibleLoopAction ω.val H a) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl rfl
  | @head a c hac _ ih =>
    obtain ⟨w, hw⟩ := hac
    rcases eq_or_ne a c with rfl | hne
    · exact ih
    · refine .inr ⟨hw.left_mem_periodicSolutions hω hH hHper hJ hJper hJt,
        hw.exists_isCap_left hω hH hHper hJ hJper hJt, ?_⟩
      have hlt := hw.contractibleLoopAction_lt hω hωe hH hHper hJ hJper hJt hJ₀ hne
      rcases ih with rfl | ih
      exacts [hlt, ih.2.2.trans hlt]

omit [CompactSpace M] hHper hJper hJ₀ in
/-- The action decreases strictly along a Floer trajectory between different loops. -/
theorem strictAnti_contractibleLoopAction (hu : IsFloerTrajectory ω H J x₀ x₁ u)
    (hne : x₀ ≠ x₁) :
    StrictAnti fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t) := by
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 1) (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α
  exact (hω.strictAnti_contractibleLoopAction_iff hωe (hH.of_le (by norm_num)) hJt
    (fun α ↦ (hcyl α).1) (fun α ↦ (hcyl α).2) ((hu.contMDiff hω hH hJ).of_le (by simp))
    hu.apply_add_one hu.isComplexLinearMap hu.exists_isCap).2 (hu.exists_apply_ne hne)

/-- Along a Floer trajectory between different loops, the action takes exactly the values strictly
between the actions of the ends. -/
theorem range_contractibleLoopAction (hu : IsFloerTrajectory ω H J x₀ x₁ u) (hne : x₀ ≠ x₁) :
    (range fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) =
      Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀) := by
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 1) (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α
  exact hω.range_contractibleLoopAction hωe (hH.of_le (by norm_num)) hJt
    (fun α ↦ (hcyl α).1) (fun α ↦ (hcyl α).2) ((hu.contMDiff hω hH hJ).of_le (by simp))
    hu.apply_add_one hu.isComplexLinearMap hu.exists_isCap (hu.exists_apply_ne hne)
    (hu.tendsto_contractibleLoopAction_atBot hω hωe hH hHper hJ hJper hJt hJ₀)
    (hu.tendsto_contractibleLoopAction_atTop hω hωe hH hHper hJ hJper hJt hJ₀)

/-- A translate of a Floer trajectory between different loops, on the level `a` of the action, has
`a` strictly between the actions of the ends. -/
theorem mem_Ioo_of_translationFlow_eq {u v : C(ℝ × ℝ, M)}
    (hu : IsFloerTrajectory ω H J x₀ x₁ u) (hne : x₀ ≠ x₁) {a s : ℝ}
    (hs : translationFlow ((1, 0) : ℝ × ℝ) s u = v)
    (hv : contractibleLoopAction ω.val H (fun t ↦ v (0, t)) = a) :
    a ∈ Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀) := by
  rw [← hu.range_contractibleLoopAction hω hωe hH hHper hJ hJper hJt hJ₀ hne]
  exact ⟨s, by simp [← hv, ← hs]⟩

end IsFloerTrajectory

/-- **The action along limits of Floer trajectories.** Let `v` be any point of `C(ℝ × ℝ, M)`, for
instance a trajectory between other loops at which trajectories from `x₀` to `x₁` break. If Floer
trajectories `u` from `x₀` to `x₁` tend to `v` in the compact-open topology, then the actions of
their loops `u(s, ·)` at a fixed height `s` tend to that of `v(s, ·)`. -/
theorem continuousWithinAt_contractibleLoopAction_floerTrajectorySpace (v : C(ℝ × ℝ, M)) (s : ℝ) :
    ContinuousWithinAt
      (fun u : C(ℝ × ℝ, M) ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t))
      (floerTrajectorySpace ω H J x₀ x₁) v := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨hv, hmem⟩ := tendsto_nhdsWithin_iff.1 hns
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmem
  have hu (k : ℕ) : IsFloerTrajectory ω H J x₀ x₁ (ns (k + N)) := hN _ (Nat.le_add_left N k)
  obtain ⟨-, -, -, -, φ, -, hA⟩ :=
    exists_subseq_tendsto_contractibleLoopAction_comp_add hω hωe hH hHper hJ hJper hJt hJ₀ hu
      (fun k ↦ ((hu k).setIntegral_floerEnergyDensity hω hωe hH hHper hJ hJper hJt hJ₀).le)
      (σ := fun _ ↦ 0) (v := v) fun z ↦ by
        simpa [Function.comp_def, Prod.mk_zero_zero] using
          ((continuous_eval_const z).tendsto v).comp (hv.comp (tendsto_add_atTop_nat N))
  exact ⟨fun n ↦ φ n + N, by simpa [Function.comp_def] using hA s⟩

/-- **The action is continuous on the space of Floer trajectories**, for the compact-open topology:
the action of the loop `u(s, ·)` at a fixed height `s` depends continuously on the trajectory
`u`. -/
theorem continuousOn_contractibleLoopAction_floerTrajectorySpace (s : ℝ) :
    ContinuousOn (fun u : C(ℝ × ℝ, M) ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t))
      (floerTrajectorySpace ω H J x₀ x₁) := fun v _ ↦
  continuousWithinAt_contractibleLoopAction_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀
    v s

/-- There is at most one Floer trajectory from `x₀` to `x₁` when `A_H(x₀) ≤ A_H(x₁)`, since the
action would drop along a trajectory that depends on `s`. -/
theorem subsingleton_floerTrajectorySpace_of_le
    (h : contractibleLoopAction ω.val H x₀ ≤ contractibleLoopAction ω.val H x₁) :
    (floerTrajectorySpace ω H J x₀ x₁).Subsingleton := by
  have key {u : C(ℝ × ℝ, M)} (hu : u ∈ floerTrajectorySpace ω H J x₀ x₁) :
      ⇑u = fun z ↦ x₀ z.2 := by
    refine (IsFloerTrajectory.eq_of_forall_apply_eq hu ?_).2
    by_contra! hns
    exact (IsFloerTrajectory.contractibleLoopAction_lt_of_exists_ne hω hωe hH hHper hJ hJper hJt
      hJ₀ hu hns).not_ge h
  exact fun u hu v hv ↦ DFunLike.coe_injective ((key hu).trans (key hv).symm)

/-- The only Floer trajectory from a contractible one-periodic orbit `x` to itself is the stationary
cylinder `(s, t) ↦ x t`. -/
theorem floerTrajectorySpace_self (x : C(ℝ, M))
    (hx : ⇑x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hcap : ∃ w, IsCap I w x) :
    floerTrajectorySpace ω H J x x = {x.comp ContinuousMap.snd} :=
  (subsingleton_floerTrajectorySpace_of_le hω hωe hH hHper hJ hJper hJt hJ₀
    le_rfl).eq_singleton_of_mem (isFloerTrajectory_comp_snd hω (hH.of_le (by norm_num)) hx hcap)

section Slice

variable (hne : x₀ ≠ x₁) {c : ℝ}
  (hc : c ∈ Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀))

omit [CompactSpace M] hHper hJper hJ₀ in
include hne in
/-- The action of the loop at `s = 0` decreases strictly along the translation flow. -/
private theorem strictAnti_translationFlow {u : C(ℝ × ℝ, M)}
    (hu : u ∈ floerTrajectorySpace ω H J x₀ x₁) :
    StrictAnti fun s ↦ contractibleLoopAction ω.val H fun t ↦
      translationFlow ((1, 0) : ℝ × ℝ) s u (0, t) := by
  simpa using IsFloerTrajectory.strictAnti_contractibleLoopAction hω hωe hH hJ hJt hu hne

include hc in
/-- Every orbit of the translation flow meets the level `c`. -/
private theorem exists_translationFlow_eq {u : C(ℝ × ℝ, M)}
    (hu : u ∈ floerTrajectorySpace ω H J x₀ x₁) :
    ∃ s, contractibleLoopAction ω.val H (fun t ↦
      translationFlow ((1, 0) : ℝ × ℝ) s u (0, t)) = c := by
  have h := (IsFloerTrajectory.range_contractibleLoopAction hω hωe hH hHper hJ hJper hJt hJ₀ hu
    (ne_of_mem_Ioo_contractibleLoopAction hc)).symm ▸ hc
  simpa using h

/-- **The space of Floer trajectories is a product.** For a value `c` strictly between the actions
of `x₁` and `x₀` (so that `x₀ ≠ x₁`), the space of Floer trajectories from `x₀` to `x₁` is
homeomorphic to the product of `ℝ` with the trajectories whose loop at `s = 0` has action `c`. -/
noncomputable def floerTrajectorySpaceHomeomorphProd :
    floerTrajectorySpace ω H J x₀ x₁ ≃ₜ ℝ × ↥(floerTrajectorySpace ω H J x₀ x₁ ∩
      {u | contractibleLoopAction ω.val H (fun t ↦ u (0, t)) = c}) :=
  Flow.homeomorphProdLevelSlice isInvariant_translationFlow_floerTrajectorySpace
    (continuousOn_contractibleLoopAction_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ 0)
    (fun _ hu ↦ strictAnti_translationFlow hω hωe hH hJ hJt
      (ne_of_mem_Ioo_contractibleLoopAction hc) hu)
    (fun _ hu ↦ exists_translationFlow_eq hω hωe hH hHper hJ hJper hJt hJ₀ hc hu)

/-- The inverse of `floerTrajectorySpaceHomeomorphProd` translates a trajectory of the level slice
by the given time. -/
@[simp]
theorem coe_floerTrajectorySpaceHomeomorphProd_symm_apply
    (p : ℝ × ↥(floerTrajectorySpace ω H J x₀ x₁ ∩
      {u | contractibleLoopAction ω.val H (fun t ↦ u (0, t)) = c})) :
    ((floerTrajectorySpaceHomeomorphProd hω hωe hH hHper hJ hJper hJt hJ₀ hc).symm p :
      C(ℝ × ℝ, M)) = translationFlow ((1, 0) : ℝ × ℝ) p.1 p.2.val :=
  Flow.homeomorphProdLevelSlice_symm_apply _ _ _ _ p

/-- The real coordinate of a trajectory under `floerTrajectorySpaceHomeomorphProd` is minus the time
of the translation that brings the action of its loop at `s = 0` to `c`. -/
@[simp]
theorem floerTrajectorySpaceHomeomorphProd_fst (u : floerTrajectorySpace ω H J x₀ x₁) :
    (floerTrajectorySpaceHomeomorphProd hω hωe hH hHper hJ hJper hJt hJ₀ hc u).1 =
      -Flow.levelCrossingTime (translationFlow ((1, 0) : ℝ × ℝ))
        (fun u ↦ contractibleLoopAction ω.val H fun t ↦ u (0, t)) c u :=
  Flow.homeomorphProdLevelSlice_fst _ _ _ _ u

/-- The level-slice coordinate of a trajectory under `floerTrajectorySpaceHomeomorphProd` is its
translate whose loop at `s = 0` has action `c`. -/
@[simp]
theorem coe_floerTrajectorySpaceHomeomorphProd_snd (u : floerTrajectorySpace ω H J x₀ x₁) :
    ((floerTrajectorySpaceHomeomorphProd hω hωe hH hHper hJ hJper hJt hJ₀ hc u).2 :
      C(ℝ × ℝ, M)) =
      translationFlow ((1, 0) : ℝ × ℝ) (Flow.levelCrossingTime (translationFlow ((1, 0) : ℝ × ℝ))
        (fun u ↦ contractibleLoopAction ω.val H fun t ↦ u (0, t)) c u) u :=
  Flow.homeomorphProdLevelSlice_snd_coe _ _ _ _ u

/-- Under `floerTrajectorySpaceHomeomorphProd` the translations along `s` act by addition on the
real factor. -/
@[simp]
theorem floerTrajectorySpaceHomeomorphProd_translationFlow (s : ℝ)
    (u : floerTrajectorySpace ω H J x₀ x₁) :
    floerTrajectorySpaceHomeomorphProd hω hωe hH hHper hJ hJper hJt hJ₀ hc
        ((translationFlow ((1, 0) : ℝ × ℝ)).restrict
          isInvariant_translationFlow_floerTrajectorySpace s u) =
      (s + (floerTrajectorySpaceHomeomorphProd hω hωe hH hHper hJ hJper hJt hJ₀ hc u).1,
        (floerTrajectorySpaceHomeomorphProd hω hωe hH hHper hJ hJper hJt hJ₀ hc u).2) :=
  Flow.homeomorphProdLevelSlice_flow _ _ _ _ s u

/-- **The moduli space is a level slice.** For a value `c` strictly between the actions of `x₁` and
`x₀` (so that `x₀ ≠ x₁`), the space of Floer trajectories from `x₀` to `x₁` modulo translation is
homeomorphic to the space of trajectories whose loop at `s = 0` has action `c`. -/
noncomputable def floerModuliSpaceHomeomorph :
    FloerModuliSpace ω H J x₀ x₁ ≃ₜ ↥(floerTrajectorySpace ω H J x₀ x₁ ∩
      {u | contractibleLoopAction ω.val H (fun t ↦ u (0, t)) = c}) :=
  Flow.orbitQuotientHomeomorphLevelSlice isInvariant_translationFlow_floerTrajectorySpace
    (continuousOn_contractibleLoopAction_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ 0)
    (fun _ hu ↦ strictAnti_translationFlow hω hωe hH hJ hJt
      (ne_of_mem_Ioo_contractibleLoopAction hc) hu)
    (fun _ hu ↦ exists_translationFlow_eq hω hωe hH hHper hJ hJper hJt hJ₀ hc hu)

/-- The inverse of `floerModuliSpaceHomeomorph` sends a trajectory of the level slice to its
class. -/
@[simp]
theorem floerModuliSpaceHomeomorph_symm_apply
    (u : ↥(floerTrajectorySpace ω H J x₀ x₁ ∩
      {u | contractibleLoopAction ω.val H (fun t ↦ u (0, t)) = c})) :
    (floerModuliSpaceHomeomorph hω hωe hH hHper hJ hJper hJt hJ₀ hc).symm u =
      Quotient.mk _ ⟨u.val, u.property.1⟩ :=
  Flow.orbitQuotientHomeomorphLevelSlice_symm_apply _ _ _ _ u

/-- `floerModuliSpaceHomeomorph` sends the class of a trajectory `u` to a trajectory `v` of the
level slice exactly when `u` is a translate of `v`. -/
theorem floerModuliSpaceHomeomorph_mk_eq_iff (u : floerTrajectorySpace ω H J x₀ x₁)
    (v : ↥(floerTrajectorySpace ω H J x₀ x₁ ∩
      {u | contractibleLoopAction ω.val H (fun t ↦ u (0, t)) = c})) :
    floerModuliSpaceHomeomorph hω hωe hH hHper hJ hJper hJt hJ₀ hc (Quotient.mk _ u) = v ↔
      ∃ s : ℝ, translationFlow ((1, 0) : ℝ × ℝ) s v.val = u.val :=
  Flow.orbitQuotientHomeomorphLevelSlice_mk_eq_iff _ _ _ _ u v

/-- `floerModuliSpaceHomeomorph` sends the class of a trajectory to its translate whose loop at
`s = 0` has action `c`. -/
@[simp]
theorem coe_floerModuliSpaceHomeomorph_mk (u : floerTrajectorySpace ω H J x₀ x₁) :
    (floerModuliSpaceHomeomorph hω hωe hH hHper hJ hJper hJt hJ₀ hc (Quotient.mk _ u) :
      C(ℝ × ℝ, M)) =
      translationFlow ((1, 0) : ℝ × ℝ) (Flow.levelCrossingTime (translationFlow ((1, 0) : ℝ × ℝ))
        (fun u ↦ contractibleLoopAction ω.val H fun t ↦ u (0, t)) c u) u :=
  Flow.coe_orbitQuotientHomeomorphLevelSlice_mk _ _ _ _ u

include hne in
/-- **The translations act properly** on the space of Floer trajectories between two different
loops: the map `(c, u) ↦ (u(· + c, ·), u)` is proper. -/
theorem isProperMap_translationFlow_floerTrajectorySpace :
    IsProperMap fun p : ℝ × floerTrajectorySpace ω H J x₀ x₁ ↦
      ((translationFlow ((1, 0) : ℝ × ℝ)).restrict
        isInvariant_translationFlow_floerTrajectorySpace p.1 p.2, p.2) :=
  Flow.isProperMap_restrict_pair isInvariant_translationFlow_floerTrajectorySpace
    (continuousOn_contractibleLoopAction_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ 0)
    (fun _ hu ↦ strictAnti_translationFlow hω hωe hH hJ hJt hne hu)
    (c := (contractibleLoopAction ω.val H x₁ + contractibleLoopAction ω.val H x₀) / 2)
    fun _ hu ↦ by
      have h := IsFloerTrajectory.contractibleLoopAction_lt hω hωe hH hHper hJ hJper hJt hJ₀ hu hne
      exact exists_translationFlow_eq hω hωe hH hHper hJ hJper hJt hJ₀ ⟨by linarith, by linarith⟩ hu

/-- **Translates on a level of convergent trajectories converge.** Let trajectories `v a` from `x₀`
to `x₁` tend to a trajectory `g` from `y₀` to `y₁`, and let `c` lie strictly between the actions of
the ends of both. If `w a` is the translate of `v a` whose loop at `s = 0` has action `c`, then the
`w a` tend to the translate of `g` with this property. The ends `y₀`, `y₁` may differ from `x₀`,
`x₁`, as they do when the `v a` converge to a level of a broken trajectory. -/
theorem exists_tendsto_translationFlow_of_contractibleLoopAction_eq {y₀ y₁ : ℝ → M} {α : Type*}
    {l : Filter α} {v w : α → C(ℝ × ℝ, M)} {g : C(ℝ × ℝ, M)}
    (hc : c ∈ Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀))
    (hc' : c ∈ Ioo (contractibleLoopAction ω.val H y₁) (contractibleLoopAction ω.val H y₀))
    (hv : ∀ a, v a ∈ floerTrajectorySpace ω H J x₀ x₁) (hg : g ∈ floerTrajectorySpace ω H J y₀ y₁)
    (hlim : Tendsto v l (𝓝 g))
    (hw : ∀ a, contractibleLoopAction ω.val H (fun t ↦ w a (0, t)) = c ∧
      ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s (v a) = w a) :
    ∃ s, contractibleLoopAction ω.val H
        (fun t ↦ translationFlow ((1, 0) : ℝ × ℝ) s g (0, t)) = c ∧
      Tendsto w l (𝓝 (translationFlow ((1, 0) : ℝ × ℝ) s g)) := by
  set S := floerTrajectorySpace ω H J x₀ x₁ ∪ floerTrajectorySpace ω H J y₀ y₁
  set f := fun u : C(ℝ × ℝ, M) ↦ contractibleLoopAction ω.val H fun t ↦ u (0, t)
  -- The translates cross the level at times that depend continuously on the point of `S`.
  have hanti : ∀ u ∈ S, StrictAnti fun s ↦ f (translationFlow ((1, 0) : ℝ × ℝ) s u) :=
    fun u hu ↦ hu.elim
      (strictAnti_translationFlow hω hωe hH hJ hJt (ne_of_mem_Ioo_contractibleLoopAction hc))
      (strictAnti_translationFlow hω hωe hH hJ hJt (ne_of_mem_Ioo_contractibleLoopAction hc'))
  have hex : ∀ u ∈ S, ∃ s, f (translationFlow ((1, 0) : ℝ × ℝ) s u) = c := fun u hu ↦ hu.elim
    (exists_translationFlow_eq hω hωe hH hHper hJ hJper hJt hJ₀ hc)
    (exists_translationFlow_eq hω hωe hH hHper hJ hJper hJt hJ₀ hc')
  have hcont := Flow.continuousOn_levelCrossingTime
    (fun t ↦ (isInvariant_translationFlow_floerTrajectorySpace t).union_union
      (isInvariant_translationFlow_floerTrajectorySpace t))
    (fun u _ ↦ (continuousWithinAt_contractibleLoopAction_floerTrajectorySpace hω hωe hH hHper hJ
      hJper hJt hJ₀ u 0).union (continuousWithinAt_contractibleLoopAction_floerTrajectorySpace hω
        hωe hH hHper hJ hJper hJt hJ₀ u 0)) hanti hex
  have hgS : g ∈ S := .inr hg
  refine ⟨_, Flow.apply_flow_levelCrossingTime (hex g hgS), ?_⟩
  have hτ : Tendsto (fun a ↦ Flow.levelCrossingTime (translationFlow ((1, 0) : ℝ × ℝ)) f c (v a)) l
      (𝓝 (Flow.levelCrossingTime (translationFlow ((1, 0) : ℝ × ℝ)) f c g)) :=
    (hcont g hgS).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun a ↦ .inl (hv a)⟩)
  refine ((((translationFlow ((1, 0) : ℝ × ℝ)).continuous continuous_fst continuous_snd).tendsto
    (_, g)).comp (hτ.prodMk_nhds hlim)).congr fun a ↦ ?_
  obtain ⟨hwc, s, hs⟩ := hw a
  have hsτ := (Flow.eq_levelCrossingTime_iff (hanti _ (.inl (hv a))) (hex _ (.inl (hv a)))).2
    (show f (translationFlow ((1, 0) : ℝ × ℝ) s (v a)) = c from hs ▸ hwc)
  simp only [Function.comp_apply, ← hsτ, hs]

end Slice

/-- **The moduli space of Floer trajectories is metrizable**, in particular Hausdorff. -/
theorem metrizableSpace_floerModuliSpace : MetrizableSpace (FloerModuliSpace ω H J x₀ x₁) := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  rcases lt_or_ge (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀)
    with h | h
  · exact (floerModuliSpaceHomeomorph hω hωe hH hHper hJ hJper hJt hJ₀
      (nonempty_Ioo.2 h).some_mem).isEmbedding.metrizableSpace
  · have := (subsingleton_floerTrajectorySpace_of_le hω hωe hH hHper hJ hJper hJt hJ₀
      h).coe_sort
    have : Subsingleton (FloerModuliSpace ω H J x₀ x₁) := inferInstance
    infer_instance

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] hω hωe hH hHper hJ hJper
  hJt hJ₀ in
/-- If the translates of maps `u n` by `σ n`, composed with an embedding `e`, converge locally
uniformly to `e ∘ v`, then the translates converge to `v` in the compact-open topology. -/
private theorem tendsto_translationFlow_of_tendstoLocallyUniformly {F : Type*} [UniformSpace F]
    {e : M → F} (he : IsEmbedding e) {u : ℕ → C(ℝ × ℝ, M)} {σ : ℕ → ℝ} {v : C(ℝ × ℝ, M)}
    (h : TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u n (z + (σ n, 0))) (e ∘ v) atTop) :
    Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ n) (u n)) atTop (𝓝 v) := by
  let e' : C(M, F) := ⟨e, he.continuous⟩
  rw [(ContinuousMap.isEmbedding_postcomp e' he).tendsto_nhds_iff,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  convert h using 2 with n <;> ext z <;> simp [e']

section Nondegenerate

variable (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))

include hnd

/-- **Convergence to broken trajectories.** Suppose that all one-periodic orbits of `H` are
nondegenerate, and let `u k` be Floer trajectories from `x₀` to `x₁ ≠ x₀`. Then there are a
subsequence `u (φ n)`, orbits `x₀ = y 0, y 1, …, y (ℓ + 1) = x₁` of strictly decreasing action,
Floer trajectories `g j` from `y j` to `y (j + 1)`, and shifts `τ j n` with
`τ (j + 1) n - τ j n → ∞`, such that the translates of `u (φ n)` by `τ j n` converge to `g j` in the
compact-open topology. -/
theorem exists_subseq_forall_tendsto_translationFlow (hne : x₀ ≠ x₁) {u : ℕ → C(ℝ × ℝ, M)}
    (hu : ∀ k, u k ∈ floerTrajectorySpace ω H J x₀ x₁) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → C(ℝ × ℝ, M), ∃ y : Fin (ℓ + 2) → ℝ → M,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧
      StrictAnti (fun i ↦ contractibleLoopAction ω.val H (y i)) ∧
      (∀ j, g j ∈ floerTrajectorySpace ω H J (y j.castSucc) (y j.succ)) ∧
      (∀ j, Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (τ j n) (u (φ n))) atTop
        (𝓝 (g j))) ∧
      ∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop := by
  -- Sizes in `M` are measured through a Whitney embedding.
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  have hde' (p : M) : Injective (mvfderiv I e p) := injective_mvfderiv_iff.2 (hde p)
  obtain ⟨-, -, ⟨c, hc, hJc⟩, -⟩ :=
    hω.contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt
      (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJper he₁ hemb.injective hnd
  have hsm (k : ℕ) := (hu k).contMDiff hω hH hJ
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hy, hconv, hdiv, hg, hends⟩ :=
    hω.exists_subseq_forall_tendstoLocallyUniformly_comp_add_mem_periodicSolutions_of_isWeaklyExact
      hωe hH hHper hnd hJ hJper hJt hJ₀ he₁ hemb.injective hde' hc hJc hsm
      (fun k ↦ (hu k).apply_add_one) (fun k ↦ (hu k).isComplexLinearMap)
      (fun k ↦ (hu k).integrableOn) (fun k ↦ (hu k).exists_isCap)
      (fun k ↦ (hu k).exists_apply_ne hne)
      (fun k ↦ (hu k).tendstoUniformly_atBot hemb.continuous)
      (fun k ↦ (hu k).tendstoUniformly_atTop hemb.continuous)
  have hyc (i : Fin (ℓ + 2)) : Continuous (y i) := continuous_of_mem_periodicSolutions (hy i)
  choose hgsm hgper hgfl hgint hgns using hg
  -- Each level is a Floer trajectory between consecutive orbits.
  have hcap (j : Fin (ℓ + 1)) : ∃ w, IsCap I w fun t ↦ g j (0, t) :=
    (exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly hωe
      hH.continuous hemb.continuous hemb.injective (u := fun n ↦ u (φ n))
      (fun n ↦ (hsm (φ n)).of_le (by simp)) (fun n ↦ (hu (φ n)).apply_add_one)
      (fun n ↦ (hu (φ n)).exists_isCap) (hgsm j) (hgper j) (hconv j).1 (hconv j).2.2 0).1
  have hend {v : ℝ × ℝ → M} {l : Filter ℝ} {i : Fin (ℓ + 2)}
      (h : TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ y i) l) (t : ℝ) :
      Tendsto v (l ×ˢ 𝓝 t) (𝓝 (y i t)) :=
    hemb.isInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly h.tendstoLocallyUniformly
      (hyc i).continuousAt
  have hgT (j : Fin (ℓ + 1)) : IsFloerTrajectory ω H J (y j.castSucc) (y j.succ) (g j) :=
    { contMDiff_one := (hgsm j).of_le one_le_two
      apply_add_one := hgper j
      isComplexLinearMap := hgfl j
      integrableOn := hgint j
      exists_isCap := ⟨0, hcap j⟩
      tendsto_atBot := hend (hends j).1
      tendsto_atTop := hend (hends j).2 }
  refine ⟨φ, hφ, ℓ, τ, fun j ↦ ⟨g j, (hgsm j).continuous⟩, y, hy0, hyl,
    Fin.strictAnti_iff_succ_lt.2 fun j ↦ (hgT j).contractibleLoopAction_lt_of_exists_ne hω hωe hH
      hHper hJ hJper hJt hJ₀ (hgns j), hgT, fun j ↦ ?_, hdiv⟩
  exact tendsto_translationFlow_of_tendstoLocallyUniformly hemb.isEmbedding (hconv j).1

/-- **Compactness of the moduli space.** Suppose that all one-periodic orbits of `H` are
nondegenerate and that no contractible one of them has action strictly between those of `x₁` and
`x₀`. Then the space of Floer trajectories from `x₀` to `x₁` modulo translation is compact: a
sequence of trajectories cannot break, since it would break at an orbit of intermediate action. -/
theorem compactSpace_floerModuliSpace
    (hgap : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      (∃ w, IsCap I w x) → contractibleLoopAction ω.val H x ∉
        Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀)) :
    CompactSpace (FloerModuliSpace ω H J x₀ x₁) := by
  by_cases hne : x₀ = x₁
  · subst hne
    have := (subsingleton_floerTrajectorySpace_of_le hω hωe hH hHper hJ hJper hJt hJ₀
      (x₀ := x₀) le_rfl).coe_sort
    infer_instance
  have := metrizableSpace_floerModuliSpace hω hωe hH hHper hJ hJper hJt hJ₀ (x₀ := x₀) (x₁ := x₁)
  let := metrizableSpaceMetric (FloerModuliSpace ω H J x₀ x₁)
  refine compactSpace_iff_seqCompactSpace.2 ⟨fun q _ ↦ ?_⟩
  choose u hu using fun k ↦ Quotient.exists_rep (q k)
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hanti, hg, hconv, -⟩ :=
    exists_subseq_forall_tendsto_translationFlow hω hωe hH hHper hJ hJper hJt hJ₀ hnd hne
      fun k ↦ (u k).property
  -- A second level would start at an orbit of intermediate action.
  obtain rfl : ℓ = 0 := by
    by_contra hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ
    refine hgap (y (Fin.succ 0)) ((hg 0).right_mem_periodicSolutions hω hH hHper hJ hJper hJt)
      ((hg 0).exists_isCap_right hω hH hHper hJ hJper hJt) ⟨?_, ?_⟩
    · rw [← hyl]
      exact hanti (by simp [Fin.lt_def])
    · rw [← hy0]
      exact hanti (by simp)
  have hg₀ : g 0 ∈ floerTrajectorySpace ω H J x₀ x₁ := by simpa [← hy0, ← hyl] using hg 0
  refine ⟨Quotient.mk _ ⟨g 0, hg₀⟩, mem_univ _, φ, hφ, ?_⟩
  -- Translating a representative does not change its class.
  have hq (n : ℕ) : q (φ n) = Quotient.mk _ ((translationFlow ((1, 0) : ℝ × ℝ)).restrict
      isInvariant_translationFlow_floerTrajectorySpace (τ 0 n) (u (φ n))) := by
    rw [← hu, Flow.quotient_mk_restrict_apply]
  simp only [Function.comp_def, hq]
  exact (continuous_quotient_mk'.tendsto _).comp (tendsto_subtype_rng.2 (hconv 0))

/-- Under the hypotheses of `compactSpace_floerModuliSpace`, the Floer trajectories from `x₀` to
`x₁` whose loop at `s = 0` has a given action `c` strictly between those of `x₁` and `x₀` form a
compact set in the compact-open topology. -/
theorem isCompact_floerTrajectorySpace_inter
    (hgap : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      (∃ w, IsCap I w x) → contractibleLoopAction ω.val H x ∉
        Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀)) {c : ℝ}
    (hc : c ∈ Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀)) :
    IsCompact (floerTrajectorySpace ω H J x₀ x₁ ∩
      {u | contractibleLoopAction ω.val H (fun t ↦ u (0, t)) = c}) := by
  have := compactSpace_floerModuliSpace hω hωe hH hHper hJ hJper hJt hJ₀ hnd hgap
  exact isCompact_iff_compactSpace.2
    (floerModuliSpaceHomeomorph hω hωe hH hHper hJ hJper hJt hJ₀ hc).compactSpace

end Nondegenerate

/-! ### Limits of Floer trajectories -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] hω hωe hH hHper hJ hJper hJt
  hJ₀ in
/-- The limits of Floer trajectories have period one in `t`. -/
theorem apply_add_one_of_mem_closure_floerTrajectorySpace {v : C(ℝ × ℝ, M)}
    (hv : v ∈ closure (floerTrajectorySpace ω H J x₀ x₁)) (s t : ℝ) :
    v (s, t + 1) = v (s, t) :=
  closure_minimal (t := {v : C(ℝ × ℝ, M) | v (s, t + 1) = v (s, t)})
    (fun _ hu ↦ (mem_floerTrajectorySpace.1 hu).apply_add_one s t)
    (isClosed_eq (continuous_eval_const _) (continuous_eval_const _)) hv

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] hω hωe hH hHper hJ hJper
  hJt hJ₀ in
/-- Limits of translates of Floer trajectories lie in the closure of the space of trajectories. -/
theorem mem_closure_of_tendsto_translationFlow {u : ℕ → C(ℝ × ℝ, M)}
    (hu : ∀ k, IsFloerTrajectory ω H J x₀ x₁ (u k)) {σ : ℕ → ℝ} {v : C(ℝ × ℝ, M)}
    (hv : Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ n) (u n)) atTop (𝓝 v)) :
    v ∈ closure (floerTrajectorySpace ω H J x₀ x₁) :=
  mem_closure_of_tendsto hv (.of_forall fun n ↦
    isInvariant_translationFlow_floerTrajectorySpace (σ n) (mem_floerTrajectorySpace.2 (hu n)))

/-- Along a subsequence, Floer trajectories from `x₀` to `x₁` converge in the compact-open topology.
The limit is a `C²` solution of the Floer equation with contractible loops, not necessarily between
the same orbits. -/
private theorem exists_subseq_tendsto_of_mem_floerTrajectorySpace {u : ℕ → C(ℝ × ℝ, M)}
    (hu : ∀ k, IsFloerTrajectory ω H J x₀ x₁ (u k)) :
    ∃ (v : C(ℝ × ℝ, M)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (v z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z).toLinearMap) ∧
      ∃ w, IsCap I w fun t ↦ v (0, t) := by
  obtain ⟨v, φ, hφ, ⟨N, e, he, hconv⟩, -, hv, hvper, hvfl, hcap, -⟩ :=
    exists_subseq_tendsto_comp_add hω hωe hH hHper hJ hJper hJt hJ₀ hu
      (fun k ↦ ((hu k).setIntegral_floerEnergyDensity hω hωe hH hHper hJ hJper hJt hJ₀).le) 0
  refine ⟨⟨v, hv.continuous⟩, φ, hφ, ?_, hv, hvper, hvfl, hcap 0⟩
  simpa [Function.comp_def] using tendsto_translationFlow_of_tendstoLocallyUniformly he
    (u := fun n ↦ u (φ n)) (v := ⟨v, hv.continuous⟩) hconv

/-- **The space of Floer trajectories is relatively compact** in `C(ℝ × ℝ, M)`: its closure, for the
compact-open topology, is compact. The points of the closure need not be trajectories from `x₀` to
`x₁`, since trajectories may break. -/
theorem isCompact_closure_floerTrajectorySpace :
    IsCompact (closure (floerTrajectorySpace ω H J x₀ x₁)) := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  refine isCompact_closure_of_forall_exists_tendsto_subseq fun u hu ↦ ?_
  obtain ⟨v, φ, hφ, hlim, -⟩ :=
    exists_subseq_tendsto_of_mem_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ fun k ↦
      mem_floerTrajectorySpace.1 (hu k)
  exact ⟨v, φ, hφ, hlim⟩

/-- **Limits of Floer trajectories are stationary, or the action drops strictly along them.** Let
`v` be a limit of Floer trajectories from `x₀` to `x₁` in the compact-open topology. Then `v` is the
stationary cylinder over a contractible one-periodic orbit of `H`, or the action is strictly
antitone along `v`. -/
theorem stationary_or_strictAnti_of_mem_closure_floerTrajectorySpace {v : C(ℝ × ℝ, M)}
    (hv : v ∈ closure (floerTrajectorySpace ω H J x₀ x₁)) :
    ((∀ s t, v (s, t) = v (0, t)) ∧
      (fun t ↦ v (0, t)) ∈
        contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∨
      StrictAnti fun s ↦ contractibleLoopAction ω.val H fun t ↦ v (s, t) := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hv
  obtain ⟨v', φ, hφ, hv', hvC, hper, hfl, hcap⟩ :=
    exists_subseq_tendsto_of_mem_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ fun k ↦
      mem_floerTrajectorySpace.1 (hu k)
  obtain rfl := tendsto_nhds_unique hv' (hlim.comp hφ.tendsto_atTop)
  rw [or_iff_not_imp_right]
  intro hanti
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 1) (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α
  rw [hω.strictAnti_contractibleLoopAction_iff hωe (hH.of_le (by norm_num)) hJt
    (fun α ↦ (hcyl α).1) (fun α ↦ (hcyl α).2) hvC hper hfl ⟨0, hcap⟩] at hanti
  push Not at hanti
  exact ⟨hanti, (mem_contractiblePeriodicSolutions_iff_exists_isCap
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH)
    (mem_periodicSolutions_of_forall_apply_eq (hvC.mdifferentiable two_ne_zero) hper hfl
      hanti)).2 hcap⟩

end Closed

end TauCeti.SmoothTwoForm
