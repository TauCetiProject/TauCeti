/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Exact
import TauCeti.Data.Fin.StrictAnti
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.CompactSet
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact.Breaking
import TauCeti.Geometry.Symplectic.Floer.UniqueContinuation.Stationary
import TauCeti.Order.Interval.Set.Basic
import TauCeti.Topology.Order.IntermediateValue

/-!
# Moduli spaces of Floer trajectories in an exact symplectic manifold

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, which need not be compact, `H` a
smooth time-dependent Hamiltonian and `J_t` a smooth family of almost complex structures tamed by
`ω`. This file studies the space of Floer trajectories from a loop `x₀` to a loop `x₁`
(`TauCeti.SmoothTwoForm.freeLoopFloerTrajectorySpace`) and its quotient by the translations
(`TauCeti.SmoothTwoForm.FreeLoopFloerModuliSpace`), when all these trajectories have values in one
compact set `Q ⊆ M`; the results on a single trajectory need no such `Q`. In the completion of a
Liouville domain the maximum principle provides such a `Q`. The loops need not be contractible, and
the action

`A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt`

(`TauCeti.exactLoopAction`) controls the trajectories.

* **Ends.** The loops `x₀` and `x₁` of a trajectory are one-periodic orbits, the action of `u(s, ·)`
  tends to `A_H(x₀)` and `A_H(x₁)`, and the energy of `u` is the difference `A_H(x₀) - A_H(x₁)`.
  Neither finite energy nor nondegenerate orbits are assumed. All this follows from the compactness
  of the space of Floer cylinders in a compact set containing the values of `u`
  (`TauCeti.SmoothTwoForm.IsFreeLoopFloerTrajectory.exists_isCompact_forall_mem`): the translates
  of `u` converge in it to the stationary cylinders over `x₀` and `x₁`.
* **Level slices.** If `x₀ ≠ x₁`, the action decreases strictly along a trajectory and takes exactly
  the values strictly between `A_H(x₁)` and `A_H(x₀)`. For such a value `c`, the space of
  trajectories is the product of `ℝ` with the trajectories whose loop at `s = 0` has action `c`, and
  the moduli space is homeomorphic to this level slice. So it is metrizable, and the translations
  act properly.
* **Compactness.** If the one-periodic orbits in `Q` are isolated, a sequence of trajectories from
  `x₀` to `x₁ ≠ x₀` has a subsequence converging, after translations, to a broken trajectory
  through orbits in `Q` of decreasing action. If no orbit in `Q` has action strictly between
  `A_H(x₁)` and `A_H(x₀)`, the moduli space is compact.

No transversality is assumed: these statements concern the zero set of the Floer equation as a
topological space, not as a manifold.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `freeLoopFloerTrajectorySpaceHomeomorphProd`: the space of trajectories is `ℝ` times a level
  slice.
* `freeLoopFloerModuliSpaceHomeomorph`: the moduli space is homeomorphic to a level slice.

## Main results

* `IsFreeLoopFloerTrajectory.left_mem_periodicSolutions`,
  `IsFreeLoopFloerTrajectory.right_mem_periodicSolutions`: the ends are one-periodic orbits.
* `IsFreeLoopFloerTrajectory.lintegral_floerEnergyDensity`: the energy identity.
* `IsFloerCylinder.strictAnti_exactLoopAction`: the action decreases strictly along a cylinder that
  depends on `s`.
* `IsFreeLoopFloerTrajectory.range_exactLoopAction`: its values along a trajectory.
* `freeLoopFloerTrajectorySpace_self`: the only trajectory from an orbit to itself is stationary.
* `isProperMap_translationFlow_freeLoopFloerTrajectorySpace`: the translations act properly.
* `exists_tendsto_translationFlow_of_exactLoopAction_eq`: the translates on a level of convergent
  trajectories converge.
* `metrizableSpace_freeLoopFloerModuliSpace`: the moduli space is metrizable.
* `exists_subseq_forall_tendsto_translationFlow_freeLoop`: convergence to broken trajectories.
* `compactSpace_freeLoopFloerModuliSpace`: compactness under a gap in the action.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the spaces of connecting trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the energy identity, and Lecture 3, on compactness up to
  breaking.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Floer trajectories in the completion of a Liouville domain).
-/

public section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {ω : SmoothTwoForm I M}
  {α : SmoothForm I M ℝ 1} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M} {x₀ x₁ : ℝ → M}

section Exact

variable (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
  (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
    (univ ×ˢ (extChartAt I β).target))
  (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))

/-! ### The action along one trajectory -/

include hω hα hH hJ hJt

/-- **The action decreases strictly along a Floer cylinder that depends on `s`**: if it took the
same value at two heights, the energy between them would vanish, and the cylinder would be
stationary by unique continuation. -/
theorem IsFloerCylinder.strictAnti_exactLoopAction {u : ℝ × ℝ → M} (hu : IsFloerCylinder ω H J u)
    (hns : ∃ s t, u (s, t) ≠ u (0, t)) :
    StrictAnti fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t) := by
  have hcyl (β : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 1) (hH.of_le (by norm_num)) (fun β ↦ (hJ β).of_le (by norm_num)) β
  intro a b hab
  -- The energy over `[a, b] × [0, 1]` is nonnegative, and it is the drop of the action.
  have hE := hω.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq hα (hH.of_le (by norm_num))
    ((hu.contMDiff hω hH hJ).of_le (by simp)) (fun z ↦ hu.apply_add_one z.1 z.2) hab.le
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z (_ : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) ↦
      hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) (hJt z.2 (u z))
        (isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hu.isComplexLinearMap z))
  simp only [exactLoopAction_def]
  by_contra! hle
  obtain ⟨s, t, hst⟩ := hns
  exact hst (hω.forall_apply_eq_of_setIntegral_floerEnergyDensity_eq_zero (hH.of_le (by norm_num))
    hJt (fun β ↦ (hcyl β).1) (fun β ↦ (hcyl β).2) hu.contMDiff_one hu.isComplexLinearMap hab
    (by linarith) s t)

include hQ in
/-- Let `u` be a Floer cylinder with values in `Q` whose loops converge pointwise to `x` along a
filter `l` of heights invariant under translation. Then `x` is a one-periodic orbit and the action
of the loops of `u` tends to that of `x`. -/
private theorem mem_periodicSolutions_and_tendsto_exactLoopAction {u : ℝ × ℝ → M}
    (hu : IsFloerCylinder ω H J u) (huQ : ∀ z, u z ∈ Q) {l : Filter ℝ} [l.NeBot]
    (hl : ∀ s : ℝ, Tendsto (fun c ↦ s + c) l l) {x : ℝ → M}
    (hx : ∀ t, Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t))) :
    x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
      Tendsto (fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t)) l
        (𝓝 (exactLoopAction α.val H x)) := by
  let u' : C(ℝ × ℝ, M) := ⟨u, hu.contMDiff_one.continuous⟩
  have hu' : u' ∈ floerCylinderSpace ω H J Q := mem_floerCylinderSpace.2 ⟨hu, huQ⟩
  obtain ⟨v, hv, hvx, hlim⟩ :=
    hω.exists_tendsto_translationFlow_floerCylinderSpace hα hQ hH hJ hJt hu' hl hx
  have hvc := (mem_floerCylinderSpace.1 hv).1
  have hv0 : (fun t ↦ v (0, t)) = x := funext fun t ↦ hvx (0, t)
  constructor
  · rw [← hv0]
    exact mem_periodicSolutions_of_forall_apply_eq
      (hvc.contMDiff_one.mdifferentiable one_ne_zero) hvc.apply_add_one hvc.isComplexLinearMap
      fun s t ↦ (hvx (s, t)).trans (hvx (0, t)).symm
  · have h := (hω.continuousOn_exactLoopAction_floerCylinderSpace hα hQ hH hJ hJt 0 v
      hv).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun c ↦
        isInvariant_translationFlow_floerCylinderSpace c hu'⟩)
    rw [hv0] at h
    exact h.congr fun c ↦ by simp [u']

namespace IsFreeLoopFloerTrajectory

variable {u : ℝ × ℝ → M} (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u)

include hu

/-- The start of a Floer trajectory is a one-periodic orbit, and the action of the loops tends to
its action as `s → -∞`. -/
private theorem mem_periodicSolutions_and_tendsto_exactLoopAction_atBot :
    x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
      Tendsto (fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t)) atBot
        (𝓝 (exactLoopAction α.val H x₀)) :=
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace G M
  have ⟨_, hK, huK⟩ := hu.exists_isCompact_forall_mem
  mem_periodicSolutions_and_tendsto_exactLoopAction hω hα hK hH hJ hJt hu.toIsFloerCylinder huK
    (fun s ↦ tendsto_atBot_add_const_left _ s tendsto_id) hu.tendsto_apply_atBot

/-- The end of a Floer trajectory is a one-periodic orbit, and the action of the loops tends to its
action as `s → ∞`. -/
private theorem mem_periodicSolutions_and_tendsto_exactLoopAction_atTop :
    x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
      Tendsto (fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t)) atTop
        (𝓝 (exactLoopAction α.val H x₁)) :=
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace G M
  have ⟨_, hK, huK⟩ := hu.exists_isCompact_forall_mem
  mem_periodicSolutions_and_tendsto_exactLoopAction hω hα hK hH hJ hJt hu.toIsFloerCylinder huK
    (fun s ↦ tendsto_atTop_add_const_left _ s tendsto_id) hu.tendsto_apply_atTop

/-- A Floer trajectory starts at a one-periodic orbit. -/
theorem left_mem_periodicSolutions :
    x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  (hu.mem_periodicSolutions_and_tendsto_exactLoopAction_atBot hω hα hH hJ hJt).1

/-- A Floer trajectory ends at a one-periodic orbit. -/
theorem right_mem_periodicSolutions :
    x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  (hu.mem_periodicSolutions_and_tendsto_exactLoopAction_atTop hω hα hH hJ hJt).1

/-- The action of the loops of a Floer trajectory tends to the action of `x₀` as `s → -∞`. -/
theorem tendsto_exactLoopAction_atBot :
    Tendsto (fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t)) atBot
      (𝓝 (exactLoopAction α.val H x₀)) :=
  (hu.mem_periodicSolutions_and_tendsto_exactLoopAction_atBot hω hα hH hJ hJt).2

/-- The action of the loops of a Floer trajectory tends to the action of `x₁` as `s → ∞`. -/
theorem tendsto_exactLoopAction_atTop :
    Tendsto (fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t)) atTop
      (𝓝 (exactLoopAction α.val H x₁)) :=
  (hu.mem_periodicSolutions_and_tendsto_exactLoopAction_atTop hω hα hH hJ hJt).2

/-- **The energy identity.** The energy of a Floer trajectory from `x₀` to `x₁` is the difference
`A_H(x₀) - A_H(x₁)` of the actions of its ends. In particular it is finite. -/
theorem lintegral_floerEnergyDensity :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (exactLoopAction α.val H x₀ - exactLoopAction α.val H x₁) :=
  hω.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq hα (hH.of_le (by simp))
    ((hu.contMDiff hω hH hJ).of_le (by simp)) (fun z ↦ hu.apply_add_one z.1 z.2) _
    (fun z _ ↦ hJt z.2 (u z))
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hu.isComplexLinearMap z))
    (by simpa only [exactLoopAction_def] using hu.tendsto_exactLoopAction_atBot hω hα hH hJ hJt)
    (by simpa only [exactLoopAction_def] using hu.tendsto_exactLoopAction_atTop hω hα hH hJ hJt)

/-- The action drops strictly from the start to the end of a Floer trajectory that depends on
`s`. -/
theorem exactLoopAction_lt_of_exists_ne (hns : ∃ s t, u (s, t) ≠ u (0, t)) :
    exactLoopAction α.val H x₁ < exactLoopAction α.val H x₀ :=
  have h := hu.strictAnti_exactLoopAction hω hα hH hJ hJt hns
  (h.lt_of_tendsto (hu.tendsto_exactLoopAction_atTop hω hα hH hJ hJt) 0).trans
    (h.gt_of_tendsto (hu.tendsto_exactLoopAction_atBot hω hα hH hJ hJt) 0)

/-- The action drops strictly from the start to the end of a Floer trajectory between different
loops. -/
theorem exactLoopAction_lt (hne : x₀ ≠ x₁) :
    exactLoopAction α.val H x₁ < exactLoopAction α.val H x₀ :=
  hu.exactLoopAction_lt_of_exists_ne hω hα hH hJ hJt (hu.exists_apply_ne hne)

/-- Along a Floer trajectory between different loops, the action takes exactly the values strictly
between the actions of the ends. -/
theorem range_exactLoopAction (hne : x₀ ≠ x₁) :
    (range fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t)) =
      Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀) := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace G M
  obtain ⟨K, hK, huK⟩ := hu.exists_isCompact_forall_mem
  -- The action is continuous in the height, since the translates depend continuously on it.
  have hcont : Continuous fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t) := by
    let u' : C(ℝ × ℝ, M) := ⟨u, hu.contMDiff_one.continuous⟩
    have hu' : u' ∈ floerCylinderSpace ω H J K := mem_floerCylinderSpace (u := u') hu huK
    exact ((hω.continuousOn_exactLoopAction_floerCylinderSpace hα hK hH hJ hJt 0).comp_continuous
      ((translationFlow ((1, 0) : ℝ × ℝ)).continuous continuous_id continuous_const) fun s ↦
        isInvariant_translationFlow_floerCylinderSpace s hu').congr fun s ↦ by simp [u']
  exact (hu.strictAnti_exactLoopAction hω hα hH hJ hJt
    (hu.exists_apply_ne hne)).range_eq_Ioo_of_tendsto hcont
    (hu.tendsto_exactLoopAction_atBot hω hα hH hJ hJt)
    (hu.tendsto_exactLoopAction_atTop hω hα hH hJ hJt)

end IsFreeLoopFloerTrajectory

/-- There is at most one Floer trajectory from `x₀` to `x₁` when `A_H(x₀) ≤ A_H(x₁)`, since the
action would drop along a trajectory that depends on `s`. -/
theorem subsingleton_freeLoopFloerTrajectorySpace_of_le
    (h : exactLoopAction α.val H x₀ ≤ exactLoopAction α.val H x₁) :
    (freeLoopFloerTrajectorySpace ω H J x₀ x₁).Subsingleton := by
  have key {u : C(ℝ × ℝ, M)} (hu : u ∈ freeLoopFloerTrajectorySpace ω H J x₀ x₁) :
      ⇑u = fun z ↦ x₀ z.2 := by
    have hu := mem_freeLoopFloerTrajectorySpace.1 hu
    refine (hu.eq_of_forall_apply_eq ?_).2
    by_contra! hns
    exact (hu.exactLoopAction_lt_of_exists_ne hω hα hH hJ hJt hns).not_ge h
  exact fun u hu v hv ↦ DFunLike.coe_injective ((key hu).trans (key hv).symm)

/-- The only Floer trajectory from a one-periodic orbit `x` to itself is the stationary cylinder
`(s, t) ↦ x t`. -/
theorem freeLoopFloerTrajectorySpace_self (x : C(ℝ, M))
    (hx : ⇑x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    freeLoopFloerTrajectorySpace ω H J x x = {x.comp ContinuousMap.snd} :=
  (subsingleton_freeLoopFloerTrajectorySpace_of_le hω hα hH hJ hJt
    le_rfl).eq_singleton_of_mem (mem_freeLoopFloerTrajectorySpace.2
      (isFreeLoopFloerTrajectory_comp_snd hω (hH.of_le (by norm_num)) hx))

/-! ### The space of trajectories and the moduli space

From here on all Floer trajectories from `x₀` to `x₁` have values in the compact set `Q`. -/

variable (huQ : ∀ u, IsFreeLoopFloerTrajectory ω H J x₀ x₁ u → ∀ z, u z ∈ Q)

include hQ huQ

/-- **The action is continuous on the space of Floer trajectories**, for the compact-open topology:
the action of the loop `u(s, ·)` at any height `s` depends continuously on the trajectory `u`. -/
theorem continuousOn_exactLoopAction_freeLoopFloerTrajectorySpace (s : ℝ) :
    ContinuousOn (fun u : C(ℝ × ℝ, M) ↦ exactLoopAction α.val H fun t ↦ u (s, t))
      (freeLoopFloerTrajectorySpace ω H J x₀ x₁) :=
  (hω.continuousOn_exactLoopAction_floerCylinderSpace hα hQ hH hJ hJt s).mono
    (freeLoopFloerTrajectorySpace_subset_floerCylinderSpace fun u hu ↦
      huQ u (mem_freeLoopFloerTrajectorySpace.1 hu))

section Slice

variable (hne : x₀ ≠ x₁) {c : ℝ}
  (hc : c ∈ Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀))

omit hQ huQ in
include hne in
/-- The action of the loop at `s = 0` decreases strictly along the translation flow. -/
private theorem strictAnti_translationFlow {u : C(ℝ × ℝ, M)}
    (hu : u ∈ freeLoopFloerTrajectorySpace ω H J x₀ x₁) :
    StrictAnti fun s ↦ exactLoopAction α.val H fun t ↦
      translationFlow ((1, 0) : ℝ × ℝ) s u (0, t) := by
  have hu := mem_freeLoopFloerTrajectorySpace.1 hu
  simpa using hu.strictAnti_exactLoopAction hω hα hH hJ hJt (hu.exists_apply_ne hne)

omit hQ huQ in
include hc in
/-- Every orbit of the translation flow meets the level `c`. -/
private theorem exists_translationFlow_eq {u : C(ℝ × ℝ, M)}
    (hu : u ∈ freeLoopFloerTrajectorySpace ω H J x₀ x₁) :
    ∃ s, exactLoopAction α.val H (fun t ↦
      translationFlow ((1, 0) : ℝ × ℝ) s u (0, t)) = c := by
  have hu := mem_freeLoopFloerTrajectorySpace.1 hu
  have h := (hu.range_exactLoopAction hω hα hH hJ hJt (ne_of_mem_Ioo_apply hc)).symm ▸ hc
  simpa using h

/-- **The space of Floer trajectories is a product.** For a value `c` strictly between the actions
of `x₁` and `x₀` (so that `x₀ ≠ x₁`), the space of Floer trajectories from `x₀` to `x₁` is
homeomorphic to the product of `ℝ` with the trajectories whose loop at `s = 0` has action `c`. -/
noncomputable def freeLoopFloerTrajectorySpaceHomeomorphProd :
    freeLoopFloerTrajectorySpace ω H J x₀ x₁ ≃ₜ ℝ × ↥(freeLoopFloerTrajectorySpace ω H J x₀ x₁ ∩
      {u | exactLoopAction α.val H (fun t ↦ u (0, t)) = c}) :=
  Flow.homeomorphProdLevelSlice isInvariant_translationFlow_freeLoopFloerTrajectorySpace
    (continuousOn_exactLoopAction_freeLoopFloerTrajectorySpace hω hα hQ hH hJ hJt huQ 0)
    (fun _ hu ↦ strictAnti_translationFlow hω hα hH hJ hJt (ne_of_mem_Ioo_apply hc) hu)
    (fun _ hu ↦ exists_translationFlow_eq hω hα hH hJ hJt hc hu)

/-- The inverse of `freeLoopFloerTrajectorySpaceHomeomorphProd` translates a trajectory of the level
slice by the given time. -/
@[simp]
theorem coe_freeLoopFloerTrajectorySpaceHomeomorphProd_symm_apply
    (p : ℝ × ↥(freeLoopFloerTrajectorySpace ω H J x₀ x₁ ∩
      {u | exactLoopAction α.val H (fun t ↦ u (0, t)) = c})) :
    ((freeLoopFloerTrajectorySpaceHomeomorphProd hω hα hQ hH hJ hJt huQ hc).symm p :
      C(ℝ × ℝ, M)) = translationFlow ((1, 0) : ℝ × ℝ) p.1 p.2.val :=
  Flow.homeomorphProdLevelSlice_symm_apply _ _ _ _ p

/-- The real coordinate of a trajectory under `freeLoopFloerTrajectorySpaceHomeomorphProd` is minus
the time of the translation that brings the action of its loop at `s = 0` to `c`. -/
@[simp]
theorem freeLoopFloerTrajectorySpaceHomeomorphProd_fst
    (u : freeLoopFloerTrajectorySpace ω H J x₀ x₁) :
    (freeLoopFloerTrajectorySpaceHomeomorphProd hω hα hQ hH hJ hJt huQ hc u).1 =
      -Flow.levelCrossingTime (translationFlow ((1, 0) : ℝ × ℝ))
        (fun u ↦ exactLoopAction α.val H fun t ↦ u (0, t)) c u :=
  Flow.homeomorphProdLevelSlice_fst _ _ _ _ u

/-- The level-slice coordinate of a trajectory under `freeLoopFloerTrajectorySpaceHomeomorphProd` is
its translate whose loop at `s = 0` has action `c`. -/
@[simp]
theorem coe_freeLoopFloerTrajectorySpaceHomeomorphProd_snd
    (u : freeLoopFloerTrajectorySpace ω H J x₀ x₁) :
    ((freeLoopFloerTrajectorySpaceHomeomorphProd hω hα hQ hH hJ hJt huQ hc u).2 :
      C(ℝ × ℝ, M)) =
      translationFlow ((1, 0) : ℝ × ℝ) (Flow.levelCrossingTime (translationFlow ((1, 0) : ℝ × ℝ))
        (fun u ↦ exactLoopAction α.val H fun t ↦ u (0, t)) c u) u :=
  Flow.homeomorphProdLevelSlice_snd_coe _ _ _ _ u

/-- In the coordinates of `freeLoopFloerTrajectorySpaceHomeomorphProd`, translating a trajectory by
`s` adds `s` to the real coordinate and leaves the level-slice coordinate unchanged. -/
@[simp]
theorem freeLoopFloerTrajectorySpaceHomeomorphProd_translationFlow (s : ℝ)
    (u : freeLoopFloerTrajectorySpace ω H J x₀ x₁) :
    freeLoopFloerTrajectorySpaceHomeomorphProd hω hα hQ hH hJ hJt huQ hc
        ((translationFlow ((1, 0) : ℝ × ℝ)).restrict
          isInvariant_translationFlow_freeLoopFloerTrajectorySpace s u) =
      (s + (freeLoopFloerTrajectorySpaceHomeomorphProd hω hα hQ hH hJ hJt huQ hc u).1,
        (freeLoopFloerTrajectorySpaceHomeomorphProd hω hα hQ hH hJ hJt huQ hc u).2) :=
  Flow.homeomorphProdLevelSlice_flow _ _ _ _ s u

/-- **The moduli space is a level slice.** For a value `c` strictly between the actions of `x₁` and
`x₀` (so that `x₀ ≠ x₁`), the space of Floer trajectories from `x₀` to `x₁` modulo translation is
homeomorphic to the space of trajectories whose loop at `s = 0` has action `c`. -/
noncomputable def freeLoopFloerModuliSpaceHomeomorph :
    FreeLoopFloerModuliSpace ω H J x₀ x₁ ≃ₜ ↥(freeLoopFloerTrajectorySpace ω H J x₀ x₁ ∩
      {u | exactLoopAction α.val H (fun t ↦ u (0, t)) = c}) :=
  Flow.orbitQuotientHomeomorphLevelSlice isInvariant_translationFlow_freeLoopFloerTrajectorySpace
    (continuousOn_exactLoopAction_freeLoopFloerTrajectorySpace hω hα hQ hH hJ hJt huQ 0)
    (fun _ hu ↦ strictAnti_translationFlow hω hα hH hJ hJt (ne_of_mem_Ioo_apply hc) hu)
    (fun _ hu ↦ exists_translationFlow_eq hω hα hH hJ hJt hc hu)

/-- The inverse of `freeLoopFloerModuliSpaceHomeomorph` sends a trajectory of the level slice to its
class. -/
@[simp]
theorem freeLoopFloerModuliSpaceHomeomorph_symm_apply
    (u : ↥(freeLoopFloerTrajectorySpace ω H J x₀ x₁ ∩
      {u | exactLoopAction α.val H (fun t ↦ u (0, t)) = c})) :
    (freeLoopFloerModuliSpaceHomeomorph hω hα hQ hH hJ hJt huQ hc).symm u =
      Quotient.mk _ ⟨u.val, u.property.1⟩ :=
  Flow.orbitQuotientHomeomorphLevelSlice_symm_apply _ _ _ _ u

/-- `freeLoopFloerModuliSpaceHomeomorph` sends the class of a trajectory `u` to a trajectory `v` of
the level slice exactly when `u` is a translate of `v`. -/
theorem freeLoopFloerModuliSpaceHomeomorph_mk_eq_iff
    (u : freeLoopFloerTrajectorySpace ω H J x₀ x₁)
    (v : ↥(freeLoopFloerTrajectorySpace ω H J x₀ x₁ ∩
      {u | exactLoopAction α.val H (fun t ↦ u (0, t)) = c})) :
    freeLoopFloerModuliSpaceHomeomorph hω hα hQ hH hJ hJt huQ hc (Quotient.mk _ u) = v ↔
      ∃ s : ℝ, translationFlow ((1, 0) : ℝ × ℝ) s v.val = u.val :=
  Flow.orbitQuotientHomeomorphLevelSlice_mk_eq_iff _ _ _ _ u v

/-- `freeLoopFloerModuliSpaceHomeomorph` sends the class of a trajectory to its translate whose loop
at `s = 0` has action `c`. -/
@[simp]
theorem coe_freeLoopFloerModuliSpaceHomeomorph_mk
    (u : freeLoopFloerTrajectorySpace ω H J x₀ x₁) :
    (freeLoopFloerModuliSpaceHomeomorph hω hα hQ hH hJ hJt huQ hc (Quotient.mk _ u) :
      C(ℝ × ℝ, M)) =
      translationFlow ((1, 0) : ℝ × ℝ) (Flow.levelCrossingTime (translationFlow ((1, 0) : ℝ × ℝ))
        (fun u ↦ exactLoopAction α.val H fun t ↦ u (0, t)) c u) u :=
  Flow.coe_orbitQuotientHomeomorphLevelSlice_mk _ _ _ _ u

include hne in
/-- **The translations act properly** on the space of Floer trajectories between two different
loops: the map `(c, u) ↦ (u(· + c, ·), u)` is proper. -/
theorem isProperMap_translationFlow_freeLoopFloerTrajectorySpace :
    IsProperMap fun p : ℝ × freeLoopFloerTrajectorySpace ω H J x₀ x₁ ↦
      ((translationFlow ((1, 0) : ℝ × ℝ)).restrict
        isInvariant_translationFlow_freeLoopFloerTrajectorySpace p.1 p.2, p.2) :=
  Flow.isProperMap_restrict_pair isInvariant_translationFlow_freeLoopFloerTrajectorySpace
    (continuousOn_exactLoopAction_freeLoopFloerTrajectorySpace hω hα hQ hH hJ hJt huQ 0)
    (fun _ hu ↦ strictAnti_translationFlow hω hα hH hJ hJt hne hu)
    (c := (exactLoopAction α.val H x₁ + exactLoopAction α.val H x₀) / 2)
    fun u hu ↦ by
      have hu' := mem_freeLoopFloerTrajectorySpace.1 hu
      have h := hu'.exactLoopAction_lt hω hα hH hJ hJt hne
      exact exists_translationFlow_eq hω hα hH hJ hJt ⟨by linarith, by linarith⟩ hu

omit huQ in
/-- **Translates on a level of convergent trajectories converge.** Let trajectories `v a` from `x₀`
to `x₁` tend to a trajectory `g` from `y₀` to `y₁`, all with values in the compact set `Q`, and let
`c` lie strictly between the actions of the ends of both. If `w a` is the translate of `v a` whose
loop at `s = 0` has action `c`, then the `w a` tend to the translate of `g` with this property. The
ends `y₀`, `y₁` may differ from `x₀`, `x₁`, as they do when the `v a` converge to a level of a
broken trajectory. -/
theorem exists_tendsto_translationFlow_of_exactLoopAction_eq {y₀ y₁ : ℝ → M} {ι : Type*}
    {l : Filter ι} {v w : ι → C(ℝ × ℝ, M)} {g : C(ℝ × ℝ, M)}
    (hc : c ∈ Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀))
    (hc' : c ∈ Ioo (exactLoopAction α.val H y₁) (exactLoopAction α.val H y₀))
    (hv : ∀ a, v a ∈ freeLoopFloerTrajectorySpace ω H J x₀ x₁) (hvQ : ∀ a z, v a z ∈ Q)
    (hg : g ∈ freeLoopFloerTrajectorySpace ω H J y₀ y₁) (hgQ : ∀ z, g z ∈ Q)
    (hlim : Tendsto v l (𝓝 g))
    (hw : ∀ a, exactLoopAction α.val H (fun t ↦ w a (0, t)) = c ∧
      ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s (v a) = w a) :
    ∃ s, exactLoopAction α.val H (fun t ↦ translationFlow ((1, 0) : ℝ × ℝ) s g (0, t)) = c ∧
      Tendsto w l (𝓝 (translationFlow ((1, 0) : ℝ × ℝ) s g)) := by
  -- The action is continuous on the space of all cylinders with values in `Q`, and it decreases
  -- strictly along the trajectories of both kinds, which all cross the level.
  refine Flow.exists_tendsto_flow_of_apply_eq_of_mem
    (S := (freeLoopFloerTrajectorySpace ω H J x₀ x₁ ∪ freeLoopFloerTrajectorySpace ω H J y₀ y₁) ∩
      floerCylinderSpace ω H J Q)
    (f := fun u : C(ℝ × ℝ, M) ↦ exactLoopAction α.val H fun t ↦ u (0, t))
    (fun t ↦ ((isInvariant_translationFlow_freeLoopFloerTrajectorySpace t).union_union
      (isInvariant_translationFlow_freeLoopFloerTrajectorySpace t)).inter_inter
        (isInvariant_translationFlow_floerCylinderSpace t))
    ((hω.continuousOn_exactLoopAction_floerCylinderSpace hα hQ hH hJ hJt 0).mono inter_subset_right)
    (fun u hu ↦ hu.1.elim
      (strictAnti_translationFlow hω hα hH hJ hJt (ne_of_mem_Ioo_apply hc))
      (strictAnti_translationFlow hω hα hH hJ hJt (ne_of_mem_Ioo_apply hc')))
    (fun u hu ↦ hu.1.elim (exists_translationFlow_eq hω hα hH hJ hJt hc)
      (exists_translationFlow_eq hω hα hH hJ hJt hc'))
    ⟨.inr hg, (mem_freeLoopFloerTrajectorySpace.1 hg).mem_floerCylinderSpace hgQ⟩
    (.of_forall fun a ↦
      ⟨.inl (hv a), (mem_freeLoopFloerTrajectorySpace.1 (hv a)).mem_floerCylinderSpace (hvQ a)⟩)
    hlim hw

end Slice

/-- **The moduli space of Floer trajectories is metrizable**, in particular Hausdorff. -/
theorem metrizableSpace_freeLoopFloerModuliSpace :
    MetrizableSpace (FreeLoopFloerModuliSpace ω H J x₀ x₁) := by
  rcases lt_or_ge (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀) with h | h
  · have := metrizableSpace_floerCylinderSpace (ω := ω) (H := H) (J := J) hQ
    -- The level slice is a subspace of the space of Floer cylinders with values in `Q`.
    exact ((IsEmbedding.inclusion (inter_subset_left.trans
        (freeLoopFloerTrajectorySpace_subset_floerCylinderSpace fun u hu ↦
          huQ u (mem_freeLoopFloerTrajectorySpace.1 hu)))).comp
      (freeLoopFloerModuliSpaceHomeomorph hω hα hQ hH hJ hJt huQ
        (nonempty_Ioo.2 h).some_mem).isEmbedding).metrizableSpace
  · have := (subsingleton_freeLoopFloerTrajectorySpace_of_le hω hα hH hJ hJt h).coe_sort
    have : Subsingleton (FreeLoopFloerModuliSpace ω H J x₀ x₁) := inferInstance
    infer_instance

/-! ### Convergence to broken trajectories -/

section Isolated

variable (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  (∀ t, x t ∈ Q) → ∀ᶠ p in 𝓝 (x 0),
    ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      (∀ t, x' t ∈ Q) → x' 0 = p → x' = x)

include hiso

omit huQ in
/-- **Convergence to broken trajectories.** Suppose that the one-periodic orbits of `H` in `Q` are
isolated at `t = 0` among the one-periodic orbits in `Q`, as they are when they are nondegenerate
(`forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq`), and let `u k` be Floer
trajectories from `x₀` to `x₁ ≠ x₀` with values in `Q`. Then there are a subsequence `u (φ n)`,
orbits `x₀ = y 0, y 1, …, y (ℓ + 1) = x₁` in `Q` of strictly decreasing action, Floer trajectories
`g j` from `y j` to `y (j + 1)` with values in `Q`, and shifts `τ j n` with
`τ (j + 1) n - τ j n → ∞`, such that the translates of `u (φ n)` by `τ j n` converge to `g j` in the
compact-open topology. -/
theorem exists_subseq_forall_tendsto_translationFlow_freeLoop (hne : x₀ ≠ x₁)
    {u : ℕ → C(ℝ × ℝ, M)} (hu : ∀ k, u k ∈ freeLoopFloerTrajectorySpace ω H J x₀ x₁)
    (hukQ : ∀ k z, u k z ∈ Q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → C(ℝ × ℝ, M), ∃ y : Fin (ℓ + 2) → ℝ → M,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧
      (∀ i, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧ ∀ t, y i t ∈ Q) ∧
      StrictAnti (fun i ↦ exactLoopAction α.val H (y i)) ∧
      (∀ j, g j ∈ freeLoopFloerTrajectorySpace ω H J (y j.castSucc) (y j.succ) ∧
        ∀ z, g j z ∈ Q) ∧
      (∀ j, Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (τ j n) (u (φ n))) atTop
        (𝓝 (g j))) ∧
      ∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop := by
  replace hu (k : ℕ) := mem_freeLoopFloerTrajectorySpace.1 (hu k)
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hy, hg, hconv, hdiv, hends, hlt⟩ :=
    hω.exists_subseq_forall_tendsto_translationFlow_of_mextDeriv_eq hα hQ hH hiso hJ hJt
      (fun k ↦ (hu k).mem_floerCylinderSpace (hukQ k)) hne
      (fun k ↦ (hu k).tendsto_apply_atBot) fun k ↦ (hu k).tendsto_apply_atTop
  refine ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hy, Fin.strictAnti_iff_succ_lt.2 fun j ↦ (hlt j).1,
    fun j ↦ ⟨mem_freeLoopFloerTrajectorySpace.2 ?_, (mem_floerCylinderSpace.1 (hg j)).2⟩, hconv,
    hdiv⟩
  exact { toIsFloerCylinder := (mem_floerCylinderSpace.1 (hg j)).1
          tendsto_atBot := fun t ↦ (hends j t).1
          tendsto_atTop := fun t ↦ (hends j t).2 }

/-- **Compactness of the moduli space.** Suppose that the one-periodic orbits of `H` in `Q` are
isolated, and that none of them has action strictly between those of `x₁` and `x₀`. Then the space
of Floer trajectories from `x₀` to `x₁` modulo translation is compact: a sequence of trajectories
cannot break, since it would break at an orbit of intermediate action. -/
theorem compactSpace_freeLoopFloerModuliSpace
    (hgap : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1, (∀ t, x t ∈ Q) →
      exactLoopAction α.val H x ∉
        Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀)) :
    CompactSpace (FreeLoopFloerModuliSpace ω H J x₀ x₁) := by
  by_cases hne : x₀ = x₁
  · subst hne
    have := (subsingleton_freeLoopFloerTrajectorySpace_of_le hω hα hH hJ hJt (J := J)
      (x₀ := x₀) le_rfl).coe_sort
    infer_instance
  have := metrizableSpace_freeLoopFloerModuliSpace hω hα hQ hH hJ hJt huQ
  refine Flow.compactSpace_quotient_orbitRelOn
    isInvariant_translationFlow_freeLoopFloerTrajectorySpace fun u ↦ ?_
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hy, hanti, hg, hconv, -⟩ :=
    exists_subseq_forall_tendsto_translationFlow_freeLoop hω hα hQ hH hJ hJt hiso hne
      (fun k ↦ (u k).property) fun k ↦ huQ _ (mem_freeLoopFloerTrajectorySpace.1 (u k).property)
  -- A second level would start at an orbit of intermediate action.
  obtain rfl : ℓ = 0 := hanti.eq_zero_of_apply_one_notMem_Ioo (by
    simpa only [hy0, hyl] using hgap (y 1) (hy 1).1 (hy 1).2)
  exact ⟨φ, hφ, τ 0, ⟨g 0, by simpa [← hy0, ← hyl] using (hg 0).1⟩, hconv 0⟩

end Isolated

end Exact

end TauCeti.SmoothTwoForm
