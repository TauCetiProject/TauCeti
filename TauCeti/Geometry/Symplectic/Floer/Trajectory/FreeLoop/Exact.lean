/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Exact
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Levels
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.CompactSet
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact.Breaking
import TauCeti.Topology.CompactOpen

/-!
# Moduli spaces of Floer trajectories in an exact symplectic manifold

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, which need not be compact, `H` a
smooth time-dependent Hamiltonian and `J_t` a smooth family of almost complex structures tamed by
`ω`. This file studies the space of Floer trajectories from a loop `x₀` to a loop `x₁`
(`TauCeti.SmoothTwoForm.freeLoopFloerTrajectorySpace`) and its quotient by the translations
(`TauCeti.SmoothTwoForm.FreeLoopFloerModuliSpace`), when all these trajectories have values in one
compact set `Q ⊆ M`. In the completion of a Liouville domain the maximum principle provides such a
`Q`. The loops need not be contractible, and the action

`A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt`

(`TauCeti.exactLoopAction`) controls the trajectories.

* **Ends.** The loops `x₀` and `x₁` of a trajectory with values in `Q` are one-periodic orbits, the
  action of `u(s, ·)` tends to `A_H(x₀)` and `A_H(x₁)`, and the energy of `u` is the difference
  `A_H(x₀) - A_H(x₁)`. Neither finite energy nor nondegenerate orbits are assumed. All this follows
  from the compactness of the space of Floer cylinders in `Q`: the translates of `u` converge in it
  to the stationary cylinders over `x₀` and `x₁`.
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

include hω hα hH hJ hJt in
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

include hω hα hQ hH hJ hJt

/-- Let `u` be a Floer cylinder with values in `Q` whose loops converge pointwise to `x` along a
filter `l` of heights invariant under translation, such as `atBot` or `atTop`. Then the translates
of `u` converge along `l` to the stationary cylinder over `x`, which is a Floer cylinder. -/
private theorem exists_tendsto_translationFlow {u : C(ℝ × ℝ, M)}
    (hu : u ∈ floerCylinderSpace ω H J Q) {l : Filter ℝ} [l.NeBot]
    (hl : ∀ s : ℝ, Tendsto (fun c ↦ s + c) l l) {x : ℝ → M}
    (hx : ∀ t, Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t))) :
    ∃ v ∈ floerCylinderSpace ω H J Q, (∀ z, v z = x z.2) ∧
      Tendsto (fun c ↦ translationFlow ((1, 0) : ℝ × ℝ) c u) l (𝓝 v) := by
  have hK := hω.isCompact_floerCylinderSpace_of_mextDeriv_eq hα hQ hH hJ hJt
  have hmem (c : ℝ) := isInvariant_translationFlow_floerCylinderSpace c hu
  -- Every cluster point of the translates is the stationary cylinder over `x`.
  have key {v : C(ℝ × ℝ, M)}
      (hv : MapClusterPt v l fun c ↦ translationFlow ((1, 0) : ℝ × ℝ) c u) (z : ℝ × ℝ) :
      v z = x z.2 := by
    have h₁ := hv.continuousAt_comp (continuous_eval_const z).continuousAt
    have h₂ : Tendsto ((fun w : C(ℝ × ℝ, M) ↦ w z) ∘
        fun c ↦ translationFlow ((1, 0) : ℝ × ℝ) c u) l (𝓝 (x z.2)) :=
      ((hx z.2).comp (hl z.1)).congr fun c ↦ by simp [Prod.add_def]
    have : (𝓝 (v z) ⊓ 𝓝 (x z.2)).NeBot := h₁.clusterPt.mono h₂
    exact eq_of_nhds_neBot this
  obtain ⟨v, hvK, hv⟩ := hK.exists_mapClusterPt (f := l) (tendsto_principal.2 (.of_forall hmem))
  exact ⟨v, hvK, key hv, hK.tendsto_nhds_of_unique_mapClusterPt (.of_forall hmem) fun w _ hw ↦
    ContinuousMap.ext fun z ↦ (key hw z).trans (key hv z).symm⟩

/-- In the situation of `exists_tendsto_translationFlow`, the loop `x` is a one-periodic orbit and
the action of the loops of `u` tends to that of `x`. -/
private theorem mem_periodicSolutions_and_tendsto_exactLoopAction {u : ℝ × ℝ → M}
    (hu : IsFloerCylinder ω H J u) (huQ : ∀ z, u z ∈ Q) {l : Filter ℝ} [l.NeBot]
    (hl : ∀ s : ℝ, Tendsto (fun c ↦ s + c) l l) {x : ℝ → M}
    (hx : ∀ t, Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t))) :
    x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
      Tendsto (fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t)) l
        (𝓝 (exactLoopAction α.val H x)) := by
  let u' : C(ℝ × ℝ, M) := ⟨u, hu.contMDiff_one.continuous⟩
  have hu' : u' ∈ floerCylinderSpace ω H J Q := mem_floerCylinderSpace.2 ⟨hu, huQ⟩
  obtain ⟨v, hv, hvx, hlim⟩ := exists_tendsto_translationFlow hω hα hQ hH hJ hJt hu' hl hx
  have hvc := (mem_floerCylinderSpace.1 hv).1
  have hv0 : (fun t ↦ v (0, t)) = x := funext fun t ↦ hvx (0, t)
  constructor
  · rw [← hv0]
    exact mem_periodicSolutions_of_forall_apply_eq
      (hvc.contMDiff_one.mdifferentiable one_ne_zero) hvc.apply_add_one hvc.isComplexLinearMap
      fun s t ↦ (hvx (s, t)).trans (hvx (0, t)).symm
  · have h := (hω.continuousOn_exactLoopAction_floerCylinderSpace hα hQ hH hJ hJt v hv).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun c ↦
        isInvariant_translationFlow_floerCylinderSpace c hu'⟩)
    rw [hv0] at h
    exact h.congr fun c ↦ by simp [u']

namespace IsFreeLoopFloerTrajectory

variable {u : ℝ × ℝ → M} (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u) (huQ : ∀ z, u z ∈ Q)

include hu huQ

/-- A Floer trajectory with values in a compact set starts at a one-periodic orbit. -/
theorem left_mem_periodicSolutions :
    x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  (mem_periodicSolutions_and_tendsto_exactLoopAction hω hα hQ hH hJ hJt hu.toIsFloerCylinder huQ
    (fun s ↦ tendsto_atBot_add_const_left _ s tendsto_id) hu.tendsto_apply_atBot).1

/-- A Floer trajectory with values in a compact set ends at a one-periodic orbit. -/
theorem right_mem_periodicSolutions :
    x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  (mem_periodicSolutions_and_tendsto_exactLoopAction hω hα hQ hH hJ hJt hu.toIsFloerCylinder huQ
    (fun s ↦ tendsto_atTop_add_const_left _ s tendsto_id) hu.tendsto_apply_atTop).1

/-- The action of the loops of a Floer trajectory with values in a compact set tends to the action
of `x₀` as `s → -∞`. -/
theorem tendsto_exactLoopAction_atBot :
    Tendsto (fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t)) atBot
      (𝓝 (exactLoopAction α.val H x₀)) :=
  (mem_periodicSolutions_and_tendsto_exactLoopAction hω hα hQ hH hJ hJt hu.toIsFloerCylinder huQ
    (fun s ↦ tendsto_atBot_add_const_left _ s tendsto_id) hu.tendsto_apply_atBot).2

/-- The action of the loops of a Floer trajectory with values in a compact set tends to the action
of `x₁` as `s → ∞`. -/
theorem tendsto_exactLoopAction_atTop :
    Tendsto (fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t)) atTop
      (𝓝 (exactLoopAction α.val H x₁)) :=
  (mem_periodicSolutions_and_tendsto_exactLoopAction hω hα hQ hH hJ hJt hu.toIsFloerCylinder huQ
    (fun s ↦ tendsto_atTop_add_const_left _ s tendsto_id) hu.tendsto_apply_atTop).2

/-- **The energy identity.** The energy of a Floer trajectory from `x₀` to `x₁` with values in a
compact set is the difference `A_H(x₀) - A_H(x₁)` of the actions of its ends. In particular it is
finite. -/
theorem lintegral_floerEnergyDensity :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (exactLoopAction α.val H x₀ - exactLoopAction α.val H x₁) :=
  hω.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq hα (hH.of_le (by simp))
    ((hu.contMDiff hω hH hJ).of_le (by simp)) (fun z ↦ hu.apply_add_one z.1 z.2) _
    (fun z _ ↦ hJt z.2 (u z))
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hu.isComplexLinearMap z))
    (by simpa only [exactLoopAction_def] using
      hu.tendsto_exactLoopAction_atBot hω hα hQ hH hJ hJt huQ)
    (by simpa only [exactLoopAction_def] using
      hu.tendsto_exactLoopAction_atTop hω hα hQ hH hJ hJt huQ)

/-- The action drops strictly from the start to the end of a Floer trajectory that depends on
`s`. -/
theorem exactLoopAction_lt_of_exists_ne (hns : ∃ s t, u (s, t) ≠ u (0, t)) :
    exactLoopAction α.val H x₁ < exactLoopAction α.val H x₀ :=
  have h := hu.strictAnti_exactLoopAction hω hα hH hJ hJt hns
  (h.lt_of_tendsto (hu.tendsto_exactLoopAction_atTop hω hα hQ hH hJ hJt huQ) 0).trans
    (h.gt_of_tendsto (hu.tendsto_exactLoopAction_atBot hω hα hQ hH hJ hJt huQ) 0)

/-- The action drops strictly from the start to the end of a Floer trajectory between different
loops. -/
theorem exactLoopAction_lt (hne : x₀ ≠ x₁) :
    exactLoopAction α.val H x₁ < exactLoopAction α.val H x₀ :=
  hu.exactLoopAction_lt_of_exists_ne hω hα hQ hH hJ hJt huQ (hu.exists_apply_ne hne)

/-- Along a Floer trajectory between different loops, the action takes exactly the values strictly
between the actions of the ends. -/
theorem range_exactLoopAction (hne : x₀ ≠ x₁) :
    (range fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t)) =
      Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀) := by
  have hA := hu.strictAnti_exactLoopAction hω hα hH hJ hJt (hu.exists_apply_ne hne)
  have h₀ := hu.tendsto_exactLoopAction_atBot hω hα hQ hH hJ hJt huQ
  have h₁ := hu.tendsto_exactLoopAction_atTop hω hα hQ hH hJ hJt huQ
  -- The action is continuous in the height, since the translates depend continuously on it.
  have hcont : Continuous fun s ↦ exactLoopAction α.val H fun t ↦ u (s, t) := by
    let u' : C(ℝ × ℝ, M) := ⟨u, hu.contMDiff_one.continuous⟩
    have hu' : u' ∈ floerCylinderSpace ω H J Q :=
      mem_floerCylinderSpace.2 ⟨hu.toIsFloerCylinder, huQ⟩
    exact ((hω.continuousOn_exactLoopAction_floerCylinderSpace hα hQ hH hJ hJt).comp_continuous
      ((translationFlow ((1, 0) : ℝ × ℝ)).continuous continuous_id continuous_const) fun s ↦
        isInvariant_translationFlow_floerCylinderSpace s hu').congr fun s ↦ by simp [u']
  exact Subset.antisymm
    (range_subset_iff.2 fun s ↦ ⟨hA.lt_of_tendsto h₁ s, hA.gt_of_tendsto h₀ s⟩)
    fun y hy ↦ mem_range_of_exists_le_of_exists_ge hcont
      ((h₁.eventually (gt_mem_nhds hy.1)).exists.imp fun _ ↦ le_of_lt)
      ((h₀.eventually (lt_mem_nhds hy.2)).exists.imp fun _ ↦ le_of_lt)

end IsFreeLoopFloerTrajectory

/-! ### The space of trajectories and the moduli space

From here on all Floer trajectories from `x₀` to `x₁` have values in the compact set `Q`. -/

variable (huQ : ∀ u, IsFreeLoopFloerTrajectory ω H J x₀ x₁ u → ∀ z, u z ∈ Q)

include huQ

/-- **The action is continuous on the space of Floer trajectories**, for the compact-open topology:
the action of the loop `u(0, ·)` depends continuously on the trajectory `u`. -/
theorem continuousOn_exactLoopAction_freeLoopFloerTrajectorySpace :
    ContinuousOn (fun u : C(ℝ × ℝ, M) ↦ exactLoopAction α.val H fun t ↦ u (0, t))
      (freeLoopFloerTrajectorySpace ω H J x₀ x₁) :=
  (hω.continuousOn_exactLoopAction_floerCylinderSpace hα hQ hH hJ hJt).mono fun u hu ↦
    have hu := mem_freeLoopFloerTrajectorySpace.1 hu
    mem_floerCylinderSpace.2 ⟨hu.toIsFloerCylinder, huQ u hu⟩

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
    exact (hu.exactLoopAction_lt_of_exists_ne hω hα hQ hH hJ hJt (huQ u hu) hns).not_ge h
  exact fun u hu v hv ↦ DFunLike.coe_injective ((key hu).trans (key hv).symm)

omit huQ in
/-- The only Floer trajectory from a one-periodic orbit `x` to itself is the stationary cylinder
`(s, t) ↦ x t`. -/
theorem freeLoopFloerTrajectorySpace_self (x : C(ℝ, M))
    (hx : ⇑x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (huQ : ∀ u, IsFreeLoopFloerTrajectory ω H J x x u → ∀ z, u z ∈ Q) :
    freeLoopFloerTrajectorySpace ω H J x x = {x.comp ContinuousMap.snd} :=
  (subsingleton_freeLoopFloerTrajectorySpace_of_le hω hα hQ hH hJ hJt huQ
    le_rfl).eq_singleton_of_mem (mem_freeLoopFloerTrajectorySpace.2
      (isFreeLoopFloerTrajectory_comp_snd hω (hH.of_le (by norm_num)) hx))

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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] hω hα hQ hH hJ hJt huQ in
/-- The ends of a Floer trajectory differ when some action lies strictly between theirs. -/
private theorem ne_of_mem_Ioo_exactLoopAction
    (hc : c ∈ Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀)) : x₀ ≠ x₁ := by
  rintro rfl
  exact (hc.1.trans hc.2).false

include hc in
/-- Every orbit of the translation flow meets the level `c`. -/
private theorem exists_translationFlow_eq {u : C(ℝ × ℝ, M)}
    (hu : u ∈ freeLoopFloerTrajectorySpace ω H J x₀ x₁) :
    ∃ s, exactLoopAction α.val H (fun t ↦
      translationFlow ((1, 0) : ℝ × ℝ) s u (0, t)) = c := by
  have hu := mem_freeLoopFloerTrajectorySpace.1 hu
  have h := (hu.range_exactLoopAction hω hα hQ hH hJ hJt (huQ u hu)
    (ne_of_mem_Ioo_exactLoopAction hc)).symm ▸ hc
  simpa using h

/-- **The space of Floer trajectories is a product.** For a value `c` strictly between the actions
of `x₁` and `x₀` (so that `x₀ ≠ x₁`), the space of Floer trajectories from `x₀` to `x₁` is
homeomorphic to the product of `ℝ` with the trajectories whose loop at `s = 0` has action `c`. -/
noncomputable def freeLoopFloerTrajectorySpaceHomeomorphProd :
    freeLoopFloerTrajectorySpace ω H J x₀ x₁ ≃ₜ ℝ × ↥(freeLoopFloerTrajectorySpace ω H J x₀ x₁ ∩
      {u | exactLoopAction α.val H (fun t ↦ u (0, t)) = c}) :=
  Flow.homeomorphProdLevelSlice isInvariant_translationFlow_freeLoopFloerTrajectorySpace
    (continuousOn_exactLoopAction_freeLoopFloerTrajectorySpace hω hα hQ hH hJ hJt huQ)
    (fun _ hu ↦ strictAnti_translationFlow hω hα hH hJ hJt (ne_of_mem_Ioo_exactLoopAction hc) hu)
    (fun _ hu ↦ exists_translationFlow_eq hω hα hQ hH hJ hJt huQ hc hu)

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

/-- **The moduli space is a level slice.** For a value `c` strictly between the actions of `x₁` and
`x₀` (so that `x₀ ≠ x₁`), the space of Floer trajectories from `x₀` to `x₁` modulo translation is
homeomorphic to the space of trajectories whose loop at `s = 0` has action `c`. -/
noncomputable def freeLoopFloerModuliSpaceHomeomorph :
    FreeLoopFloerModuliSpace ω H J x₀ x₁ ≃ₜ ↥(freeLoopFloerTrajectorySpace ω H J x₀ x₁ ∩
      {u | exactLoopAction α.val H (fun t ↦ u (0, t)) = c}) :=
  Flow.orbitQuotientHomeomorphLevelSlice isInvariant_translationFlow_freeLoopFloerTrajectorySpace
    (continuousOn_exactLoopAction_freeLoopFloerTrajectorySpace hω hα hQ hH hJ hJt huQ)
    (fun _ hu ↦ strictAnti_translationFlow hω hα hH hJ hJt (ne_of_mem_Ioo_exactLoopAction hc) hu)
    (fun _ hu ↦ exists_translationFlow_eq hω hα hQ hH hJ hJt huQ hc hu)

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
    (continuousOn_exactLoopAction_freeLoopFloerTrajectorySpace hω hα hQ hH hJ hJt huQ)
    (fun _ hu ↦ strictAnti_translationFlow hω hα hH hJ hJt hne hu)
    (c := (exactLoopAction α.val H x₁ + exactLoopAction α.val H x₀) / 2)
    fun u hu ↦ by
      have hu' := mem_freeLoopFloerTrajectorySpace.1 hu
      have h := hu'.exactLoopAction_lt hω hα hQ hH hJ hJt (huQ u hu') hne
      exact exists_translationFlow_eq hω hα hQ hH hJ hJt huQ ⟨by linarith, by linarith⟩ hu

end Slice

/-- **The moduli space of Floer trajectories is metrizable**, in particular Hausdorff. -/
theorem metrizableSpace_freeLoopFloerModuliSpace :
    MetrizableSpace (FreeLoopFloerModuliSpace ω H J x₀ x₁) := by
  rcases lt_or_ge (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀) with h | h
  · have := metrizableSpace_floerCylinderSpace (ω := ω) (H := H) (J := J) hQ
    -- The level slice is a subspace of the space of Floer cylinders with values in `Q`.
    have hsub : freeLoopFloerTrajectorySpace ω H J x₀ x₁ ⊆ floerCylinderSpace ω H J Q := fun u hu ↦
      have hu := mem_freeLoopFloerTrajectorySpace.1 hu
      mem_floerCylinderSpace.2 ⟨hu.toIsFloerCylinder, huQ u hu⟩
    exact ((IsEmbedding.inclusion (inter_subset_left.trans hsub)).comp
      (freeLoopFloerModuliSpaceHomeomorph hω hα hQ hH hJ hJt huQ
        (nonempty_Ioo.2 h).some_mem).isEmbedding).metrizableSpace
  · have := (subsingleton_freeLoopFloerTrajectorySpace_of_le hω hα hQ hH hJ hJt huQ h).coe_sort
    have : Subsingleton (FreeLoopFloerModuliSpace ω H J x₀ x₁) := inferInstance
    infer_instance

/-! ### Convergence to broken trajectories -/

section Isolated

variable (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  (∀ t, x t ∈ Q) → ∀ᶠ p in 𝓝 (x 0),
    ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      (∀ t, x' t ∈ Q) → x' 0 = p → x' = x)

include hiso

/-- **Convergence to broken trajectories.** Suppose that the one-periodic orbits of `H` in `Q` are
isolated at `t = 0` among the one-periodic orbits in `Q`, as they are when they are nondegenerate
(`forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq`), and let `u k` be Floer
trajectories from `x₀` to `x₁ ≠ x₀`. Then there are a subsequence `u (φ n)`, orbits
`x₀ = y 0, y 1, …, y (ℓ + 1) = x₁` in `Q` of strictly decreasing action, Floer trajectories `g j`
from `y j` to `y (j + 1)` with values in `Q`, and shifts `τ j n` with `τ (j + 1) n - τ j n → ∞`,
such that the translates of `u (φ n)` by `τ j n` converge to `g j` in the compact-open topology. -/
theorem exists_subseq_forall_tendsto_translationFlow_freeLoop (hne : x₀ ≠ x₁)
    {u : ℕ → C(ℝ × ℝ, M)} (hu : ∀ k, u k ∈ freeLoopFloerTrajectorySpace ω H J x₀ x₁) :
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
  -- Convergence is measured after a smooth Euclidean map injective on `Q`.
  obtain ⟨N, e, he, he_inj, -⟩ := hQ.exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I)
  replace hu (k : ℕ) := mem_freeLoopFloerTrajectorySpace.1 (hu k)
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hy, hconv, hdiv, hg, hends, hlt⟩ :=
    hω.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_mextDeriv_eq hα hQ hH hiso hJ hJt
      he.continuous (fun k ↦ (hu k).contMDiff_one) (fun k ↦ (hu k).apply_add_one)
      (fun k ↦ huQ _ (hu k)) (fun k ↦ (hu k).isComplexLinearMap) hne
      (fun k ↦ (hu k).tendsto_apply_atBot) fun k ↦ (hu k).tendsto_apply_atTop
  have hgT (j : Fin (ℓ + 1)) : IsFreeLoopFloerTrajectory ω H J (y j.castSucc) (y j.succ) (g j) :=
    { contMDiff_one := (hg j).1.of_le (by simp)
      apply_add_one := (hg j).2.1
      isComplexLinearMap := (hg j).2.2.2
      tendsto_atBot := fun t ↦ (hends j t).1
      tendsto_atTop := fun t ↦ (hends j t).2 }
  refine ⟨φ, hφ, ℓ, τ, fun j ↦ ⟨g j, (hg j).1.continuous⟩, y, hy0, hyl, hy,
    Fin.strictAnti_iff_succ_lt.2 fun j ↦ by simpa only [exactLoopAction_def] using (hlt j).1,
    fun j ↦ ⟨mem_freeLoopFloerTrajectorySpace.2 (hgT j), (hg j).2.2.1⟩, fun j ↦ ?_, hdiv⟩
  -- Locally uniform convergence after `e` is convergence in the space of cylinders in `Q`.
  let v (n : ℕ) : floerCylinderSpace ω H J Q := ⟨translationFlow ((1, 0) : ℝ × ℝ) (τ j n) (u (φ n)),
    isInvariant_translationFlow_floerCylinderSpace _
      (mem_floerCylinderSpace.2 ⟨(hu _).toIsFloerCylinder, huQ _ (hu _)⟩)⟩
  let w : floerCylinderSpace ω H J Q := ⟨⟨g j, (hg j).1.continuous⟩,
    mem_floerCylinderSpace.2 ⟨(hgT j).toIsFloerCylinder, (hg j).2.2.1⟩⟩
  have hvw : Tendsto v atTop (𝓝 w) := by
    rw [(ContinuousMap.isInducing_postcomp_of_injOn hQ (e := ⟨e, he.continuous⟩) he_inj
      (S := floerCylinderSpace ω H J Q)
      fun _ hu ↦ (mem_floerCylinderSpace.1 hu).2).tendsto_nhds_iff,
      ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
    convert (hconv j).1 using 3 with n <;> ext z <;> simp [v, w]
  exact (continuous_subtypeVal.tendsto w).comp hvw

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
    have := (subsingleton_freeLoopFloerTrajectorySpace_of_le hω hα hQ hH hJ hJt huQ
      le_rfl).coe_sort
    infer_instance
  have := metrizableSpace_freeLoopFloerModuliSpace hω hα hQ hH hJ hJt huQ
  let := metrizableSpaceMetric (FreeLoopFloerModuliSpace ω H J x₀ x₁)
  refine compactSpace_iff_seqCompactSpace.2 ⟨fun q _ ↦ ?_⟩
  choose u hu using fun k ↦ Quotient.exists_rep (q k)
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hy, hanti, hg, hconv, -⟩ :=
    exists_subseq_forall_tendsto_translationFlow_freeLoop hω hα hQ hH hJ hJt huQ hiso hne
      fun k ↦ (u k).property
  -- A second level would start at an orbit of intermediate action.
  obtain rfl : ℓ = 0 := by
    by_contra hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ
    refine hgap (y (Fin.succ 0)) (hy _).1 (hy _).2 ⟨?_, ?_⟩
    · rw [← hyl]
      exact hanti (by simp [Fin.lt_def])
    · rw [← hy0]
      exact hanti (by simp)
  have hg₀ : g 0 ∈ freeLoopFloerTrajectorySpace ω H J x₀ x₁ := by
    simpa [← hy0, ← hyl] using (hg 0).1
  refine ⟨Quotient.mk _ ⟨g 0, hg₀⟩, mem_univ _, φ, hφ, ?_⟩
  -- Translating a representative does not change its class.
  have hq (n : ℕ) : q (φ n) = Quotient.mk _ ((translationFlow ((1, 0) : ℝ × ℝ)).restrict
      isInvariant_translationFlow_freeLoopFloerTrajectorySpace (τ 0 n) (u (φ n))) := by
    rw [← hu, Flow.quotient_mk_restrict_apply]
  simp only [Function.comp_def, hq]
  exact (continuous_quotient_mk'.tendsto _).comp (tendsto_subtype_rng.2 (hconv 0))

end Isolated

end Exact

end TauCeti.SmoothTwoForm
