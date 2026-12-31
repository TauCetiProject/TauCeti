/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.PantsGlue
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
public import TauCeti.Topology.Homotopy.CylinderLoops
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Cylinder.Basic
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.CapClass

/-!
# The class, the index and the energy of a Floer trajectory

Let `(M, σ)` be a closed symplectic manifold, `H` a smooth Hamiltonian of period one and `u` a Floer
trajectory from `x₀` to `x₁`. The **class** `A` of `u` relative to cap classes `κ₀`, `κ₁` of its
ends is the class of the period group by which `κ₀` differs from the cap of `x₀` obtained by
following `κ₁` along `u` (`TauCeti.SmoothTwoForm.IsFloerTrajectory.cylinderClass`). The **index** of
`u` is

`μ(x₁, κ₁) - μ(x₀, κ₀) + 2 c₁(A)`,

where `μ` is the Conley–Zehnder grading (`TauCeti.SmoothTwoForm.IsFloerTrajectory.index`). It is
the Fredholm index of the linearized Floer operator along `u` if the orbits are nondegenerate
(`TauCeti.Floer.IsUnitaryCylinderFrame.index_jetOperator_floerFrameConformalJetCoeff`), so it is
nonnegative if this operator is onto, and at least `1` if moreover `u` depends on `s`, since the
translations then contribute a kernel.

The energy of `u` is `𝒜_H(x₁, κ₁) - 𝒜_H(x₀, κ₀) + σ(A)`, for the capped action `𝒜_H`. It is positive
unless `u` is stationary, so if `u` depends on `s` and has class `0`, then the capped action
increases strictly from `(x₀, κ₀)` to `(x₁, κ₁)`. This applies to trajectories of nonzero index,
since stationary trajectories have index `0`.

If `M` is spherically monotone with constant `τ`, the energy of `u` is determined by its index and
its ends:

`E(u) = (τ / 2) ind(u) + Â_H(x₁) - Â_H(x₀)`,

where `Â_H` is the augmented action (`TauCeti.Floer.augmentedAction`), which needs no caps. This is
the energy identity at cap classes, in which monotonicity turns the area of the class `A` into its
first Chern number.

The class and the index do not depend on the parametrization of `u` by `s`, so they are functions on
the moduli space of trajectories, whether or not `M` is monotone. The index does not depend on the
cap classes either.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFloerTrajectory.cylinderClass`: the class of a Floer trajectory in the
  period group.
* `TauCeti.SmoothTwoForm.IsFloerTrajectory.index`: the index of a Floer trajectory.
* `TauCeti.SmoothTwoForm.FloerModuliSpace.cylinderClass`,
  `TauCeti.SmoothTwoForm.FloerModuliSpace.index`: the class and the index of a point of the moduli
  space.

## Main results

* `TauCeti.SmoothTwoForm.IsFloerTrajectory.hasLoopLimit_atTop`,
  `TauCeti.SmoothTwoForm.IsFloerTrajectory.hasLoopLimit_atBot`: the loops of a Floer trajectory
  converge to its ends in `C¹`.
* `TauCeti.SmoothTwoForm.IsFloerTrajectory.cylinderClass_sub_cylinderClass`,
  `TauCeti.SmoothTwoForm.FloerModuliSpace.cylinderClass_sub_cylinderClass`: the recapping law of the
  class, for two choices of cap classes of the ends.
* `TauCeti.SmoothTwoForm.IsFloerTrajectory.cylinderClass_vadd_vadd`,
  `TauCeti.SmoothTwoForm.FloerModuliSpace.cylinderClass_vadd_vadd`: the recapping law for the action
  of the period group.
* `TauCeti.SmoothTwoForm.IsFloerTrajectory.index_eq_index`,
  `TauCeti.SmoothTwoForm.FloerModuliSpace.index_eq_index`: the index does not depend on the cap
  classes.
* `TauCeti.SmoothTwoForm.IsFloerTrajectory.index_comp_add`,
  `TauCeti.SmoothTwoForm.FloerModuliSpace.index_mk`: translations preserve the index, so the
  trajectories which represent a point of the moduli space have the same index.
* `TauCeti.SmoothTwoForm.FloerModuliSpace.index_eq_sub_of_subsingleton`: on a trivial period group
  the index is the difference of the gradings of the ends.
* `TauCeti.SmoothTwoForm.IsFloerTrajectory.index_comp_snd`: a stationary trajectory has index `0`.
* `setIntegral_floerEnergyDensity_eq_action_sub_action_add_area` in the namespace
  `TauCeti.SmoothTwoForm.IsFloerTrajectory`: the energy of a Floer trajectory at cap classes of its
  ends.
* `hamiltonianAction_lt_add_area_cylinderClass_of_exists_ne` and
  `hamiltonianAction_lt_add_area_cylinderClass_of_index_ne_zero` in the namespace
  `TauCeti.SmoothTwoForm.IsFloerTrajectory`: the strict action inequality for trajectories which
  depend on `s`, in particular for those of nonzero index.
* `setIntegral_floerEnergyDensity_eq_mul_index_add_augmentedAction_sub` in the
  namespace `TauCeti.SmoothTwoForm.IsFloerTrajectory`: the energy of a Floer trajectory in a
  spherically monotone manifold.
* `TauCeti.SmoothTwoForm.IsFloerTrajectory.even_index_sub`: the parity of the index is that of the
  difference of the gradings.
* `sum_setIntegral_floerEnergyDensity_eq_mul_sum_index_add_augmentedAction_sub` and
  `even_sum_index_sub` in the same namespace: the same for chains of trajectories.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 12.1.
* H. Hofer and D. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsFloerTrajectory

open Floer

section LoopLimit

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x₀ x₁ : ℝ → M} {u : ℝ × ℝ → M}
  (hω : ω.IsNondegenerate)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
include hω hH hHper hJ hJper hJt

/-- The loops of a Floer trajectory converge to `x₁` in `C¹` as `s → ∞`. -/
theorem hasLoopLimit_atTop (hu : IsFloerTrajectory ω H J x₀ x₁ u) : HasLoopLimit I u x₁ :=
  .of_mem_periodicSolutions (a := 0) (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH)
    (hu.right_mem_periodicSolutions hω hH hHper hJ hJper hJt) hu.contMDiff_one.contMDiffOn
    fun t ↦ by simpa using hu.tendsto_tangentBundle_mfderiv_atTop hω hH hHper hJ hJper hJt t (0, 1)

/-- The loops of a Floer trajectory converge to `x₀` in `C¹` as `s → -∞`. -/
theorem hasLoopLimit_atBot (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    HasLoopLimit I (fun z ↦ u (-z.1, z.2)) x₀ := by
  refine .of_mem_periodicSolutions (a := 0)
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH)
    (hu.left_mem_periodicSolutions hω hH hHper hJ hJper hJt)
    (hu.contMDiff_one.comp (contDiff_neg.prodMap contDiff_id).contMDiff).contMDiffOn fun t ↦ ?_
  have h := (hu.tendsto_tangentBundle_mfderiv_atBot hω hH hHper hJ hJper hJt t (0, 1)).comp
    (tendsto_neg_atTop_atBot.prodMap tendsto_id)
  simp only [one_smul] at h
  refine h.congr fun z ↦ congrArg (Bundle.TotalSpace.mk _) ?_
  rw [TauCeti.mfderiv_comp_prodMap_neg_id_apply u z (0, 1)]
  simp [Prod.map]

end LoopLimit

section Loops

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  {u : ℝ × ℝ → M}

/-- The loops of a Floer trajectory converge, as maps of the unit interval, to the loop of the orbit
`x₁` as `s → ∞`. -/
theorem tendsto_cylinderLoops_atTop (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) :
    Tendsto (cylinderLoops u hu.contMDiff_one.continuous) atTop
      (𝓝 (orbitLoop x₁).toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦ by
    rw [Path.coe_toContinuousMap, orbitLoop_apply]
    exact (hu.tendsto_atTop t).comp (tendsto_id.prodMap (continuous_subtypeVal.tendsto t))

/-- The loops of a Floer trajectory converge, as maps of the unit interval, to the loop of the orbit
`x₀` as `s → -∞`. -/
theorem tendsto_cylinderLoops_atBot (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) :
    Tendsto (cylinderLoops u hu.contMDiff_one.continuous) atBot
      (𝓝 (orbitLoop x₀).toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦ by
    rw [Path.coe_toContinuousMap, orbitLoop_apply]
    exact (hu.tendsto_atBot t).comp (tendsto_id.prodMap (continuous_subtypeVal.tendsto t))

/-- The free homotopy of loops from `x₁` to `x₀` swept out by a Floer trajectory
(`TauCeti.cylinderLoopHomotopy`). -/
abbrev loopHomotopy (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) :
    ContinuousMap.HomotopyWith (orbitLoop x₁).toContinuousMap (orbitLoop x₀).toContinuousMap
      fun g ↦ g 0 = g 1 :=
  cylinderLoopHomotopy hu.contMDiff_one.continuous
    (apply_mk_zero_eq_apply_mk_one fun z ↦ hu.apply_add_one z.1 z.2)
    hu.tendsto_cylinderLoops_atBot hu.tendsto_cylinderLoops_atTop

end Loops

section Class

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  {u : ℝ × ℝ → M}

/-- **The class of a Floer trajectory** from `x₀` to `x₁` relative to cap classes `κ₀` and `κ₁` of
its ends: the class of the period group by which `κ₀` differs from the cap class of `x₀` obtained by
following `κ₁` along the trajectory. It is `TauCeti.Floer.cylinderClass` for this gluing map
(`TauCeti.SmoothTwoForm.IsFloerTrajectory.cylinderClass_eq_cylinderClass`). -/
def cylinderClass (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) : SphericalPeriodGroup a c :=
  κ₀ -ᵥ OrbitCapClass.transportAlong hu.loopHomotopy κ₁

/-- The defining equation of `TauCeti.SmoothTwoForm.IsFloerTrajectory.cylinderClass`. -/
theorem cylinderClass_def (hu : IsFloerTrajectory σ H J x₀.val x₁.val u)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) :
    hu.cylinderClass κ₀ κ₁ = κ₀ -ᵥ OrbitCapClass.transportAlong hu.loopHomotopy κ₁ :=
  (rfl)

/-- The class of a Floer trajectory vanishes exactly when following `κ₁` along it gives `κ₀`. -/
@[simp]
theorem cylinderClass_eq_zero_iff (hu : IsFloerTrajectory σ H J x₀.val x₁.val u)
    {κ₀ : OrbitCapClass a c x₀} {κ₁ : OrbitCapClass a c x₁} :
    hu.cylinderClass κ₀ κ₁ = 0 ↔ κ₀ = OrbitCapClass.transportAlong hu.loopHomotopy κ₁ := by
  rw [cylinderClass_def, OrbitCapClass.vsub_def, neg_eq_zero, SphericalCapClass.vsub_eq_zero_iff_eq,
    OrbitCapClass.toSphericalCapClass.injective.eq_iff]

/-- **The recapping law.** The classes of a Floer trajectory relative to two choices of cap classes
of its ends differ by the class by which the caps of `x₀` differ, minus that by which the caps of
`x₁` differ. This needs no path-connectedness; for the action of the period group on the cap classes
see `TauCeti.SmoothTwoForm.IsFloerTrajectory.cylinderClass_vadd_vadd`. -/
theorem cylinderClass_sub_cylinderClass (hu : IsFloerTrajectory σ H J x₀.val x₁.val u)
    (κ₀ κ₀' : OrbitCapClass a c x₀) (κ₁ κ₁' : OrbitCapClass a c x₁) :
    hu.cylinderClass κ₀ κ₁ - hu.cylinderClass κ₀' κ₁' = (κ₀ -ᵥ κ₀') - (κ₁ -ᵥ κ₁') := by
  rw [cylinderClass_def, cylinderClass_def, sub_eq_sub_iff_add_eq_add,
    ← OrbitCapClass.transportAlong_vsub_transportAlong hu.loopHomotopy κ₁ κ₁',
    OrbitCapClass.vsub_add_vsub_cancel, OrbitCapClass.vsub_add_vsub_cancel]

/-- **Translations along `s` preserve the class** of a Floer trajectory. -/
@[simp]
theorem cylinderClass_comp_add (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (s : ℝ)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) :
    (hu.comp_add s).cylinderClass κ₀ κ₁ = hu.cylinderClass κ₀ κ₁ := by
  have h {v : ℝ × ℝ → M} (hv : IsFloerTrajectory σ H J x₀.val x₁.val v)
      (hvu : v = fun z ↦ u (z.1 + s, z.2)) :
      OrbitCapClass.transportAlong hv.loopHomotopy κ₁ =
        OrbitCapClass.transportAlong hu.loopHomotopy κ₁ := by
    subst hvu
    exact OrbitCapClass.transportAlong_cylinderLoopHomotopy_comp_add _ _ _ _ s κ₁
  rw [cylinderClass_def, cylinderClass_def,
    h (hu.comp_add s) (funext fun z ↦ congrArg u (Prod.ext rfl (by simp)))]

/-- **The class of a stationary trajectory** relative to cap classes `κ` and `κ'` of its ends is
their difference `κ -ᵥ κ'`: the trajectory follows every cap class to itself. In particular the
class is `0` if the two cap classes are equal. -/
@[simp]
theorem cylinderClass_comp_snd
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
    (hu : IsFloerTrajectory σ H J x.val x.val fun z ↦ x.val z.2) (κ κ' : OrbitCapClass a c x) :
    hu.cylinderClass κ κ' = κ -ᵥ κ' := by
  rw [cylinderClass_def, loopHomotopy,
    OrbitCapClass.transportAlong_cylinderLoopHomotopy_eq_self _ _ _ _ fun _ _ ↦ rfl]

/-- The **class of a point of the moduli space** of Floer trajectories from `x₀` to `x₁`, relative
to cap classes of the ends: the class `TauCeti.SmoothTwoForm.IsFloerTrajectory.cylinderClass` of any
trajectory which represents the point. Translations preserve this class. -/
def _root_.TauCeti.SmoothTwoForm.FloerModuliSpace.cylinderClass (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) :
    FloerModuliSpace σ H J x₀.val x₁.val → SphericalPeriodGroup a c :=
  Quotient.lift (fun f ↦ (mem_floerTrajectorySpace.1 f.property).cylinderClass κ₀ κ₁)
    fun f g hfg ↦ by
      obtain ⟨s, hs⟩ := FloerModuliSpace.mk_eq_mk_iff.1 (Quotient.sound hfg)
      have h {v : ℝ × ℝ → M} (hv : IsFloerTrajectory σ H J x₀.val x₁.val v)
          (hvg : v = fun z ↦ g.val (z + (s, 0))) : hv.cylinderClass κ₀ κ₁ =
            (mem_floerTrajectorySpace.1 g.property).cylinderClass κ₀ κ₁ := by
        subst hvg
        exact cylinderClass_comp_add (mem_floerTrajectorySpace.1 g.property) s κ₀ κ₁
      exact h (mem_floerTrajectorySpace.1 f.property) (by rw [← hs]; ext z; simp)

/-- The class of the point of the moduli space represented by a Floer trajectory is the class of the
trajectory. -/
@[simp]
theorem _root_.TauCeti.SmoothTwoForm.FloerModuliSpace.cylinderClass_mk
    (f : floerTrajectorySpace σ H J x₀.val x₁.val) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) :
    FloerModuliSpace.cylinderClass κ₀ κ₁ (Quotient.mk _ f) =
      (mem_floerTrajectorySpace.1 f.property).cylinderClass κ₀ κ₁ :=
  (rfl)

/-- **The recapping law** for points of the moduli space of Floer trajectories: the classes relative
to two choices of cap classes of the ends differ by the class by which the caps of `x₀` differ,
minus that by which the caps of `x₁` differ. This needs no path-connectedness. -/
theorem _root_.TauCeti.SmoothTwoForm.FloerModuliSpace.cylinderClass_sub_cylinderClass
    (κ₀ κ₀' : OrbitCapClass a c x₀) (κ₁ κ₁' : OrbitCapClass a c x₁)
    (q : FloerModuliSpace σ H J x₀.val x₁.val) :
    FloerModuliSpace.cylinderClass κ₀ κ₁ q - FloerModuliSpace.cylinderClass κ₀' κ₁' q =
      (κ₀ -ᵥ κ₀') - (κ₁ -ᵥ κ₁') := by
  induction q using Quotient.inductionOn with
  | h f => exact (mem_floerTrajectorySpace.1 f.property).cylinderClass_sub_cylinderClass ..

variable [PathConnectedSpace M]

/-- On a path-connected manifold, where the cap classes of an orbit form a torsor, the class of a
Floer trajectory is `TauCeti.Floer.cylinderClass` of the map which follows cap classes along it, so
the laws of that class apply to it. -/
theorem cylinderClass_eq_cylinderClass (hu : IsFloerTrajectory σ H J x₀.val x₁.val u)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) :
    hu.cylinderClass κ₀ κ₁ =
      Floer.cylinderClass (OrbitCapClass.transportAlong hu.loopHomotopy) κ₁ κ₀ := by
  rw [cylinderClass_def, Floer.cylinderClass_def]

/-- **The recapping law** for the action of the period group. Recapping the ends by classes `B₀` and
`B₁` of the period group changes the class of a Floer trajectory by `B₀ - B₁`. -/
@[simp]
theorem cylinderClass_vadd_vadd (hu : IsFloerTrajectory σ H J x₀.val x₁.val u)
    (B₀ B₁ : SphericalPeriodGroup a c) (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) :
    hu.cylinderClass (B₀ +ᵥ κ₀) (B₁ +ᵥ κ₁) = hu.cylinderClass κ₀ κ₁ + B₀ - B₁ := by
  rw [add_sub_assoc, ← sub_eq_iff_eq_add', cylinderClass_sub_cylinderClass, vadd_vsub, vadd_vsub]

/-- **The recapping law** for the action of the period group and points of the moduli space of Floer
trajectories. -/
@[simp]
theorem _root_.TauCeti.SmoothTwoForm.FloerModuliSpace.cylinderClass_vadd_vadd
    (B₀ B₁ : SphericalPeriodGroup a c) (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁)
    (q : FloerModuliSpace σ H J x₀.val x₁.val) :
    FloerModuliSpace.cylinderClass (B₀ +ᵥ κ₀) (B₁ +ᵥ κ₁) q =
      FloerModuliSpace.cylinderClass κ₀ κ₁ q + B₀ - B₁ := by
  induction q using Quotient.inductionOn with
  | h f => simp only [FloerModuliSpace.cylinderClass_mk, IsFloerTrajectory.cylinderClass_vadd_vadd]

end Class

section Index

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ} {τ : ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  {u : ℝ × ℝ → M}

variable (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))

/-- The **index** `μ(x₁, κ₁) - μ(x₀, κ₀) + 2 c₁(A)` of a Floer trajectory from `x₀` to `x₁`, read
at cap classes of its ends, where `A` is the class of the trajectory
(`TauCeti.SmoothTwoForm.IsFloerTrajectory.cylinderClass`). For nondegenerate orbits it is the index
of the linearized Floer operator along the trajectory
(`TauCeti.Floer.IsUnitaryCylinderFrame.index_jetOperator_floerFrameConformalJetCoeff`). -/
def index (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) : ℤ :=
  CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₁, κ₁⟩ -
    CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₀, κ₀⟩ +
    2 * PeriodGroup.chern _ _ (hu.cylinderClass κ₀ κ₁)

/-- The defining equation of `TauCeti.SmoothTwoForm.IsFloerTrajectory.index`. -/
theorem index_def (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) :
    hu.index hσ hc hH κ₀ κ₁ = CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₁, κ₁⟩ -
      CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₀, κ₀⟩ +
      2 * PeriodGroup.chern _ _ (hu.cylinderClass κ₀ κ₁) :=
  (rfl)

/-- **The index does not depend on the cap classes.** Recapping an end changes its grading by twice
the first Chern number of the sphere glued in, and the class `A` accordingly. -/
theorem index_eq_index (hu : IsFloerTrajectory σ H J x₀.val x₁.val u)
    (κ₀ κ₀' : OrbitCapClass a c x₀) (κ₁ κ₁' : OrbitCapClass a c x₁) :
    hu.index hσ hc hH κ₀ κ₁ = hu.index hσ hc hH κ₀' κ₁' := by
  -- The two classes differ by those of the changes of caps.
  have hA := congrArg (PeriodGroup.chern _ _) (hu.cylinderClass_sub_cylinderClass κ₀ κ₀' κ₁ κ₁')
  rw [map_sub, map_sub] at hA
  rw [index_def, index_def]
  linear_combination 2 * hA -
    CappedOrbit.hamiltonianGrading_sub_hamiltonianGrading hσ hc hH κ₀ κ₀' +
    CappedOrbit.hamiltonianGrading_sub_hamiltonianGrading hσ hc hH κ₁ κ₁'

/-- **Translations along `s` preserve the index** of a Floer trajectory. -/
@[simp]
theorem index_comp_add (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (s : ℝ)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) :
    (hu.comp_add s).index hσ hc hH κ₀ κ₁ = hu.index hσ hc hH κ₀ κ₁ := by
  rw [index_def, index_def, cylinderClass_comp_add]

/-- **A stationary trajectory has index `0`**, whatever the cap classes of its ends: the trajectory
`u(s, t) = x(t)` of `TauCeti.SmoothTwoForm.isFloerTrajectory_comp_snd` follows every cap class of
`x` to itself. -/
@[simp]
theorem index_comp_snd
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
    (hu : IsFloerTrajectory σ H J x.val x.val fun z ↦ x.val z.2) (κ κ' : OrbitCapClass a c x) :
    hu.index hσ hc hH κ κ' = 0 := by
  rw [hu.index_eq_index hσ hc hH κ κ κ' κ, index_def, cylinderClass_comp_snd,
    OrbitCapClass.vsub_self, map_zero, mul_zero, add_zero, sub_self]

/-- The **index of a point of the moduli space** of Floer trajectories from `x₀` to `x₁`, read at
cap classes of the ends: `μ(x₁, κ₁) - μ(x₀, κ₀) + 2 c₁(A)` for the class `A` of the point
(`TauCeti.SmoothTwoForm.FloerModuliSpace.cylinderClass`). It is the index
`TauCeti.SmoothTwoForm.IsFloerTrajectory.index` of any trajectory which represents the point
(`TauCeti.SmoothTwoForm.FloerModuliSpace.index_mk`). -/
def _root_.TauCeti.SmoothTwoForm.FloerModuliSpace.index (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) (q : FloerModuliSpace σ H J x₀.val x₁.val) : ℤ :=
  CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₁, κ₁⟩ -
    CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₀, κ₀⟩ +
    2 * PeriodGroup.chern _ _ (FloerModuliSpace.cylinderClass κ₀ κ₁ q)

/-- The defining equation of `TauCeti.SmoothTwoForm.FloerModuliSpace.index`. -/
theorem _root_.TauCeti.SmoothTwoForm.FloerModuliSpace.index_def (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) (q : FloerModuliSpace σ H J x₀.val x₁.val) :
    FloerModuliSpace.index hσ hc hH κ₀ κ₁ q = CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₁, κ₁⟩ -
      CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₀, κ₀⟩ +
      2 * PeriodGroup.chern _ _ (FloerModuliSpace.cylinderClass κ₀ κ₁ q) :=
  (rfl)

/-- **On a trivial period group the index is the difference of the gradings** of the ends. The
period group is trivial when the area and the first Chern number of every sphere vanish
(`TauCeti.Floer.SphericalPeriodGroup.subsingleton_iff`), as in a symplectically aspherical
manifold. -/
theorem _root_.TauCeti.SmoothTwoForm.FloerModuliSpace.index_eq_sub_of_subsingleton
    [Subsingleton (SphericalPeriodGroup a c)] (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) (q : FloerModuliSpace σ H J x₀.val x₁.val) :
    FloerModuliSpace.index hσ hc hH κ₀ κ₁ q = CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₁, κ₁⟩ -
      CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₀, κ₀⟩ := by
  rw [FloerModuliSpace.index_def, Subsingleton.elim (FloerModuliSpace.cylinderClass κ₀ κ₁ q) 0,
    map_zero, mul_zero, add_zero]

/-- The index of the point of the moduli space represented by a Floer trajectory is the index of the
trajectory. -/
@[simp]
theorem _root_.TauCeti.SmoothTwoForm.FloerModuliSpace.index_mk
    (f : floerTrajectorySpace σ H J x₀.val x₁.val) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) :
    FloerModuliSpace.index hσ hc hH κ₀ κ₁ (Quotient.mk _ f) =
      (mem_floerTrajectorySpace.1 f.property).index hσ hc hH κ₀ κ₁ :=
  (rfl)

/-- **The index of a point of the moduli space does not depend on the cap classes** of the ends. -/
theorem _root_.TauCeti.SmoothTwoForm.FloerModuliSpace.index_eq_index
    (κ₀ κ₀' : OrbitCapClass a c x₀) (κ₁ κ₁' : OrbitCapClass a c x₁)
    (q : FloerModuliSpace σ H J x₀.val x₁.val) :
    FloerModuliSpace.index hσ hc hH κ₀ κ₁ q = FloerModuliSpace.index hσ hc hH κ₀' κ₁' q := by
  induction q using Quotient.inductionOn with
  | h f =>
    rw [FloerModuliSpace.index_mk, FloerModuliSpace.index_mk]
    exact (mem_floerTrajectorySpace.1 f.property).index_eq_index hσ hc hH κ₀ κ₀' κ₁ κ₁'

/-- The index of a Floer trajectory has the parity of the difference of the gradings of its ends. -/
theorem even_index_sub (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) :
    Even (hu.index hσ hc hH κ₀ κ₁ - (CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₁, κ₁⟩ -
      CappedOrbit.hamiltonianGrading hσ hc hH ⟨x₀, κ₀⟩)) := by
  rw [index_def, add_sub_cancel_left]
  exact even_two_mul _

section Energy

variable (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J t x))

include hHper hJ hJper hJt

/-- **The energy identity.** The energy of a Floer trajectory from `x₀` to `x₁` is
`𝒜_H(x₁, κ₁) - 𝒜_H(x₀, κ₀) + σ(A)`, where `A` is the class of the trajectory relative to the cap
classes `κ₀` and `κ₁`. -/
theorem setIntegral_floerEnergyDensity_eq_action_sub_action_add_area
    (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) :
    ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      CappedOrbit.hamiltonianAction hσ ha hH ⟨x₁, κ₁⟩ -
        CappedOrbit.hamiltonianAction hσ ha hH ⟨x₀, κ₀⟩ +
        PeriodGroup.area _ _ (hu.cylinderClass κ₀ κ₁) := by
  have hω := hσ.isNondegenerate
  have hX := hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH
  have hae : ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] univ ×ˢ Icc 0 1 :=
    Measure.set_prod_ae_eq .rfl Ico_ae_eq_Icc
  have hcurv : (fun z ↦ σ.hamiltonianCurvature (fun _ _ ↦ 0) (fun w ↦ H w.2) z (u z)) =
      fun _ ↦ 0 := funext fun z ↦ σ.hamiltonianCurvature_cylindrical H z (u z)
  have hE := hω.integral_floerEnergyDensity_eq_action_sub_action_of_hasLoopLimit (c₀ := 0)
    (hσ := hσ₁) (hdσ := hdσ) (a := a) (c := c) (H₀ := H) (H₁ := H)
    (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2) contMDiff_const
    ((hH.comp (contDiff_snd.contMDiff.prodMap contMDiff_id)).of_le (by simp))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (hu.contMDiff hω hH hJ) (fun z ↦ hu.apply_add_one z.1 z.2)
    (fun _ ↦ rfl) (hu.integrableOn.congr_set_ae hae.symm)
    (by rw [hcurv]; exact integrableOn_zero) hu.tendsto_cylinderLoops_atBot
    hu.tendsto_cylinderLoops_atTop (hu.hasLoopLimit_atBot hω hH hHper hJ hJper hJt)
    (hu.hasLoopLimit_atTop hω hH hHper hJ hJper hJt) (ha _) (ha _)
    (exists_isSmoothBasedCap_orbitLoop hX x₀) (exists_isSmoothBasedCap_orbitLoop hX x₁)
    (OrbitCapClass.toSphericalCapClass κ₀) (OrbitCapClass.toSphericalCapClass κ₁)
  -- Classes of the period group act on orbit cap classes with the opposite sign.
  have hA : hu.cylinderClass κ₀ κ₁ =
      SphericalCapClass.transportAlong hu.loopHomotopy (OrbitCapClass.toSphericalCapClass κ₁) -ᵥ
        OrbitCapClass.toSphericalCapClass κ₀ := by
    rw [cylinderClass_def, OrbitCapClass.vsub_def, OrbitCapClass.toSphericalCapClass_transportAlong,
      SphericalCapClass.neg_vsub_eq_vsub_rev]
  rw [setIntegral_congr_set hae, hE, ← hA, hcurv]
  simp only [CappedOrbit.action_def, integral_zero, sub_zero]

/-- **The strict action inequality along a Floer trajectory which depends on `s`.** For cap classes
`κ₀` and `κ₁` of the ends of the trajectory, `𝒜_H(x₀, κ₀) < 𝒜_H(x₁, κ₁) + σ(A)`, where `A` is its
class. In particular the capped action increases strictly from `(x₀, κ₀)` to `(x₁, κ₁)` if
`A = 0`. -/
theorem hamiltonianAction_lt_add_area_cylinderClass_of_exists_ne
    (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) (hns : ∃ s t, u (s, t) ≠ u (0, t)) :
    CappedOrbit.hamiltonianAction hσ ha hH ⟨x₀, κ₀⟩ <
      CappedOrbit.hamiltonianAction hσ ha hH ⟨x₁, κ₁⟩ +
        PeriodGroup.area _ _ (hu.cylinderClass κ₀ κ₁) := by
  have hE := hu.setIntegral_floerEnergyDensity_pos_of_exists_ne hσ.isNondegenerate
    (hH.of_le (by simp)) hJt hns
  rw [hu.setIntegral_floerEnergyDensity_eq_action_sub_action_add_area hσ ha hH hHper hJ hJper hJt
    κ₀ κ₁] at hE
  linarith

/-- **The strict action inequality along a Floer trajectory of nonzero index.** The inequality
`𝒜_H(x₀, κ₀) < 𝒜_H(x₁, κ₁) + σ(A)` of
`TauCeti.SmoothTwoForm.IsFloerTrajectory.hamiltonianAction_lt_add_area_cylinderClass_of_exists_ne`
holds for trajectories of nonzero index, since a stationary trajectory has index `0`. -/
theorem hamiltonianAction_lt_add_area_cylinderClass_of_index_ne_zero
    (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) (h : hu.index hσ hc hH κ₀ κ₁ ≠ 0) :
    CappedOrbit.hamiltonianAction hσ ha hH ⟨x₀, κ₀⟩ <
      CappedOrbit.hamiltonianAction hσ ha hH ⟨x₁, κ₁⟩ +
        PeriodGroup.area _ _ (hu.cylinderClass κ₀ κ₁) := by
  refine hu.hamiltonianAction_lt_add_area_cylinderClass_of_exists_ne hσ ha hH hHper hJ hJper hJt
    κ₀ κ₁ ?_
  by_contra! hst
  obtain ⟨h₀₁, rfl⟩ := hu.eq_of_forall_apply_eq hst
  obtain rfl : x₀ = x₁ := Subtype.ext h₀₁
  exact h (hu.index_comp_snd hσ hc hH κ₀ κ₁)

/-- **The energy of a Floer trajectory in a spherically monotone manifold** is
`(τ / 2) ind(u) + Â_H(x₁) - Â_H(x₀)`, if the area of every spherical class is `τ` times its first
Chern number. In particular the right-hand side does not depend on the cap classes. -/
theorem setIntegral_floerEnergyDensity_eq_mul_index_add_augmentedAction_sub
    (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
    (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) :
    ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      τ / 2 * hu.index hσ hc hH κ₀ κ₁ + augmentedAction τ hσ ha hc hH x₁ -
        augmentedAction τ hσ ha hc hH x₀ := by
  rw [hu.setIntegral_floerEnergyDensity_eq_action_sub_action_add_area hσ ha hH hHper hJ hJper hJt
      κ₀ κ₁,
    PeriodGroup.area_eq_mul_chern (ω := a.comp (sphericalClasses M 1).subtype)
      (c := c.comp (sphericalClasses M 1).subtype) fun s ↦ hmon _ s.property,
    augmentedAction_eq hσ ha hc hH hmon ⟨x₁, κ₁⟩, augmentedAction_eq hσ ha hc hH hmon ⟨x₀, κ₀⟩,
    index_def]
  push_cast
  ring

end Energy

/-- **The energy of a chain of Floer trajectories in a spherically monotone manifold** from `γ 0` to
`γ m` is `(τ / 2) ∑ ind + Â_H(γ m) - Â_H(γ 0)`: the augmented actions of the intermediate orbits
cancel. -/
theorem sum_setIntegral_floerEnergyDensity_eq_mul_sum_index_add_augmentedAction_sub
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J t x))
    (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s) {m : ℕ}
    {γ : Fin (m + 1) → contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
    {w : Fin m → ℝ × ℝ → M}
    (hw : ∀ i : Fin m, IsFloerTrajectory σ H J (γ i.castSucc).val (γ i.succ).val (w i))
    (κ : ∀ j, OrbitCapClass a c (γ j)) :
    ∑ i, ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i) z =
      τ / 2 * ∑ i : Fin m, (hw i).index hσ hc hH (κ i.castSucc) (κ i.succ) +
        augmentedAction τ hσ ha hc hH (γ (Fin.last m)) - augmentedAction τ hσ ha hc hH (γ 0) := by
  simp only [fun i ↦ (hw i).setIntegral_floerEnergyDensity_eq_mul_index_add_augmentedAction_sub hσ
    ha hc hH hHper hJ hJper hJt hmon (κ i.castSucc) (κ i.succ), add_sub_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Int.cast_sum,
    Fin.sum_univ_succ_sub_castSucc fun j ↦ augmentedAction τ hσ ha hc hH (γ j)]

/-- The sum of the indices along a chain of Floer trajectories has the parity of the difference of
the gradings of its ends. -/
theorem even_sum_index_sub {m : ℕ}
    {γ : Fin (m + 1) → contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
    {w : Fin m → ℝ × ℝ → M}
    (hw : ∀ i : Fin m, IsFloerTrajectory σ H J (γ i.castSucc).val (γ i.succ).val (w i))
    (κ : ∀ j, OrbitCapClass a c (γ j)) :
    Even (∑ i : Fin m, (hw i).index hσ hc hH (κ i.castSucc) (κ i.succ) -
      (CappedOrbit.hamiltonianGrading hσ hc hH ⟨γ (Fin.last m), κ (Fin.last m)⟩ -
        CappedOrbit.hamiltonianGrading hσ hc hH ⟨γ 0, κ 0⟩)) := by
  rw [← Fin.sum_univ_succ_sub_castSucc fun j ↦ CappedOrbit.hamiltonianGrading hσ hc hH ⟨γ j, κ j⟩,
    ← Finset.sum_sub_distrib]
  exact Finset.even_sum _ fun i _ ↦ (hw i).even_index_sub hσ hc hH (κ i.castSucc) (κ i.succ)

end Index

end TauCeti.SmoothTwoForm.IsFloerTrajectory
