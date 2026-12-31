/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.FiniteEnergyCylinder
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Index
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.CapClass

/-!
# The class, the index and the energy of a continuation cylinder

Let `(M, σ)` be a closed symplectic manifold, let `(H, J)` be continuation data from `(H₀, J₀)` to
`(H₁, J₁)` (`TauCeti.SmoothTwoForm.IsContinuationData`), and let `u` be a continuation cylinder from
a contractible one-periodic orbit `x₀` of `H₀` to a contractible one-periodic orbit `x₁` of `H₁`.
The **class** `A` of `u` relative to cap classes `κ₀`, `κ₁` of its ends is the class of the period
group by which `κ₀` differs from the cap of `x₀` obtained by following `κ₁` along `u`
(`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.cylinderClass`). The **index** of `u` is

`μ_{H₁}(x₁, κ₁) - μ_{H₀}(x₀, κ₀) + 2 c₁(A)`,

where `μ` is the Conley–Zehnder grading
(`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.index`). It does not depend on the cap
classes. If the orbits are nondegenerate it is the Fredholm index of the linearized Floer operator
along `u` (`TauCeti.Floer.IsUnitaryCylinderFrame.index_jetOperator_floerFrameConformalJetCoeff`).
There are no translations to divide by, so the rigid cylinders, those which a continuation map
counts, are the ones of index `0`.

The energy of `u` is

`𝒜_{H₁}(x₁, κ₁) - 𝒜_{H₀}(x₀, κ₀) + σ(A) - ∫ ∂ₛH(u)`,

for the capped actions `𝒜`. The last term is bounded for all `u`, so the energy of `u` is bounded by
the area of its class, and the action does not increase by more than a constant from `(x₁, κ₁)` to
`(x₀, κ₀)` if `A = 0`.

For data that do not depend on `s` the class and the index are those of a Floer trajectory.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.cylinderClass`: the class of a
  continuation cylinder in the period group.
* `TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.index`: the index of a continuation
  cylinder.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder`:

* `hasLoopLimit_atTop`, `hasLoopLimit_atBot`: the loops converge to the ends in `C¹`.
* `cylinderClass_sub_cylinderClass`, `cylinderClass_vadd_vadd`: the recapping laws of the class.
* `index_eq_index`: the index does not depend on the cap classes.
* `setIntegral_floerEnergyDensity_eq_action_sub_action_add_area_sub`: the energy identity.
* `hamiltonianAction_le_add_area_cylinderClass_add`: the action bound.

In the namespace `TauCeti.SmoothTwoForm.IsFloerTrajectory`:

* `cylinderClass_isFiniteEnergyContinuationCylinder`, `index_isFiniteEnergyContinuationCylinder`:
  agreement with the class and the index of a Floer trajectory.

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

namespace TauCeti.SmoothTwoForm

open Floer

namespace IsFiniteEnergyContinuationCylinder

section LoopLimit

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {hω : ω.IsNondegenerate} {H₀ H₁ : ℝ → M → ℝ}
  {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {H : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x₀ x₁ : ℝ → M}
  {u : ℝ × ℝ → M}

/-- The loops of a continuation cylinder converge to `x₁` in `C¹` as `s → ∞`. -/
theorem hasLoopLimit_atTop (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u) : HasLoopLimit I u x₁ :=
  .of_mem_periodicSolutions (a := 0)
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hD.contMDiff_right)
    (hu.right_mem_periodicSolutions hD) hu.contMDiff_one.contMDiffOn
    fun t ↦ by simpa using hu.tendsto_tangentBundle_mfderiv_atTop hD t (0, 1)

/-- The loops of a continuation cylinder converge to `x₀` in `C¹` as `s → -∞`. -/
theorem hasLoopLimit_atBot (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u) :
    HasLoopLimit I (fun z ↦ u (-z.1, z.2)) x₀ :=
  .comp_neg_fst_of_mem_periodicSolutions (a := 0)
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hD.contMDiff_left)
    (hu.left_mem_periodicSolutions hD) hu.contMDiff_one.contMDiffOn
    fun t ↦ by simpa using hu.tendsto_tangentBundle_mfderiv_atBot hD t (0, 1)

end LoopLimit

section Loops

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M} {H₀ H₁ : ℝ → M → ℝ}
  {H : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
  {u : ℝ × ℝ → M}

/-- The loops of a continuation cylinder converge, as maps of the unit interval, to the loop of the
orbit `x₁` as `s → ∞`. -/
theorem tendsto_cylinderLoops_atTop
    (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u) :
    Tendsto (cylinderLoops u hu.contMDiff_one.continuous) atTop
      (𝓝 (orbitLoop x₁).toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦ by
    rw [Path.coe_toContinuousMap, orbitLoop_apply]
    exact (hu.tendsto_atTop t).comp (tendsto_id.prodMap (continuous_subtypeVal.tendsto t))

/-- The loops of a continuation cylinder converge, as maps of the unit interval, to the loop of the
orbit `x₀` as `s → -∞`. -/
theorem tendsto_cylinderLoops_atBot
    (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u) :
    Tendsto (cylinderLoops u hu.contMDiff_one.continuous) atBot
      (𝓝 (orbitLoop x₀).toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦ by
    rw [Path.coe_toContinuousMap, orbitLoop_apply]
    exact (hu.tendsto_atBot t).comp (tendsto_id.prodMap (continuous_subtypeVal.tendsto t))

/-- The free homotopy of loops from `x₁` to `x₀` swept out by a continuation cylinder
(`TauCeti.cylinderLoopHomotopy`). -/
abbrev loopHomotopy (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u) :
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
  {H₀ H₁ : ℝ → M → ℝ} {H : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
  {u : ℝ × ℝ → M}

/-- **The class of a continuation cylinder** from `x₀` to `x₁` relative to cap classes `κ₀` and `κ₁`
of its ends: the class of the period group by which `κ₀` differs from the cap class of `x₀` obtained
by following `κ₁` along the cylinder. -/
def cylinderClass (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) : SphericalPeriodGroup a c :=
  κ₀ -ᵥ OrbitCapClass.transportAlong hu.loopHomotopy κ₁

/-- The defining equation of
`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.cylinderClass`. -/
theorem cylinderClass_def (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) :
    hu.cylinderClass κ₀ κ₁ = κ₀ -ᵥ OrbitCapClass.transportAlong hu.loopHomotopy κ₁ :=
  (rfl)

/-- The class of a continuation cylinder vanishes exactly when following `κ₁` along it gives
`κ₀`. -/
@[simp]
theorem cylinderClass_eq_zero_iff (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u)
    {κ₀ : OrbitCapClass a c x₀} {κ₁ : OrbitCapClass a c x₁} :
    hu.cylinderClass κ₀ κ₁ = 0 ↔ κ₀ = OrbitCapClass.transportAlong hu.loopHomotopy κ₁ := by
  rw [cylinderClass_def, OrbitCapClass.vsub_def, neg_eq_zero, SphericalCapClass.vsub_eq_zero_iff_eq,
    OrbitCapClass.toSphericalCapClass.injective.eq_iff]

/-- **The recapping law.** The classes of a continuation cylinder relative to two choices of cap
classes of its ends differ by the class by which the caps of `x₀` differ, minus that by which the
caps of `x₁` differ. This needs no path-connectedness; for the action of the period group on the cap
classes see `TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.cylinderClass_vadd_vadd`. -/
theorem cylinderClass_sub_cylinderClass
    (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u)
    (κ₀ κ₀' : OrbitCapClass a c x₀) (κ₁ κ₁' : OrbitCapClass a c x₁) :
    hu.cylinderClass κ₀ κ₁ - hu.cylinderClass κ₀' κ₁' = (κ₀ -ᵥ κ₀') - (κ₁ -ᵥ κ₁') := by
  rw [cylinderClass_def, cylinderClass_def, sub_eq_sub_iff_add_eq_add,
    ← OrbitCapClass.transportAlong_vsub_transportAlong hu.loopHomotopy κ₁ κ₁',
    OrbitCapClass.vsub_add_vsub_cancel, OrbitCapClass.vsub_add_vsub_cancel]

/-- **The recapping law** for the action of the period group. Recapping the ends by classes `B₀` and
`B₁` of the period group changes the class of a continuation cylinder by `B₀ - B₁`. -/
@[simp]
theorem cylinderClass_vadd_vadd [PathConnectedSpace M]
    (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u)
    (B₀ B₁ : SphericalPeriodGroup a c)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) :
    hu.cylinderClass (B₀ +ᵥ κ₀) (B₁ +ᵥ κ₁) = hu.cylinderClass κ₀ κ₁ + B₀ - B₁ := by
  rw [add_sub_assoc, ← sub_eq_iff_eq_add', cylinderClass_sub_cylinderClass, vadd_vsub, vadd_vsub]

/-- For data that do not depend on `s`, the class of a Floer trajectory as a continuation cylinder
is its class as a Floer trajectory. -/
@[simp]
theorem
    _root_.TauCeti.SmoothTwoForm.IsFloerTrajectory.cylinderClass_isFiniteEnergyContinuationCylinder
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
    (hu : IsFloerTrajectory σ H₁ J x₀.val x₁.val u) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) :
    hu.isFiniteEnergyContinuationCylinder.cylinderClass κ₀ κ₁ = hu.cylinderClass κ₀ κ₁ := by
  rw [cylinderClass_def, IsFloerTrajectory.cylinderClass_def]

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
  {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {H : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
  {u : ℝ × ℝ → M}

variable (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₀))
  (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₁))

/-- The **index** `μ_{H₁}(x₁, κ₁) - μ_{H₀}(x₀, κ₀) + 2 c₁(A)` of a continuation cylinder from `x₀`
to `x₁`, read at cap classes of its ends, where `A` is the class of the cylinder
(`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.cylinderClass`). For nondegenerate orbits
it is the index of the linearized Floer operator along the cylinder
(`TauCeti.Floer.IsUnitaryCylinderFrame.index_jetOperator_floerFrameConformalJetCoeff`). -/
def index (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) : ℤ :=
  CappedOrbit.hamiltonianGrading hσ hc hH₁ ⟨x₁, κ₁⟩ -
    CappedOrbit.hamiltonianGrading hσ hc hH₀ ⟨x₀, κ₀⟩ +
    2 * PeriodGroup.chern _ _ (hu.cylinderClass κ₀ κ₁)

/-- The defining equation of `TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.index`. -/
theorem index_def (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) :
    hu.index hσ hc hH₀ hH₁ κ₀ κ₁ = CappedOrbit.hamiltonianGrading hσ hc hH₁ ⟨x₁, κ₁⟩ -
      CappedOrbit.hamiltonianGrading hσ hc hH₀ ⟨x₀, κ₀⟩ +
      2 * PeriodGroup.chern _ _ (hu.cylinderClass κ₀ κ₁) :=
  (rfl)

/-- **The index does not depend on the cap classes.** Recapping an end changes its grading by twice
the first Chern number of the sphere glued in, and the class `A` accordingly. -/
theorem index_eq_index (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u)
    (κ₀ κ₀' : OrbitCapClass a c x₀) (κ₁ κ₁' : OrbitCapClass a c x₁) :
    hu.index hσ hc hH₀ hH₁ κ₀ κ₁ = hu.index hσ hc hH₀ hH₁ κ₀' κ₁' := by
  -- The two classes differ by those of the changes of caps.
  have hA := congrArg (PeriodGroup.chern _ _) (hu.cylinderClass_sub_cylinderClass κ₀ κ₀' κ₁ κ₁')
  rw [map_sub, map_sub] at hA
  rw [index_def, index_def]
  linear_combination 2 * hA -
    CappedOrbit.hamiltonianGrading_sub_hamiltonianGrading hσ hc hH₀ κ₀ κ₀' +
    CappedOrbit.hamiltonianGrading_sub_hamiltonianGrading hσ hc hH₁ κ₁ κ₁'

/-- For data that do not depend on `s`, the index of a Floer trajectory as a continuation cylinder
is its index as a Floer trajectory. -/
@[simp]
theorem _root_.TauCeti.SmoothTwoForm.IsFloerTrajectory.index_isFiniteEnergyContinuationCylinder
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}
    (hu : IsFloerTrajectory σ H₁ J x₀.val x₁.val u) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) :
    hu.isFiniteEnergyContinuationCylinder.index hσ hc hH₁ hH₁ κ₀ κ₁ = hu.index hσ hc hH₁ κ₀ κ₁ := by
  rw [index_def, IsFloerTrajectory.index_def, hu.cylinderClass_isFiniteEnergyContinuationCylinder]

/-- **The energy identity.** The energy of a continuation cylinder from `x₀` to `x₁` is
`𝒜_{H₁}(x₁, κ₁) - 𝒜_{H₀}(x₀, κ₀) + σ(A) - ∫ ∂ₛH(u)`, where `A` is the class of the cylinder relative
to the cap classes `κ₀` and `κ₁`, and `∂ₛH` is the curvature of the data. -/
theorem setIntegral_floerEnergyDensity_eq_action_sub_action_add_area_sub
    (hD : IsContinuationData hσ.isNondegenerate H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) :
    ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) H u z =
      CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_right ⟨x₁, κ₁⟩ -
        CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_left ⟨x₀, κ₀⟩ +
        PeriodGroup.area _ _ (hu.cylinderClass κ₀ κ₁) -
        ∫ z in univ ×ˢ Icc 0 1, σ.hamiltonianCurvature (fun _ _ ↦ 0) H z (u z) := by
  have hω := hσ.isNondegenerate
  have hae : ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] univ ×ˢ Icc 0 1 :=
    Measure.set_prod_ae_eq .rfl Ico_ae_eq_Icc
  obtain ⟨r, -, hr₀, hr₁⟩ := hD.exists_forall_eq
  obtain ⟨C, hC⟩ := hD.exists_forall_abs_setIntegral_hamiltonianCurvature_le
  have hE := hω.integral_floerEnergyDensity_eq_action_sub_action_of_hasLoopLimit (c₀ := r)
    (hσ := hσ₁) (hdσ := hdσ) (a := a) (c := c) (H₀ := H₀) (H₁ := H₁)
    (Ks := fun _ _ ↦ 0) (Kt := H) contMDiff_const (hD.contMDiff.of_le (by simp))
    (fun z hz ↦ (hr₀ z hz).1) (fun z hz ↦ (hr₁ z hz).1) (hu.contMDiff hD)
    (fun z ↦ hu.apply_add_one z.1 z.2) (fun _ ↦ rfl) (hu.integrableOn.congr_set_ae hae.symm)
    (hC u hu.contMDiff_one.continuous).1 hu.tendsto_cylinderLoops_atBot
    hu.tendsto_cylinderLoops_atTop (hu.hasLoopLimit_atBot hD) (hu.hasLoopLimit_atTop hD) (ha _)
    (ha _) (exists_isSmoothBasedCap_orbitLoop
      (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hD.contMDiff_left) x₀)
    (exists_isSmoothBasedCap_orbitLoop
      (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hD.contMDiff_right) x₁)
    (OrbitCapClass.toSphericalCapClass κ₀) (OrbitCapClass.toSphericalCapClass κ₁)
  -- Classes of the period group act on orbit cap classes with the opposite sign.
  have hA : hu.cylinderClass κ₀ κ₁ =
      SphericalCapClass.transportAlong hu.loopHomotopy (OrbitCapClass.toSphericalCapClass κ₁) -ᵥ
        OrbitCapClass.toSphericalCapClass κ₀ := by
    rw [cylinderClass_def, OrbitCapClass.vsub_def, OrbitCapClass.toSphericalCapClass_transportAlong,
      SphericalCapClass.neg_vsub_eq_vsub_rev]
  rw [setIntegral_congr_set hae, hE, ← hA]
  simp only [CappedOrbit.action_def]

/-- **The action bound along a continuation cylinder.** If the integrated curvature of the data
along the cylinder is at least `-C`, then `𝒜_{H₀}(x₀, κ₀) ≤ 𝒜_{H₁}(x₁, κ₁) + σ(A) + C` for cap
classes `κ₀` and `κ₁` of the ends, where `A` is the class of the cylinder. -/
theorem hamiltonianAction_le_add_area_cylinderClass_add
    (hD : IsContinuationData hσ.isNondegenerate H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val u) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) {C : ℝ}
    (hC : -C ≤ ∫ z in univ ×ˢ Icc 0 1, σ.hamiltonianCurvature (fun _ _ ↦ 0) H z (u z)) :
    CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_left ⟨x₀, κ₀⟩ ≤
      CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_right ⟨x₁, κ₁⟩ +
        PeriodGroup.area _ _ (hu.cylinderClass κ₀ κ₁) + C := by
  have hE : 0 ≤ ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) H u z :=
    integral_nonneg fun z ↦ hu.floerEnergyDensity_nonneg hσ.isNondegenerate z (hD.tames z _)
  rw [hu.setIntegral_floerEnergyDensity_eq_action_sub_action_add_area_sub hσ ha hD κ₀ κ₁] at hE
  linarith

end Index

end IsFiniteEnergyContinuationCylinder

end TauCeti.SmoothTwoForm
