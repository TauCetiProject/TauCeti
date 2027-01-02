/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Count.Basic
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Cylinder
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.UniformConvergence
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Nondegenerate rigid continuation cylinders are isolated

Let `(M, σ)` be a closed symplectic manifold and `(H, J)` continuation data from `(H₀, J₀)` to
`(H₁, J₁)` whose one-periodic orbits at both ends are nondegenerate. A continuation cylinder `f` is
nondegenerate if its linearized Floer operator is an isomorphism
(`TauCeti.SmoothTwoForm.HasBijectiveCylinderFloerLinearization`). This file shows that `f` is then
isolated in `C(ℝ × ℝ, M)`, in the topology of locally uniform convergence, among the continuation
cylinders with the same ends and the same class in the period group. So for regular data the spaces
of rigid continuation cylinders, whose points the continuation map counts, are discrete.

The energy of a continuation cylinder is determined by its ends, the area of its class and the
integral of the curvature of the data along it, which is continuous in the cylinder. So no energy is
lost when continuation cylinders with the ends and the class of `f` converge to `f` locally
uniformly. Then they converge uniformly on the cylinder
(`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.`
`eventually_forall_mem_of_tendsto_setIntegral_floerEnergyDensity`), and uniformly near `f` there is
no other solution (`TauCeti.SmoothTwoForm.IsFloerChart.exists_isOpen_forall_eq_of_periodic`).

Data are not invariant under translations in `s`, so unlike Floer trajectories the cylinders
themselves, and not their classes up to translation, are isolated.

## Main results

* `TauCeti.SmoothTwoForm.HasBijectiveCylinderFloerLinearization.`
  `eventually_nhds_isFiniteEnergyContinuationCylinder_eq`: nondegenerate continuation cylinders are
  isolated among those with the same ends and the same area.
* `TauCeti.SmoothTwoForm.isDiscrete_rigidContinuationCylinderSpace`: for regular data the space of
  rigid continuation cylinders of a given class is discrete.

This is the cylinder counterpart of
`TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Isolation`, whose argument is adapted
here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229, Lecture 3, on continuation maps.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. **133** (1995), 483–524, on the counts of continuation cylinders.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.1, on moduli spaces near regular curves.
-/

public section

open AlgebraicTopology Complex Filter Function HomotopyGroup MeasureTheory Set TauCeti.Floer
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hD : IsContinuationData hσ.isNondegenerate H₀ H₁ J₀ J₁ H J)
  (hnd₀ : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (y 0))
  (hnd₁ : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (y 0))

include ha hD in
/-- **No energy is lost at fixed ends and area.** If continuation cylinders `u k` with the same ends
as a continuation cylinder `v`, and classes of the same area, converge to `v` at every point, then
their energies converge to the energy of `v`. -/
theorem IsFiniteEnergyContinuationCylinder.tendsto_setIntegral_floerEnergyDensity
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hu : ∀ k, IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val (u k))
    (hv : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val v)
    (harea : ∀ k, PeriodGroup.area _ _ ((hu k).cylinderClass κ₀ κ₁) =
      PeriodGroup.area _ _ (hv.cylinderClass κ₀ κ₁))
    (hlim : ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (v z))) :
    Tendsto (fun k ↦ ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) H (u k) z) atTop
      (𝓝 (∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0) H v z)) := by
  have hcurv := hD.tendsto_setIntegral_hamiltonianCurvature
    (fun k ↦ (hu k).contMDiff_one.continuous) hlim
  simp only [fun k ↦ (hu k).setIntegral_floerEnergyDensity_eq_action_sub_action_add_area_sub hσ ha
    hD κ₀ κ₁, harea, hv.setIntegral_floerEnergyDensity_eq_action_sub_action_add_area_sub hσ ha hD
    κ₀ κ₁]
  exact hcurv.const_sub _

include ha hD hnd₀ hnd₁

/-- **Nondegenerate continuation cylinders are isolated.** Let `σ` be a symplectic form on a closed
manifold `M`, and `a` its integral on spherical classes. Let `(H, J)` be continuation data whose
one-periodic orbits at both ends are nondegenerate. If the linearized Floer operator of a
continuation cylinder `f` between contractible orbits is an isomorphism, then near `f` in
`C(ℝ × ℝ, M)` there is no other continuation cylinder with the same ends whose class has the same
area. -/
theorem HasBijectiveCylinderFloerLinearization.eventually_nhds_isFiniteEnergyContinuationCylinder_eq
    {f : C(ℝ × ℝ, M)} (hnu : HasBijectiveCylinderFloerLinearization F σ
      (perturbationOfComponents (fun _ _ ↦ 0) H) J f)
    (hf : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val f)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) :
    ∀ᶠ g : C(ℝ × ℝ, M) in 𝓝 f,
      ∀ hg : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val g,
        PeriodGroup.area _ _ (hg.cylinderClass κ₀ κ₁) =
          PeriodGroup.area _ _ (hf.cylinderClass κ₀ κ₁) → g = f := by
  have hω := hσ.isNondegenerate
  have := Manifold.metrizableSpace I M
  have hKc (z : ℝ × ℝ) (x : M) (v : ℂ) : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry fun z x ↦
      perturbationOfComponents (fun _ _ ↦ 0) H (equivRealProdCLM.symm z) x v) (z, x) := by
    simp only [perturbationOfComponents_apply, ContinuousLinearEquiv.apply_symm_apply, mul_zero,
      zero_add]
    exact contMDiffAt_const.mul ((hD.contMDiff (z, x)).of_le (by simp))
  have h := hnu.eventually_nhds_eq_of_forall_seq hω hKc
    (fun α ↦ (hD.contDiffOn_almostComplex α).of_le (by simp))
    (by simpa only [perturbationOfComponents_one, perturbationOfComponents_I] using
      hf.isComplexLinearMap)
    (P := fun g ↦ ∃ hg : IsFiniteEnergyContinuationCylinder σ H J x₀.val x₁.val g,
      PeriodGroup.area _ _ (hg.cylinderClass κ₀ κ₁) =
        PeriodGroup.area _ _ (hf.cylinderClass κ₀ κ₁))
    (fun g ⟨hg, _⟩ ↦ ⟨(hg.contMDiff hD).of_le (by simp),
      periodic_zero_prodMk_iff.2 hg.apply_add_one,
      by simpa only [perturbationOfComponents_one, perturbationOfComponents_I] using
        hg.isComplexLinearMap⟩) fun v hv hlim D hDo hdiag ↦ by
      choose hv' harea using hv
      have hlim' (z : ℝ × ℝ) : Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ v p.1 p.2) (atTop ×ˢ 𝓝 z)
          (𝓝 (f z)) := by
        have h : Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ (v p.1, p.2)) (atTop ×ˢ 𝓝 z) (𝓝 (f, z)) :=
          nhds_prod_eq (x := f) (y := z) ▸ hlim.prodMap tendsto_id
        exact (continuous_eval.tendsto (f, z)).comp h
      exact hf.eventually_forall_mem_of_tendsto_setIntegral_floerEnergyDensity hD hv' hlim'
        (IsFiniteEnergyContinuationCylinder.tendsto_setIntegral_floerEnergyDensity hσ ha hD κ₀ κ₁
          hv' hf harea fun z ↦ (hlim' z).comp (tendsto_id.prodMk tendsto_const_nhds))
        (fun y hy ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
          (hD.contMDiff_left.of_le (by simp)) hy (hnd₀ y hy))
        (fun y hy ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
          (hD.contMDiff_right.of_le (by simp)) hy (hnd₁ y hy)) hDo hdiag
  exact h.mono fun g hg hg' harea ↦ hg ⟨hg', harea⟩

/-- **For regular data the rigid continuation cylinders of a given class form a discrete set.** Let
`σ` be a symplectic form on a closed manifold `M`, and `a` its integral on spherical classes. Let
`(H, J)` be continuation data whose one-periodic orbits at both ends are nondegenerate. If the
continuation cylinders of index `0` and class `A` relative to the cap classes `κ₀` and `κ₁` are
nondegenerate, then they form a discrete subset of `C(ℝ × ℝ, M)`. For data with `J` compatible with
`σ`, it is enough for nondegeneracy that the linearized operator is onto
(`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.`
`exists_isFloerChart_hasBijectiveCylinderFloerLinearization_of_surjective`). -/
theorem isDiscrete_rigidContinuationCylinderSpace
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) (A : SphericalPeriodGroup a c)
    (hreg : ∀ u ∈ rigidContinuationCylinderSpace hσ hc hD.contMDiff_left hD.contMDiff_right H J
        κ₀ κ₁ A,
      HasBijectiveCylinderFloerLinearization F σ (perturbationOfComponents (fun _ _ ↦ 0) H) J u) :
    IsDiscrete (rigidContinuationCylinderSpace hσ hc hD.contMDiff_left hD.contMDiff_right H J
      κ₀ κ₁ A) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro f hfA
  obtain ⟨hf, -, hA⟩ := mem_rigidContinuationCylinderSpace.1 hfA
  obtain ⟨U, hU, hUo, hfU⟩ := eventually_nhds_iff.1 <|
    (hreg f hfA).eventually_nhds_isFiniteEnergyContinuationCylinder_eq hσ ha hD hnd₀ hnd₁ hf κ₀ κ₁
  refine ⟨U, hUo, subset_antisymm ?_ (singleton_subset_iff.2 ⟨hfU, hfA⟩)⟩
  rintro g ⟨hgU, hgA⟩
  obtain ⟨hg, -, hA'⟩ := mem_rigidContinuationCylinderSpace.1 hgA
  exact hU g hgU hg (congrArg _ (hA'.trans hA.symm))

end TauCeti.SmoothTwoForm
