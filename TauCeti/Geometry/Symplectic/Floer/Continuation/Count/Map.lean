/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Count.Basic
public import TauCeti.Geometry.Symplectic.Floer.NovikovRing
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Index
public import TauCeti.RingTheory.NovikovModule.Grading
public import TauCeti.RingTheory.NovikovModule.KernelMap
public import TauCeti.RingTheory.NovikovModule.Topology
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Contractible
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The mod-two Floer continuation map in a closed symplectic manifold

Let `(M, σ)` be a closed connected symplectic manifold of dimension `2n`, and let `(H, J)` be
continuation data from `(H₀, J₀)` to `(H₁, J₁)` (`TauCeti.SmoothTwoForm.IsContinuationData`), where
the one-periodic orbits of `H₀` and of `H₁` are nondegenerate. The Floer chains of a Hamiltonian
modulo two are the completed combinations of its capped contractible orbits, as for the Floer
differential `TauCeti.SmoothTwoForm.floerDifferential`. This file defines the continuation map

`(Φ f)(p₀) = ∑ f(p₁) #{u}`

from the chains of `H₁` to those of `H₀`, where `u` runs over the continuation cylinders of index
`0` which run from the orbit of `p₀` as `s → -∞` to the orbit of `p₁` as `s → ∞` and for which the
cap of `p₀` is obtained by following that of `p₁` along `u`. The numbers are the counts of
`TauCeti.SmoothTwoForm.continuationCylinderCount` in the class `0`, read modulo two.

* **The map is defined.** If the coefficient is nonzero, the energy identity gives
  `𝒜_{H₀}(p₀) ≤ 𝒜_{H₁}(p₁) + C`, where `-C` is a lower bound of the integrated curvature `∫ ∂ₛH(u)`.
  For fixed `p₁` only finitely many `p₀` of action at least a given level have a nonzero
  coefficient, also if the periods of the action are dense in `ℝ`
  (`finite_setOf_nonempty_rigidContinuationCylinderSpace_and_le_hamiltonianAction`). So the
  coefficients of `Φ f` are finite sums, and `Φ f` is again a completed combination.
* **It is Novikov-linear.** Recapping `p₁` and `p₀` by the same class does not change the
  coefficient, so `Φ` is linear over the Floer Novikov ring of `M` over `ZMod 2`.
* **It shifts the action by at most `C` and preserves the degree.**
* **Constant data.** If the data do not depend on `s` and are regular, in the sense that Floer
  trajectories of index `0` are stationary, then `Φ` is the identity.

The conventions are those of the differential and of the pair-of-pants product
`TauCeti.SmoothTwoForm.pairOfPantsProduct`: inputs are at the ends `s → ∞` and the output is at the
end `s → -∞`.

The coefficients are numbers of cylinders when these are finite in number, as is expected for
regular data in a monotone manifold. A coefficient for which there are infinitely many is `0` by
convention, and then the map has no geometric meaning. The construction itself does not need the
finiteness. That `Φ` commutes with the Floer differentials for regular data is not proved here; it
is reduced to the parity of the numbers of once-broken continuation cylinders in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Count.ChainMap`.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `floerContinuationKernel`: the coefficient of a capped orbit of `H₀` in the image of a capped
  orbit of `H₁`.
* `floerContinuationMap`: the continuation map on completed chains.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `floerContinuationKernel_vadd_vadd`: the recapping law of the coefficients.
* `hamiltonianAction_le_of_nonempty_rigidContinuationCylinderSpace`: the action bound along a rigid
  continuation cylinder.
* `finite_setOf_nonempty_rigidContinuationCylinderSpace_and_le_hamiltonianAction`: only finitely
  many capped outputs of action at least a given level have a rigid continuation cylinder.
* `floerContinuationKernel_mem_novikovModule`: the image of a capped orbit is a completed
  combination.
* `floerContinuationMap_apply_val`: the coefficients of the image of a chain.
* `coeff_coordinates_floerContinuationMap_basis`: the matrix of the continuation map.
* `floerContinuationMap_mem_potentialFiltration`: the shift of the action filtration.
* `floerContinuationMap_mem_gradeBy`: the continuation map preserves the cochain degree.
* `continuous_floerContinuationMap`: continuity.
* `floerContinuationMap_comp_snd`: the continuation map of constant regular data is the identity.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on continuation maps of the completed Floer complex.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer NovikovModule

section Kernel

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H₀ H₁ : ℝ → M → ℝ}
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₀))
  (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H₁))
  (H : ℝ × ℝ → M → ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))

/-- **The coefficients of the continuation map.** The coefficient of the capped orbit `p₀` of `H₀`
in the image of the capped orbit `p₁` of `H₁` is the number modulo two of the continuation cylinders
of index `0` from the orbit of `p₀` to the orbit of `p₁` whose class relative to the two caps is
zero, that is, for which the cap of `p₀` is obtained by following that of `p₁` along the cylinder.
The number is read as `0` if there are infinitely many, as in
`TauCeti.SmoothTwoForm.continuationCylinderCount`. -/
def floerContinuationKernel (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)) : ZMod 2 :=
  continuationCylinderCount hσ hc hH₀ hH₁ H J p₀.2 p₁.2 0

/-- The defining equation of `TauCeti.SmoothTwoForm.floerContinuationKernel`. -/
theorem floerContinuationKernel_def
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)) :
    floerContinuationKernel hσ hc hH₀ hH₁ H J p₁ p₀ =
      continuationCylinderCount hσ hc hH₀ hH₁ H J p₀.2 p₁.2 0 :=
  (rfl)

variable {hσ hc hH₀ hH₁ H J}

/-- If a coefficient of the continuation map is nonzero, there is a continuation cylinder of index
`0` between the two orbits, of class `0` relative to the two caps. -/
theorem nonempty_rigidContinuationCylinderSpace_of_floerContinuationKernel_ne_zero
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t)}
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)}
    (h : floerContinuationKernel hσ hc hH₀ hH₁ H J p₁ p₀ ≠ 0) :
    (rigidContinuationCylinderSpace hσ hc hH₀ hH₁ H J p₀.2 p₁.2 0).Nonempty :=
  nonempty_rigidContinuationCylinderSpace_of_continuationCylinderCount_ne_zero fun h₀ ↦
    h (by rw [floerContinuationKernel_def, h₀, Nat.cast_zero])

/-- **The degree of the coefficients.** If the coefficient of `p₀` in the image of `p₁` is nonzero,
then `μ(p₀) = μ(p₁)`. -/
theorem hamiltonianGrading_eq_of_floerContinuationKernel_ne_zero
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t)}
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)}
    (h : floerContinuationKernel hσ hc hH₀ hH₁ H J p₁ p₀ ≠ 0) :
    CappedOrbit.hamiltonianGrading hσ hc hH₀ p₀ = CappedOrbit.hamiltonianGrading hσ hc hH₁ p₁ := by
  simpa using hamiltonianGrading_eq_of_nonempty_rigidContinuationCylinderSpace
    (nonempty_rigidContinuationCylinderSpace_of_floerContinuationKernel_ne_zero h)

section Action

variable {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hD : IsContinuationData hσ.isNondegenerate H₀ H₁ J₀ J₁ H J)

/-- **The action bound along a rigid continuation cylinder.** Suppose that the integrated curvature
`∫ ∂ₛH(u)` of the data along every continuous map `u` is at least `-C`. If there is a continuation
cylinder of index `0` from the orbit of `p₀` to that of `p₁`, of class `0` relative to the two caps,
then `𝒜_{H₀}(p₀) ≤ 𝒜_{H₁}(p₁) + C`. -/
theorem hamiltonianAction_le_of_nonempty_rigidContinuationCylinderSpace {C : ℝ}
    (hC : ∀ u : ℝ × ℝ → M, Continuous u →
      -C ≤ ∫ z in univ ×ˢ Icc 0 1, σ.hamiltonianCurvature (fun _ _ ↦ 0) H z (u z))
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t)}
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)}
    (h : (rigidContinuationCylinderSpace hσ hc hD.contMDiff_left hD.contMDiff_right H J
      p₀.2 p₁.2 0).Nonempty) :
    CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_left p₀ ≤
      CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_right p₁ + C := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨hu, -, huA⟩ := mem_rigidContinuationCylinderSpace.1 hu
  have := hu.hamiltonianAction_le_add_area_cylinderClass_add hσ ha hD p₀.2 p₁.2
    (hC u hu.contMDiff_one.continuous)
  rwa [huA, map_zero, add_zero] at this

/-- **The action bound of the coefficients.** Suppose that the integrated curvature `∫ ∂ₛH(u)` of
the data along every continuous map `u` is at least `-C`. If the coefficient of `p₀` in the image of
`p₁` is nonzero, then `𝒜_{H₀}(p₀) ≤ 𝒜_{H₁}(p₁) + C`. -/
theorem hamiltonianAction_le_of_floerContinuationKernel_ne_zero {C : ℝ}
    (hC : ∀ u : ℝ × ℝ → M, Continuous u →
      -C ≤ ∫ z in univ ×ˢ Icc 0 1, σ.hamiltonianCurvature (fun _ _ ↦ 0) H z (u z))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t))
    (h : floerContinuationKernel hσ hc hD.contMDiff_left hD.contMDiff_right H J p₁ p₀ ≠ 0) :
    CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_left p₀ ≤
      CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_right p₁ + C :=
  hamiltonianAction_le_of_nonempty_rigidContinuationCylinderSpace ha hD hC
    (nonempty_rigidContinuationCylinderSpace_of_floerContinuationKernel_ne_zero h)

include ha in
/-- The coefficients of the continuation map satisfy the action bound of
`TauCeti.SmoothTwoForm.hamiltonianAction_le_of_floerContinuationKernel_ne_zero` for some `C`. -/
theorem exists_hamiltonianAction_le_of_floerContinuationKernel_ne_zero :
    ∃ C : ℝ, ∀ (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t))
      (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)),
      floerContinuationKernel hσ hc hD.contMDiff_left hD.contMDiff_right H J p₁ p₀ ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_left p₀ ≤
          CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_right p₁ + C := by
  obtain ⟨C, hC⟩ := hD.exists_forall_abs_setIntegral_hamiltonianCurvature_le
  exact ⟨C, hamiltonianAction_le_of_floerContinuationKernel_ne_zero ha hD
    fun u hu ↦ (abs_le.1 (hC u hu).2).1⟩

end Action

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hH₀ hH₁ H J)
  (x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1)
  (κ₁ : OrbitCapClass a c x₁)
  (x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1)
  (κ₀ : OrbitCapClass a c x₀)

/-- **The recapping law of the coefficients.** Recapping both orbits by the same class `B` does not
change the coefficients of the continuation map. -/
@[simp]
theorem floerContinuationKernel_vadd_vadd (B : SphericalPeriodGroup a c) :
    floerContinuationKernel hσ hc hH₀ hH₁ H J ⟨x₁, B +ᵥ κ₁⟩ ⟨x₀, B +ᵥ κ₀⟩ =
      floerContinuationKernel hσ hc hH₀ hH₁ H J ⟨x₁, κ₁⟩ ⟨x₀, κ₀⟩ := by
  simp [floerContinuationKernel_def]

/-- **The coefficients at a recapped output.** Relative to reference caps `κ₁` and `κ₀`, the
coefficient of the output recapped by `B` is the count of rigid continuation cylinders in the class
`-B`. -/
theorem floerContinuationKernel_vadd_right (B : SphericalPeriodGroup a c) :
    floerContinuationKernel hσ hc hH₀ hH₁ H J ⟨x₁, κ₁⟩ ⟨x₀, B +ᵥ κ₀⟩ =
      continuationCylinderCount hσ hc hH₀ hH₁ H J κ₀ κ₁ (-B) := by
  simpa [floerContinuationKernel_def] using congrArg (Nat.cast (R := ZMod 2))
    (continuationCylinderCount_vadd_vadd hσ hc hH₀ hH₁ H J κ₀ κ₁ 0 B 0)

end Recapping

/-- **The coefficients of constant regular data.** Let the data `H_t` and `J_t` not depend on `s`,
and suppose that Floer trajectories of index `0` are stationary, as for regular data. Then the only
rigid continuation cylinders are the stationary cylinders over the orbits, so the coefficients are
those of the identity. -/
theorem floerContinuationKernel_comp_snd [DecidableEq (CappedOrbit a c
      fun t ↦ σ.hamiltonianVectorField (H₁ t))]
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hreg : ∀ ⦃y₀ y₁ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1⦄ ⦃w : ℝ × ℝ → M⦄
      (hw : IsFloerTrajectory σ H₁ J y₀.val y₁.val w) (κ₀ : OrbitCapClass a c y₀)
      (κ₁ : OrbitCapClass a c y₁),
      hw.index hσ hc hH₁ κ₀ κ₁ = 0 → ∀ s t, w (s, t) = w (0, t))
    (p₁ p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t)) :
    floerContinuationKernel hσ hc hH₁ hH₁ (fun z ↦ H₁ z.2) (fun z ↦ J z.2) p₁ p₀ =
      if p₁ = p₀ then 1 else 0 := by
  obtain ⟨x₁, κ₁⟩ := p₁
  obtain ⟨x₀, κ₀⟩ := p₀
  have hω := hσ.isNondegenerate
  -- A rigid cylinder of class `0` is stationary, and its two capped ends agree.
  have key {u : C(ℝ × ℝ, M)} (hu : u ∈ rigidContinuationCylinderSpace hσ hc hH₁ hH₁
      (fun z ↦ H₁ z.2) (fun z ↦ J z.2) κ₀ κ₁ 0) :
      (⟨x₁, κ₁⟩ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t)) = ⟨x₀, κ₀⟩ ∧
        ⇑u = fun z ↦ x₀.val z.2 := by
    obtain ⟨hu, h₀, hA⟩ := mem_rigidContinuationCylinderSpace.1 hu
    have hw := (isFloerTrajectory_iff_isFiniteEnergyContinuationCylinder hω hH₁ hJ x₁.property).2 hu
    obtain ⟨hx, huw⟩ := hw.eq_of_forall_apply_eq (hreg hw κ₀ κ₁
      ((hw.index_def hσ hc hH₁ κ₀ κ₁).trans ((hu.index_def hσ hc hH₁ hH₁ κ₀ κ₁).symm.trans h₀)))
    obtain rfl : x₀ = x₁ := Subtype.ext hx
    refine ⟨?_, huw⟩
    have hA' : hw.cylinderClass κ₀ κ₁ = 0 := hA
    generalize ⇑u = v at hw huw hA'
    subst huw
    rw [IsFloerTrajectory.cylinderClass_comp_snd hw, OrbitCapClass.vsub_eq_zero_iff_eq] at hA'
    rw [hA']
  rw [floerContinuationKernel_def, continuationCylinderCount_def]
  split_ifs with h
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    have hx := contractiblePeriodicSolutions_subset x₁.property
    have hw := isFloerTrajectory_comp_snd (J := J) hω (hH₁.of_le (by simp)) hx
      ((mem_contractiblePeriodicSolutions_iff_exists_isCap
        (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH₁) hx).1 x₁.property)
    rw [ncard_eq_one.2 ⟨⟨_, hw.contMDiff_one.continuous⟩, eq_singleton_iff_unique_mem.2
      ⟨mem_rigidContinuationCylinderSpace.2 ⟨hw.toIsFiniteEnergyContinuationCylinder, ?_, ?_⟩,
        fun u hu ↦ ContinuousMap.ext (congrFun (key hu).2)⟩⟩,
      Nat.cast_one]
    · exact (hw.toIsFiniteEnergyContinuationCylinder.index_def hσ hc hH₁ hH₁ κ₁ κ₁).trans
        ((hw.index_def hσ hc hH₁ κ₁ κ₁).symm.trans (hw.index_comp_snd hσ hc hH₁ κ₁ κ₁))
    · exact (IsFloerTrajectory.cylinderClass_comp_snd hw κ₁ κ₁).trans (OrbitCapClass.vsub_self _)
  · rw [eq_empty_of_forall_notMem fun u hu ↦ h (key hu).1, ncard_empty, Nat.cast_zero]

end Kernel

section Map

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {H : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hD : IsContinuationData hσ.isNondegenerate H₀ H₁ J₀ J₁ H J)
  (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x 0))
  (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x 0))

include ha hnd₀ hnd₁

/-- **Finitely many outputs above every action level.** For a capped orbit `p₁` of `H₁` and every
`T`, only finitely many capped orbits `p₀` of `H₀` of action at least `T` have a continuation
cylinder of index `0` to `p₁` along which the cap of `p₀` is obtained from that of `p₁`, whether or
not these cylinders are finite in number. -/
theorem finite_setOf_nonempty_rigidContinuationCylinderSpace_and_le_hamiltonianAction
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t)) (T : ℝ) :
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t) |
      (rigidContinuationCylinderSpace hσ hc hD.contMDiff_left hD.contMDiff_right H J
        p₀.2 p₁.2 0).Nonempty ∧
        T ≤ CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_left p₀}.Finite := by
  have : Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1) :=
    (hσ.isNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField
      (hD.contMDiff_left.of_le (by simp)) fun γ hγ ↦
        hnd₀ γ (contractiblePeriodicSolutions_subset hγ)).to_subtype
  -- Fix a reference cap `k y` of every orbit `y`.
  let k (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1) :
    OrbitCapClass a c y := Classical.arbitrary _
  -- It suffices to bound the recappings of each orbit by their period.
  refine (forall_finite_ge_iff_forall_finite_vadd_lt
    (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha hD.contMDiff_left) k
    {p₀ | (rigidContinuationCylinderSpace hσ hc hD.contMDiff_left hD.contMDiff_right H J
      p₀.2 p₁.2 0).Nonempty}).2 (fun y L ↦ ?_) T
  -- The cylinders whose left end is recapped by `B` have class `-B`.
  refine ((finite_setOf_continuationCylinderClass_eq_and_area_lt hnd₀ hnd₁ hσ ha hD
    (k y) p₁.2 L).image Neg.neg).subset fun B ⟨h, hL⟩ ↦ ⟨-B, ⟨?_, ?_⟩, neg_neg B⟩
  · have hB := rigidContinuationCylinderSpace_vadd_vadd hσ hc hD.contMDiff_left hD.contMDiff_right
      H J (k y) p₁.2 0 B 0
    rw [zero_vadd, add_zero, zero_sub] at hB
    rw [Set.mem_ofPred_eq, hB] at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨hu, -, huB⟩ := mem_rigidContinuationCylinderSpace.1 hu
    exact ⟨u, hu, huB⟩
  · simpa using hL

/-- **The image of a capped orbit is a completed combination.** For a capped orbit `p₁` of `H₁` and
every `T`, only finitely many capped orbits of `H₀` of action at least `T` have a nonzero
coefficient in the image of `p₁` under the continuation map. -/
theorem floerContinuationKernel_mem_novikovModule
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t)) :
    floerContinuationKernel hσ hc hD.contMDiff_left hD.contMDiff_right H J p₁ ∈
      NovikovModule (ZMod 2)
        (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_left) :=
  mem_iff_finite_ge.2 fun T ↦
    (finite_setOf_nonempty_rigidContinuationCylinderSpace_and_le_hamiltonianAction hσ ha hc hD hnd₀
      hnd₁ p₁ T).subset fun _ ⟨h, hT⟩ ↦
        ⟨nonempty_rigidContinuationCylinderSpace_of_floerContinuationKernel_ne_zero h, hT⟩

variable [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1)]
  [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1)]

/-- **The mod-two Floer continuation map** of completed Floer chains in a closed connected
symplectic manifold, from the chains of `H₁` to those of `H₀`, as a linear map over the Floer
Novikov ring. The coefficient of the capped orbit `p₀` in `Φ f` is the finite sum of `f(p₁)` times
the number of continuation cylinders of index `0` along which the cap of `p₀` is obtained from that
of `p₁` (`TauCeti.SmoothTwoForm.floerContinuationMap_apply_val`), read as `0` if there are
infinitely many (`TauCeti.SmoothTwoForm.floerContinuationKernel`). There are finitely many
contractible orbits since they are nondegenerate; this is an instance argument, since the module
structures over the Novikov ring depend on it. -/
def floerContinuationMap :
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha hD.contMDiff_right)
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha hD.contMDiff_left)
    NovikovModule (ZMod 2)
        (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_right) →ₗ[
        NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
          (c.comp (sphericalClasses M 1).subtype)]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_left) :=
  novikovKernelMap (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hD.contMDiff_right)
    (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hD.contMDiff_left)
    (exists_hamiltonianAction_le_of_floerContinuationKernel_ne_zero ha hD).choose_spec
    (floerContinuationKernel_mem_novikovModule hσ ha hc hD hnd₀ hnd₁)
    fun B x₁ κ₁ x₀ κ₀ ↦ floerContinuationKernel_vadd_vadd hσ hc hD.contMDiff_left
      hD.contMDiff_right H J x₁ κ₁ x₀ κ₀ B

/-- The continuation map is the kernel map (`TauCeti.NovikovModule.kernelMap`) of its coefficients,
for any constant `C` in the action bound. -/
theorem floerContinuationMap_eq_kernelMap {C : ℝ}
    (hm : ∀ p₁ p₀,
      floerContinuationKernel hσ hc hD.contMDiff_left hD.contMDiff_right H J p₁ p₀ ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_left p₀ ≤
          CappedOrbit.hamiltonianAction hσ ha hD.contMDiff_right p₁ + C)
    (f : NovikovModule (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_right)) :
    floerContinuationMap hσ ha hc hD hnd₀ hnd₁ f =
      kernelMap hm (floerContinuationKernel_mem_novikovModule hσ ha hc hD hnd₀ hnd₁) f := by
  ext p
  rw [floerContinuationMap, novikovKernelMap_apply, kernelMap_apply_val, kernelMap_apply_val]

/-- The coefficient of the capped orbit `p₀` in the image of a chain under the continuation map. The
sum has finitely many nonzero terms. -/
@[simp]
theorem floerContinuationMap_apply_val
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_right))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₀ t)) :
    (floerContinuationMap hσ ha hc hD hnd₀ hnd₁ f).val p₀ = ∑ᶠ p₁, f.val p₁ *
      floerContinuationKernel hσ hc hD.contMDiff_left hD.contMDiff_right H J p₁ p₀ := by
  rw [floerContinuationMap, novikovKernelMap_apply, kernelMap_apply_val]

/-- **The image of a capped orbit.** The image of the capped orbit `p₁` under the continuation map,
as a chain, has the coefficients `TauCeti.SmoothTwoForm.floerContinuationKernel` of `p₁`. -/
@[simp]
theorem floerContinuationMap_ofFinsupp_single_val
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H₁ t)) :
    (floerContinuationMap hσ ha hc hD hnd₀ hnd₁ (ofFinsupp
      (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_right)
        (Finsupp.single p₁ 1))).val =
      floerContinuationKernel hσ hc hD.contMDiff_left hD.contMDiff_right H J p₁ := by
  rw [floerContinuationMap, novikovKernelMap_apply, kernelMap_ofFinsupp_single_val]

/-- **The matrix of the continuation map.** Let `κ₁ y` and `κ₀ y` be reference caps of the orbits
`y` of `H₁` and of `H₀`. In the image of the reference capped orbit `(y₁, κ₁ y₁)`, the coordinate at
the orbit `y₀` is a Novikov series whose coefficient at `B` is the count
`TauCeti.SmoothTwoForm.continuationCylinderCount` in the class `-B` relative to the reference caps,
modulo two. -/
theorem coeff_coordinates_floerContinuationMap_basis
    (κ₁ : ∀ y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1,
      OrbitCapClass a c y)
    (κ₀ : ∀ y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1,
      OrbitCapClass a c y)
    (y₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1)
    (y₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1)
    (B : SphericalPeriodGroup a c) :
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha hD.contMDiff_right)
    (coordinates (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hD.contMDiff_left) κ₀
      (floerContinuationMap hσ ha hc hD hnd₀ hnd₁
        (basis (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hD.contMDiff_right) κ₁ y₁))
          y₀).coeff B =
      continuationCylinderCount hσ hc hD.contMDiff_left hD.contMDiff_right H J (κ₀ y₀) (κ₁ y₁)
        (-B) := by
  rw [floerContinuationMap, novikovKernelMap_apply, coordinates_kernelMap_basis _ _ _ _
    fun B x₁ κ₁ x₀ κ₀ ↦ floerContinuationKernel_vadd_vadd hσ hc hD.contMDiff_left
      hD.contMDiff_right H J x₁ κ₁ x₀ κ₀ B, coordinates_coeff]
  exact floerContinuationKernel_vadd_right hσ hc hD.contMDiff_left hD.contMDiff_right H J y₁ (κ₁ y₁)
    y₀ (κ₀ y₀) B

/-- **The shift of the action filtration.** Suppose that the integrated curvature `∫ ∂ₛH(u)` of the
data along every continuous map `u` is at least `-C`. The continuation map sends chains supported on
capped orbits of `H₁` of action at most `T` to chains supported on capped orbits of `H₀` of action
at most `T + C`. In particular it preserves the action filtration if `∂ₛH ≥ 0`. -/
theorem floerContinuationMap_mem_potentialFiltration {C T : ℝ}
    (hC : ∀ u : ℝ × ℝ → M, Continuous u →
      -C ≤ ∫ z in univ ×ˢ Icc 0 1, σ.hamiltonianCurvature (fun _ _ ↦ 0) H z (u z))
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_right)}
    (hf : f ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_right) T) :
    floerContinuationMap hσ ha hc hD hnd₀ hnd₁ f ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_left) (T + C) := by
  rw [floerContinuationMap_eq_kernelMap hσ ha hc hD hnd₀ hnd₁
    (hamiltonianAction_le_of_floerContinuationKernel_ne_zero ha hD hC)]
  exact kernelMap_mem_potentialFiltration _ _ hf

/-- **The continuation map preserves the cochain degree.** Let the capped orbits of `H₁` and of `H₀`
be graded by the cochain degree `n - μ`, where `2n` is the dimension of the manifold. The image of a
chain of degree `i` has degree `i`. -/
theorem floerContinuationMap_mem_gradeBy {i : ℤ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_right)}
    (hf : f ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_right)
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) -
        CappedOrbit.hamiltonianGrading hσ hc hD.contMDiff_right p) i) :
    floerContinuationMap hσ ha hc hD hnd₀ hnd₁ f ∈
      gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_left)
        (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) -
          CappedOrbit.hamiltonianGrading hσ hc hD.contMDiff_left p) i := by
  rw [floerContinuationMap, novikovKernelMap_apply, ← add_zero i]
  refine kernelMap_mem_gradeBy _ _ (fun p₁ p₀ h ↦ ?_) hf
  rw [hamiltonianGrading_eq_of_floerContinuationKernel_ne_zero h, add_zero]

/-- The continuation map is continuous for the topologies given by the action filtrations. -/
theorem continuous_floerContinuationMap :
    Continuous (floerContinuationMap hσ ha hc hD hnd₀ hnd₁) := by
  rw [floerContinuationMap]
  refine Continuous.congr ?_ fun f ↦ (novikovKernelMap_apply _ _ _ _ _ f).symm
  exact continuous_kernelMap _ _

omit hnd₀ [Finite (contractiblePeriodicSolutions
  (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1)] in
/-- **The continuation map of constant regular data is the identity.** Let the data `H_t` and `J_t`
not depend on `s`, and suppose that Floer trajectories of index `0` are stationary, as for regular
data. Then the continuation map is the identity of the Floer chains. Smooth periodic tame data
`H_t` and `J_t` give the hypothesis `hD` by
`TauCeti.SmoothTwoForm.isContinuationData_comp_snd`. -/
theorem floerContinuationMap_comp_snd
    (hD : IsContinuationData hσ.isNondegenerate H₁ H₁ J₁ J₁ (fun z ↦ H₁ z.2) fun z ↦ J₁ z.2)
    (hreg : ∀ ⦃y₀ y₁ : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1⦄ ⦃w : ℝ × ℝ → M⦄
      (hw : IsFloerTrajectory σ H₁ J₁ y₀.val y₁.val w) (κ₀ : OrbitCapClass a c y₀)
      (κ₁ : OrbitCapClass a c y₁),
      hw.index hσ hc hD.contMDiff_right κ₀ κ₁ = 0 → ∀ s t, w (s, t) = w (0, t))
    (f : NovikovModule (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha hD.contMDiff_right)) :
    floerContinuationMap hσ ha hc hD hnd₁ hnd₁ f = f := by
  classical
  ext p₀
  rw [floerContinuationMap_apply_val]
  simp only [floerContinuationKernel_comp_snd hD.contDiffOn_almostComplex_right hreg]
  rw [finsum_eq_single _ p₀ fun p hp ↦ by simp [hp]]
  simp

end Map

end TauCeti.SmoothTwoForm
