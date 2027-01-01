/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.AlmostComplex
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Center
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ModuliSpace
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Defs
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.Perturbation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.LoopLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capping

/-!
# Floer solutions on the capped plane, relative to caps of their orbits

Capping the input end `1` of the pair of pants `S = ℂ ∖ {0, 1}` leaves the capped plane `ℂ ∖ {0}`,
with one input end at `0` and one output end at `∞`. This file studies the solutions `u` of Floer
equations on it, which are the solutions of `TauCeti.SmoothTwoForm.IsFloerPuncturedSphere` for the
single center `0`, with contractible one-periodic orbits `x` at the input and `y` at the output. It
attaches to `u` and cap classes `κ` of `x` and `κ'` of `y`

* the class `A` of `u` in the spherical period group: the cap class of the orbit `y` glued along `u`
  from `κ` and the constant cap at `u(1)` is `(-A) + κ'`, for the action of the period group on
  `TauCeti.Floer.OrbitCapClass`;
* the index `2 c₁(A) + μ(x, κ) - μ(y, κ')`, for the gradings `μ` of capped orbits, which is the
  expected dimension of the space of solutions near `u`. It does not depend on the caps.

For a solution `u` of the Floer equation of a perturbation `K` which is `H_r(t) dt` far out on the
ends `0` and `∞` and vanishes near the capped puncture, the file proves that the loops of `u`
converge in `C¹` at the three punctures, the energy identity

`E(u) = 𝒜(x, κ) - 𝒜(y, κ') + area(A) - ∫ R_K(u)`,

where `R_K` is the curvature of `K`, and the action estimate `𝒜(y, κ') ≤ 𝒜(x, κ) + area(A) + C`
when the integrated curvature is at least `-C`.

The *capping family* consists of the Floer data `K_L`, `L > 4`, on the capped plane which plumb the
negative plane with Hamiltonian `H_1` into the input end `1` of the pair of pants with Hamiltonians
`H_r`, along a neck of length `L`. As the curvatures `R_{K_L}` have integrals bounded uniformly in
`L`, the energies of its solutions are bounded by `𝒜(x, κ) - 𝒜(y, κ') + area(A) + C` with a
constant `C` which does not depend on `L`.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm.IsFloerPuncturedSphere`:

* `cappingClass`: the class of a solution on the capped plane, relative to caps of its orbits.
* `cappingIndex`: its index.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsFloerPuncturedSphere`:

* `cappingClass_vadd_vadd`: the recapping law of the class.
* `cappingIndex_eq_cappingIndex`: the index does not depend on the caps.
* `hasLoopLimit_of_capping`: the loops of a solution converge in `C¹` at the three punctures `0`,
  `1` and `∞`.
* `setIntegral_floerEnergyDensity_eq_action_sub_action_of_capping`: the energy identity.
* `setIntegral_floerEnergyDensity_le_of_capping`: the energy cutoff.
* `hamiltonianAction_le_add_area_cappingClass_add`: the action estimate.
* `setIntegral_floerEnergyDensity_plumbedPerturbation_le`: the energy cutoff of the capping family,
  uniformly in the neck length.

In the namespace `TauCeti.Floer.IsCappingStructure`, for the almost complex structures of the
capping family:

* `hasLoopLimit_plumbedPerturbation`: the loops of a solution of the capping family converge in
  `C¹` at the three punctures.
* `setIntegral_floerEnergyDensity_plumbedPerturbation_le`: the energy cutoff of the capping family,
  uniformly in the neck length.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  perturbed planes of the PSS maps and the unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsFloerPuncturedSphere

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {u : ℝ × ℝ → M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- A Floer solution on the capped plane is `C¹` at the capped puncture `1`. -/
theorem contMDiffAt_endCenter_one {x : Unit → ℝ → M} {y : ℝ → M}
    (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1) K J x y u) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u (equivRealProdCLM one.endCenter) :=
  hu.contMDiffOn_one.contMDiffAt ((isOpen_movingEndsDomain _).mem_nhds
    equivRealProdCLM_endCenter_one_mem_movingEndsDomain_zero)

/-- A Floer solution on the capped plane is continuous on the pair of pants. -/
theorem continuousOn_thricePuncturedSphereReal {x : Unit → ℝ → M} {y : ℝ → M}
    (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1) K J x y u) :
    ContinuousOn u thricePuncturedSphereReal :=
  hu.contMDiffOn_one.continuousOn.mono thricePuncturedSphereReal_subset_movingEndsDomain_zero

section Class

variable {X Xout : ℝ → (x : M) → TangentSpace I x} {x : contractiblePeriodicSolutions X 1}
  {y : contractiblePeriodicSolutions Xout 1}
  (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1) K J (fun _ ↦ x.val) y.val u)

include hu

/-- Along the end `0` of the pair of pants, a Floer solution on the capped plane converges to the
loop of its input orbit. -/
theorem tendsto_endChart_zero_orbitLoop (t : unitInterval) :
    Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x t)) := by
  have h := hu.tendsto_input_orbitLoop (x := fun _ ↦ x) () t
  rwa [realChart_zero_add_one_mul_cylindricalEndLift_zero] at h

/-- **The class of a Floer solution on the capped plane** relative to cap classes `κ` and `κ'` of
its contractible orbits `x` and `y`. At the capped puncture `1` the solution `u` extends, so its
loops there converge to the constant loop at `u(1)`, which has the constant cap. The class `A` is
the difference of the cap class of `y` glued along `u` from `κ` and this constant cap, and `κ'`. The
difference is taken in the cap classes of loops (`TauCeti.Floer.SphericalCapClass`), where the
glued class is `A + κ'`. The period group acts on the cap classes of orbits with the opposite sign
(`TauCeti.Floer.OrbitCapClass.toSphericalCapClass_vadd`), so there the glued class is `(-A) + κ'`,
that is, `κ'` is obtained from it by recapping with `A`. -/
noncomputable def cappingClass (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) :
    SphericalPeriodGroup a ch :=
  SphericalCapClass.pairOfPantsGlue hu.continuousOn_thricePuncturedSphereReal
    hu.tendsto_endChart_zero_orbitLoop
    (tendsto_comp_endChart_of_continuousAt hu.contMDiffAt_endCenter_one.continuousAt)
    (hu.tendsto_output_orbitLoop (x := fun _ ↦ x)) (OrbitCapClass.toSphericalCapClass κ)
    (SphericalCapClass.mk a ch (isSmoothBasedCap_refl (I := I)
      (u (equivRealProdCLM one.endCenter))).homotopyClass) -ᵥ OrbitCapClass.toSphericalCapClass κ'

/-- The defining equation of `TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.cappingClass`. -/
theorem cappingClass_def (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) :
    hu.cappingClass κ κ' =
      SphericalCapClass.pairOfPantsGlue hu.continuousOn_thricePuncturedSphereReal
        hu.tendsto_endChart_zero_orbitLoop
        (tendsto_comp_endChart_of_continuousAt hu.contMDiffAt_endCenter_one.continuousAt)
        (hu.tendsto_output_orbitLoop (x := fun _ ↦ x)) (OrbitCapClass.toSphericalCapClass κ)
        (SphericalCapClass.mk a ch (isSmoothBasedCap_refl (I := I)
          (u (equivRealProdCLM one.endCenter))).homotopyClass) -ᵥ
        OrbitCapClass.toSphericalCapClass κ' :=
  (rfl)

/-- The class of a Floer solution on the capped plane vanishes exactly when the cap class glued from
`κ` and the constant cap along it is `κ'`. -/
@[simp]
theorem cappingClass_eq_zero_iff (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) :
    hu.cappingClass κ κ' = 0 ↔
      SphericalCapClass.pairOfPantsGlue hu.continuousOn_thricePuncturedSphereReal
        hu.tendsto_endChart_zero_orbitLoop
        (tendsto_comp_endChart_of_continuousAt hu.contMDiffAt_endCenter_one.continuousAt)
        (hu.tendsto_output_orbitLoop (x := fun _ ↦ x)) (OrbitCapClass.toSphericalCapClass κ)
        (SphericalCapClass.mk a ch (isSmoothBasedCap_refl (I := I)
          (u (equivRealProdCLM one.endCenter))).homotopyClass) =
        OrbitCapClass.toSphericalCapClass κ' :=
  SphericalCapClass.vsub_eq_zero_iff_eq

/-- **The class of a Floer solution on the capped plane depends only on its values there.** The
perturbations and the almost complex structures of the two solutions may differ. -/
theorem cappingClass_congr {K' : ℂ → M → ℂ →L[ℝ] ℝ}
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u' : ℝ × ℝ → M}
    (hu' : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1) K' J' (fun _ ↦ x.val) y.val u')
    (h : EqOn u u' (movingEndsDomain fun _ : Unit ↦ 0)) (κ : OrbitCapClass a ch x)
    (κ' : OrbitCapClass a ch y) : hu.cappingClass κ κ' = hu'.cappingClass κ κ' := by
  have h₁ := h equivRealProdCLM_endCenter_one_mem_movingEndsDomain_zero
  -- The constant caps of the two solutions are at the same point of `M`.
  have key (p : M) (hp : u (equivRealProdCLM one.endCenter) = p)
      (ht : ∀ t : unitInterval, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ))
        (𝓝 (Path.refl p t))) :
      hu.cappingClass κ κ' =
        SphericalCapClass.pairOfPantsGlue hu.continuousOn_thricePuncturedSphereReal
          hu.tendsto_endChart_zero_orbitLoop ht (hu.tendsto_output_orbitLoop (x := fun _ ↦ x))
          (OrbitCapClass.toSphericalCapClass κ)
          (SphericalCapClass.mk a ch (isSmoothBasedCap_refl (I := I) p).homotopyClass) -ᵥ
          OrbitCapClass.toSphericalCapClass κ' := by
    subst hp
    exact hu.cappingClass_def κ κ'
  rw [key _ h₁ fun t ↦ by
      simpa only [Path.refl_apply, h₁] using
        tendsto_comp_endChart_of_continuousAt hu.contMDiffAt_endCenter_one.continuousAt t,
    hu'.cappingClass_def,
    SphericalCapClass.pairOfPantsGlue_congr _ _ _ _ hu'.continuousOn_thricePuncturedSphereReal
      hu'.tendsto_endChart_zero_orbitLoop
      (tendsto_comp_endChart_of_continuousAt hu'.contMDiffAt_endCenter_one.continuousAt)
      (hu'.tendsto_output_orbitLoop (x := fun _ ↦ x))
      (h.mono thricePuncturedSphereReal_subset_movingEndsDomain_zero)]

/-- **The recapping law.** Recapping the input orbit by a class `B` of the period group and the
output orbit by `B'` subtracts `B` from the class of a Floer solution on the capped plane and adds
`B'`. -/
@[simp]
theorem cappingClass_vadd_vadd [PathConnectedSpace M] (κ : OrbitCapClass a ch x)
    (κ' : OrbitCapClass a ch y) (B B' : SphericalPeriodGroup a ch) :
    hu.cappingClass (B +ᵥ κ) (B' +ᵥ κ') = hu.cappingClass κ κ' - B + B' := by
  simp only [cappingClass_def, OrbitCapClass.toSphericalCapClass_vadd,
    SphericalCapClass.pairOfPantsGlue_vadd_left, vadd_vsub_assoc, vsub_vadd_eq_vsub_sub]
  abel

end Class

section Index

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {H Hout : ℝ → M → ℝ}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
  (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1) K J (fun _ ↦ x.val) y.val u)
  (hσ : σ.IsSymplectic)
  (hc : ∀ p b, ch (hurewiczIntHom M p 1 b) = hσ.isNondegenerate.firstChernHom p b)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
  (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))

/-- The **index** `2 c₁(A) + μ(x, κ) - μ(y, κ')` of a Floer solution on the capped plane with
contractible orbits `x` and `y`, where `A` is its class relative to the cap classes `κ` and `κ'` and
`μ` is the grading of capped orbits. It does not depend on the cap classes
(`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.cappingIndex_eq_cappingIndex`). -/
noncomputable def cappingIndex (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) : ℤ :=
  2 * PeriodGroup.chern _ _ (hu.cappingClass κ κ') +
    CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩ -
    CappedOrbit.hamiltonianGrading hσ hc hHouts ⟨y, κ'⟩

/-- The defining equation of `TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.cappingIndex`. -/
theorem cappingIndex_def (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) :
    hu.cappingIndex hσ hc hHs hHouts κ κ' =
      2 * PeriodGroup.chern _ _ (hu.cappingClass κ κ') +
        CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩ -
        CappedOrbit.hamiltonianGrading hσ hc hHouts ⟨y, κ'⟩ :=
  (rfl)

/-- The index of a Floer solution on the capped plane depends only on its values there. -/
theorem cappingIndex_congr {K' : ℂ → M → ℂ →L[ℝ] ℝ}
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u' : ℝ × ℝ → M}
    (hu' : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1) K' J' (fun _ ↦ x.val) y.val u')
    (h : EqOn u u' (movingEndsDomain fun _ : Unit ↦ 0)) (κ : OrbitCapClass a ch x)
    (κ' : OrbitCapClass a ch y) :
    hu.cappingIndex hσ hc hHs hHouts κ κ' = hu'.cappingIndex hσ hc hHs hHouts κ κ' := by
  rw [cappingIndex_def, cappingIndex_def, hu.cappingClass_congr hu' h]

/-- **The index does not depend on the cap classes.** Recapping an orbit changes its grading by
twice the first Chern number of the sphere glued in, and the class of the solution accordingly. -/
theorem cappingIndex_eq_cappingIndex [PathConnectedSpace M] (κ₁ κ₂ : OrbitCapClass a ch x)
    (κ₁' κ₂' : OrbitCapClass a ch y) :
    hu.cappingIndex hσ hc hHs hHouts κ₁ κ₁' = hu.cappingIndex hσ hc hHs hHouts κ₂ κ₂' := by
  have h := hu.cappingClass_vadd_vadd κ₂ κ₂' (κ₁ -ᵥ κ₂) (κ₁' -ᵥ κ₂')
  have hμ := CappedOrbit.hamiltonianGrading_sub_hamiltonianGrading hσ hc hHs κ₁ κ₂
  have hμ' := CappedOrbit.hamiltonianGrading_sub_hamiltonianGrading hσ hc hHouts κ₁' κ₂'
  simp only [vsub_vadd] at h
  rw [cappingIndex_def, cappingIndex_def, h]
  simp only [map_add, map_sub]
  linarith

end Index

section Energy

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {H : Puncture → ℝ → M → ℝ} {T₀ T₁ : ℝ}
  {J₀ Jinf : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The loops of a Floer solution on the capped plane converge in `C¹`.** Let `u` solve the Floer
equation on the capped plane `ℂ ∖ {0}` in a closed manifold, for a smooth perturbation `K` which
beyond the height `T₀` of the ends `0` and `∞` of the pair of pants is `H_r(t) dt`, for smooth
Hamiltonians of period one, and for almost complex structures which are smooth and tame on the
capped plane and depend only on the angle beyond the height `T₁` of these ends. Then the loops of
`u` converge in `C¹` to its input orbit at the puncture `0`, to the constant loop at `u(1)` at the
capped puncture `1` (which holds for every solution,
`TauCeti.Floer.hasLoopLimit_comp_endChart_of_contMDiffAt`), and to its output orbit at `∞`. -/
theorem hasLoopLimit_of_capping {x y : ℝ → M}
    (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1) K J (fun _ ↦ x) y u)
    (hω : σ.IsNondegenerate)
    (hK : ∀ z ∈ movingEndsDomain fun _ : Unit ↦ 0, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ r ≠ one, ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      ((movingEndsDomain fun _ : Unit ↦ 0) ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ movingEndsDomain fun _ : Unit ↦ 0, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ s t x, T₁ ≤ s → J (endChart zero (s, t)) x = J₀ t x)
    (hJinf : ∀ s t x, T₁ ≤ s → J (endChart inf (-s, t)) x = Jinf t x) :
    HasLoopLimit I (u ∘ endChart zero) x ∧
      HasLoopLimit I (u ∘ endChart one) (fun _ ↦ u (equivRealProdCLM one.endCenter)) ∧
      HasLoopLimit I (fun z ↦ u (endChart inf (-z.1, z.2))) y := by
  refine ⟨?_, hasLoopLimit_comp_endChart_of_contMDiffAt
    (hu.contMDiffOn_one.mono thricePuncturedSphereReal_subset_movingEndsDomain_zero) (by decide)
    hu.contMDiffAt_endCenter_one, ?_⟩
  · have h := (hu.mem_periodicSolutions_and_hasLoopLimit_input (T₀ := max T₀ T₁) (i := ()) hω hK
      hJ hJt one_ne_zero (fun z x v hz ↦ by
        simpa using apply_cylindricalEndLift_of_eq_smul_endAngularForm (hKH zero (by decide))
          (hH zero) (by simpa using (le_max_left _ _).trans hz) x v)
      (hH zero) (hHs zero) (Jq := J₀) fun s t x hs ↦ by
        rw [realChart_zero_add_one_mul_cylindricalEndLift_zero]
        exact hJ₀ s t x ((le_max_right _ _).trans hs)).2
    rwa [realChart_zero_add_one_mul_cylindricalEndLift_zero] at h
  · exact (hu.mem_periodicSolutions_and_hasLoopLimit_output (T₀ := max T₀ T₁) hω hK hJ hJt
      (fun z x v hz ↦ apply_cylindricalEndLift_of_eq_smul_endAngularForm (hKH inf (by decide))
        (hH inf) (by rw [endSign_inf]; linarith [le_max_left T₀ T₁]) x v)
      (hH inf) (hHs inf) fun s t x hs ↦ hJinf s t x ((le_max_right _ _).trans hs)).2

variable {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H zero t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H inf t)) 1}
  (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1) K J (fun _ ↦ x.val) y.val u)
  (hσ : σ.IsSymplectic)
  (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
  (hK : ∀ z ∈ movingEndsDomain fun _ : Unit ↦ 0, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ r ≠ one, ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
    K w x = H r (r.endCoord w).im x • r.endAngularForm w)
  (hK₁ : ∀ w x, T₀ ≤ (one.endCoord w).re → K w x = 0)
  (hH : ∀ r, Periodic (H r) 1)
  (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    ((movingEndsDomain fun _ : Unit ↦ 0) ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ movingEndsDomain fun _ : Unit ↦ 0, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJ₀ : ∀ s t x, T₁ ≤ s → J (endChart zero (s, t)) x = J₀ t x)
  (hJinf : ∀ s t x, T₁ ≤ s → J (endChart inf (-s, t)) x = Jinf t x)

include hK hKH hK₁ hH hJ hJt hJ₀ hJinf

/-- **The energy identity on the capped plane at capped orbits.** Let `u` be a Floer solution on the
capped plane `ℂ ∖ {0}` in a closed symplectic manifold, for a smooth perturbation `K` which beyond
the height `T₀` is `H_r(t) dt` on the ends `r = 0` and `r = ∞` of the pair of pants and vanishes on
the end of the capped puncture `1`, and for smooth tame almost complex structures which depend only
on the angle beyond the height `T₁` of the ends. Then the energy of `u` is
`𝒜(x, κ) - 𝒜(y, κ') + area(A) - ∫ R_K(u)`, where `A` is the class of `u` relative to the cap classes
`κ` and `κ'` of its orbits and `R_K` is the curvature of `K`. -/
theorem setIntegral_floerEnergyDensity_eq_action_sub_action_of_capping (κ : OrbitCapClass a ch x)
    (κ' : OrbitCapClass a ch y) :
    ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      CappedOrbit.hamiltonianAction hσ ha (hHs zero) ⟨x, κ⟩ -
        CappedOrbit.hamiltonianAction hσ ha (hHs inf) ⟨y, κ'⟩ +
        PeriodGroup.area _ _ (hu.cappingClass κ κ') -
        ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.hamiltonianCurvature
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hω := hσ.isNondegenerate
  have hS := thricePuncturedSphereReal_subset_movingEndsDomain_zero
  obtain ⟨h₀, h₁, h⟩ := hu.hasLoopLimit_of_capping hω hK hKH hH hHs hJ hJt hJ₀ hJinf
  -- On the pair of pants `K` is cylindrical on all three ends, with Hamiltonian `0` at the end `1`.
  have hKH' (r : Puncture) (w : ℂ) (x : M) (hw : T₀ ≤ r.endSign * (r.endCoord w).re) :
      K w x = update H one 0 r (r.endCoord w).im x • r.endAngularForm w := by
    rcases eq_or_ne r one with rfl | hr
    · rw [update_self, Pi.zero_apply, Pi.zero_apply, zero_smul]
      exact hK₁ w x (by simpa using hw)
    · rw [update_of_ne hr]
      exact hKH r hr w x hw
  have hcap := exists_isSmoothBasedCap_orbitLoop
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs zero)) x
  have hcap' := exists_isSmoothBasedCap_orbitLoop
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs inf)) y
  have e := hω.integral_floerEnergyDensity_eq_action_add_action_sub_action_of_hasLoopLimit
    (H := update H one 0) (fun z hz x v ↦ (hK z (hS hz) x v).of_le (by simp)) hKH'
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH one)
    (forall_update_zero (P := fun f ↦ ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry f))
      contMDiff_const (fun r ↦ (hHs r).of_le (by simp)) one)
    ((hu.contMDiffOn hω hK hJ).mono hS) (hu.integrableOn.mono_set hS)
    hu.tendsto_endChart_zero_orbitLoop
    (tendsto_comp_endChart_of_continuousAt hu.contMDiffAt_endCenter_one.continuousAt)
    (hu.tendsto_output_orbitLoop (x := fun _ ↦ x)) h₀ h₁ h (ha _) (ha _) (ha _) hcap
    ⟨_, isSmoothBasedCap_refl _⟩ hcap' (OrbitCapClass.toSphericalCapClass κ)
    (SphericalCapClass.mk a ch (isSmoothBasedCap_refl (I := I)
      (u (equivRealProdCLM one.endCenter))).homotopyClass) (OrbitCapClass.toSphericalCapClass κ')
  simp only [update_self, update_of_ne (show zero ≠ one by decide),
    update_of_ne (show inf ≠ one by decide), SphericalCapClass.action_zero_mk_refl, add_zero] at e
  rw [setIntegral_congr_set movingEndsDomain_zero_ae_eq_thricePuncturedSphereReal,
    setIntegral_congr_set movingEndsDomain_zero_ae_eq_thricePuncturedSphereReal, e,
    hu.cappingClass_def]
  simp only [CappedOrbit.hamiltonianAction, CappedOrbit.action_def]

/-- **The energy cutoff on the capped plane.** For a Floer solution `u` on the capped plane as in
`setIntegral_floerEnergyDensity_eq_action_sub_action_of_capping`, whose integrated curvature is at
least `-C`, the energy is at most `𝒜(x, κ) - 𝒜(y, κ') + area(A) + C`, where `A` is the class of `u`
relative to the cap classes `κ` and `κ'`. -/
theorem setIntegral_floerEnergyDensity_le_of_capping {C : ℝ}
    (hC : -C ≤ ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.hamiltonianCurvature
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) :
    ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs zero) ⟨x, κ⟩ -
        CappedOrbit.hamiltonianAction hσ ha (hHs inf) ⟨y, κ'⟩ +
        PeriodGroup.area _ _ (hu.cappingClass κ κ') + C := by
  rw [hu.setIntegral_floerEnergyDensity_eq_action_sub_action_of_capping hσ ha hK hKH hK₁ hH hHs hJ
    hJt hJ₀ hJinf κ κ']
  linarith

/-- **The action estimate on the capped plane.** For a Floer solution `u` on the capped plane as in
`setIntegral_floerEnergyDensity_eq_action_sub_action_of_capping`, whose integrated curvature is at
least `-C`, and all cap classes `κ` and `κ'` of its orbits, `𝒜(y, κ') ≤ 𝒜(x, κ) + area(A) + C`,
where `A` is the class of `u` relative to `κ` and `κ'`. -/
theorem hamiltonianAction_le_add_area_cappingClass_add {C : ℝ}
    (hC : -C ≤ ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.hamiltonianCurvature
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) :
    CappedOrbit.hamiltonianAction hσ ha (hHs inf) ⟨y, κ'⟩ ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs zero) ⟨x, κ⟩ +
        PeriodGroup.area _ _ (hu.cappingClass κ κ') + C := by
  linarith [hu.setIntegral_floerEnergyDensity_le_of_capping hσ ha hK hKH hK₁ hH hHs hJ hJt hJ₀
    hJinf hC κ κ', hu.setIntegral_floerEnergyDensity_nonneg hσ.isNondegenerate hJt]

end Energy

section CappingFamily

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {H : Puncture → ℝ → M → ℝ} {L T₁ : ℝ}
  {J₀ Jinf : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H zero t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H inf t)) 1}

omit [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
/-- The member at `L > 4` of the capping family is smooth on the capped plane, and beyond the height
`L` it is `H_r(t) dt` on the ends `0` and `∞`. -/
private theorem contMDiffAt_and_eq_smul_endAngularForm_plumbedPerturbation (hL : 4 < L)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r))) :
    (∀ z ∈ movingEndsDomain fun _ : Unit ↦ 0, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry fun z x ↦
        plumbedPerturbation (Pi.single inf (H one)) H one L (equivRealProdCLM.symm z) x v) (z, x)) ∧
      ∀ r ≠ one, ∀ w x, L ≤ r.endSign * (r.endCoord w).re →
        plumbedPerturbation (Pi.single inf (H one)) H one L w x =
          H r (r.endCoord w).im x • r.endAngularForm w :=
  ⟨fun z hz x v ↦ contMDiffAt_plumbedPerturbation_single_inf_one_apply hH hHs hL (hz ()) x v,
    fun r hr w x hw ↦ plumbedPerturbation_eq_smul_endAngularForm_of_ne (by decide)
      (by linarith) hr (by linarith) x⟩

/-- **The energy cutoff of the capping family, uniformly in the neck length.** If `|H_r| ≤ B r` for
the Hamiltonians of the three ends, then a solution `u` of the member at `L > 4` of the capping
family, with orbits `x` and `y` and class `A` relative to the cap classes `κ` and `κ'`, has energy
at most `𝒜(x, κ) - 𝒜(y, κ') + area(A) + (B 1 + ∑ r, B r)`, for smooth tame almost complex
structures which depend only on the angle beyond the height `T₁` of the ends. The constant does not
depend on `L`. -/
theorem setIntegral_floerEnergyDensity_plumbedPerturbation_le
    (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1)
      (plumbedPerturbation (Pi.single inf (H one)) H one L) J (fun _ ↦ x.val) y.val u)
    (hL : 4 < L) (hσ : σ.IsSymplectic)
    (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      ((movingEndsDomain fun _ : Unit ↦ 0) ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ movingEndsDomain fun _ : Unit ↦ 0, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ s t x, T₁ ≤ s → J (endChart zero (s, t)) x = J₀ t x)
    (hJinf : ∀ s t x, T₁ ≤ s → J (endChart inf (-s, t)) x = Jinf t x) {B : Puncture → ℝ}
    (hB : ∀ r t x, |H r t x| ≤ B r) (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) :
    ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
          (equivRealProdCLM.symm z) x Complex.I) u z ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs zero) ⟨x, κ⟩ -
        CappedOrbit.hamiltonianAction hσ ha (hHs inf) ⟨y, κ'⟩ +
        PeriodGroup.area _ _ (hu.cappingClass κ κ') + (B one + ∑ r, B r) :=
  -- Beyond the height `L` the datum is `H_r(t) dt` on the ends `0` and `∞` and vanishes on the
  -- capped end, and its integrated curvature is bounded uniformly in `L`.
  hu.setIntegral_floerEnergyDensity_le_of_capping (T₀ := L) hσ ha
    (contMDiffAt_and_eq_smul_endAngularForm_plumbedPerturbation hL hH hHs).1
    (contMDiffAt_and_eq_smul_endAngularForm_plumbedPerturbation hL hH hHs).2
    (fun w x hw ↦ by
      simpa using plumbedPerturbation_single_inf_eq_smul_endAngularForm (Hb := H) (q := one)
        (by decide) (show 2 < L by linarith) one
        (show L ≤ one.endSign * (one.endCoord w).re by simpa using hw) x)
    hH hHs hJ hJt hJ₀ hJinf
    (abs_le.1 (σ.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_le (q := one)
      (by decide) hH (fun r ↦ (hHs r).of_le (by simp)) hB hL u _)).1 κ κ'

end CappingFamily

end TauCeti.SmoothTwoForm.IsFloerPuncturedSphere

namespace TauCeti.Floer.IsCappingStructure

open SmoothTwoForm TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [CompactSpace M] {σ : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {L T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Ja Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jr : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}

/-- **The loops of a solution of the capping family converge in `C¹`.** For the almost complex
structures `J_L` of the capping family, the loops of a solution of its member at `L > 4` converge
in `C¹` to its input orbit at `0`, to the constant loop at `u(1)` at the capped puncture `1` and to
its output orbit at `∞`: `TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.hasLoopLimit_of_capping`. -/
theorem hasLoopLimit_plumbedPerturbation {hω : σ.IsNondegenerate}
    (hJ : IsCappingStructure hω J Ja Jb Jr T₀) (hL : 4 < L) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r))) {x y : ℝ → M}
    (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1)
      (plumbedPerturbation (Pi.single inf (H one)) H one L) (J L) (fun _ ↦ x) y u) :
    HasLoopLimit I (u ∘ endChart zero) x ∧
      HasLoopLimit I (u ∘ endChart one) (fun _ ↦ u (equivRealProdCLM one.endCenter)) ∧
      HasLoopLimit I (fun z ↦ u (endChart inf (-z.1, z.2))) y :=
  hu.hasLoopLimit_of_capping (T₁ := max T₀ 1) hω
    (IsFloerPuncturedSphere.contMDiffAt_and_eq_smul_endAngularForm_plumbedPerturbation hL hH hHs).1
    (IsFloerPuncturedSphere.contMDiffAt_and_eq_smul_endAngularForm_plumbedPerturbation hL hH hHs).2
    hH hHs (hJ.contDiffOn hL) (hJ.tames hL)
    (fun _ t x hs ↦ congrFun (hJ.apply_endChart_zero hL hs t) x) (Jinf := fun t ↦ Jr inf (-t))
    fun _ t x hs ↦ congrFun (hJ.apply_endChart_inf hL hs t) x

/-- **The energy cutoff of the capping family, uniformly in the neck length**, for the almost
complex structures `J_L` of the capping family: if `|H_r| ≤ B r`, a solution `u` of the member at
`L > 4` has energy at most `𝒜(x, κ) - 𝒜(y, κ') + area(A) + (B 1 + ∑ r, B r)`
(`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.setIntegral_floerEnergyDensity_plumbedPerturbation_le`).
-/
theorem setIntegral_floerEnergyDensity_plumbedPerturbation_le
    {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ}
    {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℤ}
    (hσ : σ.IsSymplectic) (hJ : IsCappingStructure hσ.isNondegenerate J Ja Jb Jr T₀) (hL : 4 < L)
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H zero t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H inf t)) 1}
    (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1)
      (plumbedPerturbation (Pi.single inf (H one)) H one L) (J L) (fun _ ↦ x.val) y.val u)
    (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r))) {B : Puncture → ℝ}
    (hB : ∀ r t x, |H r t x| ≤ B r) (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) :
    ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
          (equivRealProdCLM.symm z) x Complex.I) u z ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs zero) ⟨x, κ⟩ -
        CappedOrbit.hamiltonianAction hσ ha (hHs inf) ⟨y, κ'⟩ +
        PeriodGroup.area _ _ (hu.cappingClass κ κ') + (B one + ∑ r, B r) :=
  hu.setIntegral_floerEnergyDensity_plumbedPerturbation_le (T₁ := max T₀ 1) hL hσ ha hH hHs
    (hJ.contDiffOn hL) (hJ.tames hL) (fun _ t x hs ↦ congrFun (hJ.apply_endChart_zero hL hs t) x)
    (Jinf := fun t ↦ Jr inf (-t)) (fun _ t x hs ↦ congrFun (hJ.apply_endChart_inf hL hs t) x) hB
    κ κ'

end TauCeti.Floer.IsCappingStructure
