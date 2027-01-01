/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.CapClass

/-!
# Floer solutions on the domains of the associativity family, relative to caps of their orbits

The products `(x₁ x₂) x₃` and `x₁ (x₂ x₃)` in Floer homology are compared through a family of
spheres with three moving input ends, with centers
`TauCeti.Floer.associativityCenter (exp (-2πL) / 4) τ` and scales
`TauCeti.Floer.associativityScale (exp (-2πL) / 4) τ`, for a neck length `L > 4` and `τ ∈ ℝ`. The
homotopy between the two products counts pairs of a parameter `τ` and a Floer solution `u`
(`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere`) on the sphere of `(L, τ)`, weighted by the class
of `u`.

Let the asymptotic loops of `u` be contractible one-periodic orbits `x i`, `i = 0, 1, 2`, at the
inputs and `y` at the output, with cap classes `κ i` and `κ'`. The **class** of `u` relative to them
is the class of the period group by which the cap class glued from the `κ i` along `u`
(`TauCeti.Floer.SphericalCapClass.associativityGlue`) differs from `κ'`. This file defines it, for
every target and every perturbation, and proves the energy identity

`E(u) = ∑ i, A_{H_i}(x_i, κ_i) - A_{Hout}(y, κ') + σ(A_u) - ∫ R_K(u)`

on a closed symplectic manifold `(M, σ)`, for every smooth perturbation `K` with cylindrical ends
and every smooth tamed `J`. All that it asks of `u` is that it be a Floer solution: the smoothness
of `u`, the `C¹` convergence of its loops along the ends and the convergence of its area over the
truncations of the sphere are consequences.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.associativityClass`: the class of a Floer solution
  relative to cap classes of its orbits.
* `TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.associativityIndex`: its index.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsFloerPuncturedSphere`:

* `associativityClass_eq_zero_iff`: when the class vanishes.
* `associativityClass_congr` and `associativityIndex_congr`: the class and the index depend only on
  the values of the solution on the sphere.
* `associativityClass_update`, `associativityClass_vadd_out` and `associativityClass_vadd`: the
  recapping laws.
* `associativityIndex_eq_associativityIndex`: the index does not depend on the cap classes.
* `setIntegral_floerEnergyDensity_eq_sum_action_sub_action`: the energy identity.
* `hamiltonianAction_le_sum_add_area_associativityClass_add`: the action of the output orbit is
  bounded by those of the inputs, the area of the class and a bound for the integrated curvature.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the classes of solutions on punctured spheres.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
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

variable {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L τ : ℝ}

section Class

variable {X : Fin 3 → ℝ → (x : M) → TangentSpace I x} {Xout : ℝ → (x : M) → TangentSpace I x}
  {x : ∀ i, contractiblePeriodicSolutions (X i) 1} {y : contractiblePeriodicSolutions Xout 1}
  (hu : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
    (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) K J (fun i ↦ (x i).val) y.val u)
  (hL : 4 < L)

/-- **The class of a Floer solution on a domain of the associativity family** relative to cap
classes `κ i` of its input orbits and `κ'` of its output orbit: the class by which the cap class of
the output glued from the `κ i` along `u` (`TauCeti.Floer.SphericalCapClass.associativityGlue`)
differs from `κ'`. The difference is taken in the cap classes of loops, whose orientation is
opposite to that of `OrbitCapClass`, as for the class of a Floer pair of pants
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`). -/
noncomputable def associativityClass (κ : ∀ i, OrbitCapClass a ch (x i))
    (κ' : OrbitCapClass a ch y) : SphericalPeriodGroup a ch :=
  SphericalCapClass.associativityGlue hL hu.contMDiffOn_one.continuousOn
    (hu.tendsto_input_orbitLoop 0) (hu.tendsto_input_orbitLoop 1) (hu.tendsto_input_orbitLoop 2)
    hu.tendsto_output_orbitLoop (OrbitCapClass.toSphericalCapClass (κ 0))
    (OrbitCapClass.toSphericalCapClass (κ 1)) (OrbitCapClass.toSphericalCapClass (κ 2)) -ᵥ
      OrbitCapClass.toSphericalCapClass κ'

/-- The defining equation of
`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.associativityClass`. -/
theorem associativityClass_def (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    hu.associativityClass hL κ κ' =
      SphericalCapClass.associativityGlue hL hu.contMDiffOn_one.continuousOn
        (hu.tendsto_input_orbitLoop 0) (hu.tendsto_input_orbitLoop 1)
        (hu.tendsto_input_orbitLoop 2) hu.tendsto_output_orbitLoop
        (OrbitCapClass.toSphericalCapClass (κ 0)) (OrbitCapClass.toSphericalCapClass (κ 1))
        (OrbitCapClass.toSphericalCapClass (κ 2)) -ᵥ OrbitCapClass.toSphericalCapClass κ' :=
  (rfl)

/-- The class of a Floer solution vanishes exactly when the cap class glued from the `κ i` along it
is `κ'`. -/
@[simp]
theorem associativityClass_eq_zero_iff (κ : ∀ i, OrbitCapClass a ch (x i))
    (κ' : OrbitCapClass a ch y) :
    hu.associativityClass hL κ κ' = 0 ↔
      SphericalCapClass.associativityGlue hL hu.contMDiffOn_one.continuousOn
        (hu.tendsto_input_orbitLoop 0) (hu.tendsto_input_orbitLoop 1)
        (hu.tendsto_input_orbitLoop 2) hu.tendsto_output_orbitLoop
        (OrbitCapClass.toSphericalCapClass (κ 0)) (OrbitCapClass.toSphericalCapClass (κ 1))
        (OrbitCapClass.toSphericalCapClass (κ 2)) = OrbitCapClass.toSphericalCapClass κ' :=
  SphericalCapClass.vsub_eq_zero_iff_eq

/-- **The class of a Floer solution depends only on its values on the sphere.** The perturbations
and the almost complex structures of the two solutions may differ. -/
theorem associativityClass_congr {K' : ℂ → M → ℂ →L[ℝ] ℝ}
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u' : ℝ × ℝ → M}
    (hu' : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) K' J' (fun i ↦ (x i).val) y.val u')
    (h : EqOn u u' (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)))
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    hu.associativityClass hL κ κ' = hu'.associativityClass hL κ κ' := by
  rw [associativityClass_def, associativityClass_def,
    SphericalCapClass.associativityGlue_congr hL _ _ _ _ _ hu'.contMDiffOn_one.continuousOn
      (hu'.tendsto_input_orbitLoop 0) (hu'.tendsto_input_orbitLoop 1)
      (hu'.tendsto_input_orbitLoop 2) hu'.tendsto_output_orbitLoop h]

variable [PathConnectedSpace M]

/-- Recapping an input orbit by a class `B` of the period group subtracts `B` from the class of a
Floer solution. -/
@[simp]
theorem associativityClass_update (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y)
    (i : Fin 3) (B : SphericalPeriodGroup a ch) :
    hu.associativityClass hL (Function.update κ i (B +ᵥ κ i)) κ' =
      hu.associativityClass hL κ κ' - B := by
  fin_cases i <;>
    simp [associativityClass_def, vadd_vsub_assoc, sub_eq_neg_add]

/-- Recapping the output orbit by a class `B` of the period group adds `B` to the class of a Floer
solution. -/
@[simp]
theorem associativityClass_vadd_out (κ : ∀ i, OrbitCapClass a ch (x i))
    (κ' : OrbitCapClass a ch y) (B : SphericalPeriodGroup a ch) :
    hu.associativityClass hL κ (B +ᵥ κ') = hu.associativityClass hL κ κ' + B := by
  simp [associativityClass_def, vsub_vadd_eq_vsub_sub]

/-- **The recapping law.** Recapping the input orbits by classes `B i` and the output orbit by `B'`
subtracts the `B i` from the class of a Floer solution and adds `B'`. -/
theorem associativityClass_vadd (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y)
    (B : Fin 3 → SphericalPeriodGroup a ch) (B' : SphericalPeriodGroup a ch) :
    hu.associativityClass hL (fun i ↦ B i +ᵥ κ i) (B' +ᵥ κ') =
      hu.associativityClass hL κ κ' - ∑ i, B i + B' := by
  simp only [associativityClass_def, OrbitCapClass.toSphericalCapClass_vadd,
    SphericalCapClass.associativityGlue_vadd_left, SphericalCapClass.associativityGlue_vadd_middle,
    SphericalCapClass.associativityGlue_vadd_right, vadd_vsub_assoc, vsub_vadd_eq_vsub_sub,
    Fin.sum_univ_three]
  abel

end Class

section Index

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {H : Fin 3 → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}
  {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
  (hu : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
    (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) K J (fun i ↦ (x i).val) y.val u)
  (hL : 4 < L) (hσ : σ.IsSymplectic)
  (hc : ∀ p b, ch (hurewiczIntHom M p 1 b) = hσ.isNondegenerate.firstChernHom p b)
  (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H i)))
  (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))

/-- The **index** `2 c₁(A_u) + ∑ i, μ(x i, κ i) - μ(y, κ') - 2n` of a Floer solution `u` on a domain
of the associativity family with contractible asymptotic orbits `x i` and `y`, read at cap classes
`κ i` and `κ'` of the orbits, where `A_u` is the class of `u` relative to the caps and `2n` is the
dimension of the manifold. It is the sum of the indices of the two pairs of pants into which the
sphere splits as the neck length grows. For nondegenerate orbits it is the expected dimension of the
space of solutions near `u` on the fixed domain, so the expected dimension of the space of pairs
`(τ, u)` is one more. -/
noncomputable def associativityIndex (κ : ∀ i, OrbitCapClass a ch (x i))
    (κ' : OrbitCapClass a ch y) : ℤ :=
  2 * PeriodGroup.chern _ _ (hu.associativityClass hL κ κ') +
    ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) ⟨x i, κ i⟩ -
    CappedOrbit.hamiltonianGrading hσ hc hHouts ⟨y, κ'⟩ - Module.finrank ℝ E

/-- The defining equation of
`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.associativityIndex`. -/
theorem associativityIndex_def (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    hu.associativityIndex hL hσ hc hHs hHouts κ κ' =
      2 * PeriodGroup.chern _ _ (hu.associativityClass hL κ κ') +
        ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) ⟨x i, κ i⟩ -
        CappedOrbit.hamiltonianGrading hσ hc hHouts ⟨y, κ'⟩ - Module.finrank ℝ E :=
  (rfl)

/-- The index of a Floer solution depends only on its values on the sphere. -/
theorem associativityIndex_congr {K' : ℂ → M → ℂ →L[ℝ] ℝ}
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u' : ℝ × ℝ → M}
    (hu' : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) K' J' (fun i ↦ (x i).val) y.val u')
    (h : EqOn u u' (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)))
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    hu.associativityIndex hL hσ hc hHs hHouts κ κ' =
      hu'.associativityIndex hL hσ hc hHs hHouts κ κ' := by
  rw [associativityIndex_def, associativityIndex_def, hu.associativityClass_congr hL hu' h]

/-- **The index does not depend on the cap classes.** Recapping an orbit changes its grading by
twice the first Chern number of the sphere glued in, and the class of the solution accordingly. -/
theorem associativityIndex_eq_associativityIndex [PathConnectedSpace M]
    (κ₁ κ₂ : ∀ i, OrbitCapClass a ch (x i)) (κ₁' κ₂' : OrbitCapClass a ch y) :
    hu.associativityIndex hL hσ hc hHs hHouts κ₁ κ₁' =
      hu.associativityIndex hL hσ hc hHs hHouts κ₂ κ₂' := by
  have h := hu.associativityClass_vadd hL κ₂ κ₂' (fun i ↦ κ₁ i -ᵥ κ₂ i) (κ₁' -ᵥ κ₂')
  have hμ (i : Fin 3) := CappedOrbit.hamiltonianGrading_sub_hamiltonianGrading hσ hc (hHs i)
    (κ₁ i) (κ₂ i)
  have hμ' := CappedOrbit.hamiltonianGrading_sub_hamiltonianGrading hσ hc hHouts κ₁' κ₂'
  simp only [vsub_vadd] at h
  rw [associativityIndex_def, associativityIndex_def, h]
  simp only [map_add, map_sub, Fin.sum_univ_three]
  linarith [hμ 0, hμ 1, hμ 2]

end Index

section Energy

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {H : Fin 3 → ℝ → M → ℝ} {Hout : ℝ → M → ℝ} {T₀ T₁ : ℝ}
  {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}

/-- **The energy identity on a domain of the associativity family at capped orbits.** Let `(M, σ)`
be a closed symplectic manifold, whose symplectic form has the integral over spheres given by `a` of
their Hurewicz classes. On the sphere with three input ends of the member `(L, τ)`, `L > 4`, let `K`
be a smooth perturbation which beyond the height `T₀` is `H_i(t) dt` on the input end `i` and
`Hout(t) dt` on the output end, for smooth Hamiltonians of period one, and let `J` be smooth, tamed
by `σ`, and equal to `Jin i t` and `Jout t` beyond the height `T₁` of the ends. Let `u` be a Floer
solution with contractible asymptotic orbits `x i` and `y`. Then for all cap classes `κ i` and `κ'`
of the orbits the energy of `u` is `∑ i, A(x i, κ i) - A(y, κ')`, plus the area of the class of `u`,
minus the integrated curvature of `K`. -/
theorem setIntegral_floerEnergyDensity_eq_sum_action_sub_action
    (hu : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) K J (fun i ↦ (x i).val) y.val u)
    (hL : 4 < L) (hσ : σ.IsSymplectic) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
    (hK : ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKin : ∀ i z x v, T₀ ≤ z.re → K (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z) x
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i *
        (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKout : ∀ z x v, z.re ≤ -T₀ →
      K (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H i)))
    (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
        (extChartAt I α).target))
    (hJt : ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      ∀ x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJin : ∀ i s t x, T₁ ≤ s →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t)) x = Jin i t x)
    (hJout : ∀ s t x, T₁ ≤ s → J (endChart inf (-s, t)) x = Jout t x)
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      (∑ i, CappedOrbit.hamiltonianAction hσ ha (hHs i) ⟨x i, κ i⟩) -
        CappedOrbit.hamiltonianAction hσ ha hHouts ⟨y, κ'⟩ +
        PeriodGroup.area _ _ (hu.associativityClass hL κ κ') -
        ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
          σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hω := hσ.isNondegenerate
  have hs := (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
    (L := L) (by linarith) τ).1
  -- The loops along the ends converge to the orbits in `C¹`.
  have hin (i : Fin 3) := (hu.mem_periodicSolutions_and_hasLoopLimit_input hω hK hJ hJt (hs i)
    (T₀ := max T₀ T₁) (fun z x v hz ↦ hKin i z x v ((le_max_left _ _).trans hz)) (hH i) (hHs i)
    fun s t x hs ↦ hJin i s t x ((le_max_right _ _).trans hs)).2
  have hout := (hu.mem_periodicSolutions_and_hasLoopLimit_output hω hK hJ hJt (T₀ := max T₀ T₁)
    (fun z x v hz ↦ hKout z x v (hz.trans (neg_le_neg (le_max_left _ _)))) hHout hHouts
    fun s t x hs ↦ hJout s t x ((le_max_right _ _).trans hs)).2
  simp only [CappedOrbit.hamiltonianAction, CappedOrbit.action_def, hu.associativityClass_def,
    Fin.sum_univ_three]
  exact hω.integral_floerEnergyDensity_eq_action_add_action_add_action_sub_action
    (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKin hKout hH (fun i ↦ (hHs i).of_le (by simp))
    hHout (hHouts.of_le (by simp)) hL (hu.contMDiffOn hω hK hJ) hu.integrableOn
    (hu.tendsto_input_orbitLoop 0) (hu.tendsto_input_orbitLoop 1) (hu.tendsto_input_orbitLoop 2)
    hu.tendsto_output_orbitLoop (hin 0) (hin 1) (hin 2) hout ha _ _ _ _ _ _ _ _

/-- **The action estimate for a solution of the associativity family.** Let `u` be a Floer solution
on the sphere of the member `(L, τ)`, `L > 4`, in a closed symplectic manifold, with contractible
asymptotic orbits `x i` and `y`, for smooth data which are cylindrical on the ends, with `J` tamed.
If the integrated curvature of `K` along `u` is at least `-C`, then for all cap classes `κ i` and
`κ'` of the orbits the action of `(y, κ')` is at most the sum of the actions of the `(x i, κ i)`,
plus the area of the class of `u`, plus `C`. -/
theorem hamiltonianAction_le_sum_add_area_associativityClass_add
    (hu : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) K J (fun i ↦ (x i).val) y.val u)
    (hL : 4 < L) (hσ : σ.IsSymplectic) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
    (hK : ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKin : ∀ i z x v, T₀ ≤ z.re → K (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z) x
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i *
        (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKout : ∀ z x v, z.re ≤ -T₀ →
      K (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H i)))
    (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
        (extChartAt I α).target))
    (hJt : ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      ∀ x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJin : ∀ i s t x, T₁ ≤ s →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t)) x = Jin i t x)
    (hJout : ∀ s t x, T₁ ≤ s → J (endChart inf (-s, t)) x = Jout t x) {C : ℝ}
    (hC : -C ≤ ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    CappedOrbit.hamiltonianAction hσ ha hHouts ⟨y, κ'⟩ ≤
      (∑ i, CappedOrbit.hamiltonianAction hσ ha (hHs i) ⟨x i, κ i⟩) +
        PeriodGroup.area _ _ (hu.associativityClass hL κ κ') + C := by
  have h := hu.setIntegral_floerEnergyDensity_eq_sum_action_sub_action hL hσ ha hK hKin hKout hH hHs
    hHout hHouts hJ hJt hJin hJout κ κ'
  linarith [hu.setIntegral_floerEnergyDensity_nonneg hσ.isNondegenerate hJt]

end Energy

end TauCeti.SmoothTwoForm.IsFloerPuncturedSphere
