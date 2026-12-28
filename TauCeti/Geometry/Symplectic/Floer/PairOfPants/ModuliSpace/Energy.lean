/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.LoopLimit

/-!
# The energy of Floer pairs of pants at capped orbits

Let `σ` be a closed nondegenerate two-form on a closed manifold `M`, and let `K` and `J` be smooth
Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and `J_q(t)` far out on every
end `q`, with `J` tamed by `σ`. Let `u` be a Floer pair of pants
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) whose asymptotic loops are contractible one-periodic
orbits `x_q` of the `H_q`. For cap classes `κ_q` of the orbits this file proves

`E(u) = A(x_0, κ_0) + A(x_1, κ_1) - A(x_∞, κ_∞) + σ(A_u) - ∫_S R_K(u)`,

where `A(x, κ)` is the capped action (`TauCeti.Floer.CappedOrbit.action`), `R_K` is the curvature of
`K`, and `A_u` is the class of `u` relative to the `κ_q`
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`): the class by which the cap class glued
from `κ_0` and `κ_1` along `u` differs from `κ_∞`. It is the class whose first Chern number enters
the index of the linearized operator at `u`
(`IsFloerPairOfPants.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in the
namespace `TauCeti.SmoothTwoForm`).

The form `σ` need not be weakly exact, and the orbits need not be nondegenerate. A Floer pair of
pants is only assumed to have finite energy and `C⁰`-convergent ends. What the identity needs beyond
this is that the loops of `u` converge in `C¹` along the ends
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.hasLoopLimit`), which is a form of
`TauCeti.SmoothTwoForm.IsFloerPairOfPants.tendsto_tangentBundle_mfderiv`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`: the class of a Floer pair of pants
  relative to cap classes of its asymptotic orbits.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerPairOfPants.hasLoopLimit`: the loops along the ends converge in `C¹`.
* `IsFloerPairOfPants.tendsto_input` and `IsFloerPairOfPants.tendsto_output`: the convergence of the
  ends to the loops of the orbits, in the end charts.
* `IsFloerPairOfPants.productClass_update_zero`, `IsFloerPairOfPants.productClass_update_one` and
  `IsFloerPairOfPants.productClass_update_inf`: the recapping laws of the class of a Floer pair of
  pants, and `IsFloerPairOfPants.productClass_eq_zero_iff`: when it vanishes.
* `IsFloerPairOfPants.setIntegral_floerEnergyDensity_eq_action`: the energy identity.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 8.1, on the energy identity for Hamiltonian
  perturbations.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the energy of the pair of pants.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

section LoopLimit

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : Puncture → ℝ → M} {u : ℝ × ℝ → M}

/-- **The loops of a Floer pair of pants converge in `C¹`.** Along every end `q` of a Floer pair of
pants `u` in a closed manifold, read in the end chart with the height growing towards the puncture,
the loops of `u` converge together with their velocities to the asymptotic loop. The angular
coordinate is that of the end chart, so on the output end the loop `x_∞`, which is read in the
positive end chart, is run backwards. -/
theorem IsFloerPairOfPants.hasLoopLimit (hu : IsFloerPairOfPants ω K J x u)
    (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) (q : Puncture) :
    HasLoopLimit I (fun z ↦ u (endChart q (q.endSign * z.1, z.2)))
      fun t ↦ x q (q.endSign * t) := by
  have hx := hu.mem_periodicSolutions hω hK hKH hH hHs hJ hJt hJe q
  have hxs : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) (x q) :=
    contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent
      (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl
        (contMDiff_uncurry_positiveEndHamiltonian (hHs q))) (TauCeti.mem_periodicSolutions.1 hx).1
  have hsign (t : ℝ) : HasDerivAt (fun t ↦ q.endSign * t) q.endSign t := by
    simpa using (hasDerivAt_id t).const_mul q.endSign
  refine ⟨hxs.comp (contDiff_const.mul contDiff_id).contMDiff,
    periodic_comp_endSign_mul (periodic_of_mem_periodicSolutions hx), fun t ↦ ?_⟩
  -- The velocity of the limit loop.
  have hlim : (Manifold.curveVelocity I (fun t ↦ x q (q.endSign * t)) t : E) =
      q.endSign • ω.hamiltonianVectorField (positiveEndHamiltonian H q (q.endSign * t))
        (x q (q.endSign * t)) := by
    rw [← curveVelocity_eq_of_mem_periodicSolutions hx]
    exact Manifold.curveVelocity_comp (hsign t) (hxs.mdifferentiableAt (by simp))
  -- The velocities of the loops are derivatives of `u` in the positive end chart.
  have hmap : Tendsto (fun p : ℝ × ℝ ↦ (p.1, q.endSign * p.2)) (atTop ×ˢ 𝓝 t)
      (atTop ×ˢ 𝓝 (q.endSign * t)) :=
    tendsto_id.prodMap ((continuous_const_mul q.endSign).tendsto t)
  have h := (hu.tendsto_tangentBundle_mfderiv hω hK hKH hH hHs hJ hJt hJe q (q.endSign * t)
    (0, q.endSign)).comp hmap
  rw [← hlim] at h
  refine h.congr' ?_
  filter_upwards [(eventually_gt_atTop 0).prod_inl (𝓝 t)] with p hp
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) (p.1, q.endSign * p.2) :=
    ((hu.contMDiffOn_one.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (positiveEndChart_mem_thricePuncturedSphereReal (z := (p.1, q.endSign * p.2)) hp))).comp _
        (contDiff_positiveEndChart q 1).contMDiff.contMDiffAt).mdifferentiableAt one_ne_zero
  have hg : HasDerivAt (fun t ↦ (p.1, q.endSign * t)) ((0 : ℝ), q.endSign) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hsign p.2)
  have hv := hd.curveVelocity_comp_mfderiv (g := fun t ↦ (p.1, q.endSign * t)) hg
  have he : (fun t ↦ u (endChart q (q.endSign * p.1, t))) =
      (u ∘ positiveEndChart q) ∘ fun t ↦ (p.1, q.endSign * t) :=
    comp_endChart_eq_comp_positiveEndChart u q p.1
  exact ((congrArg (fun f : ℝ → M ↦ (⟨f p.2, Manifold.curveVelocity I f p.2⟩ :
    TangentBundle I M)) he).trans (congrArg (Bundle.TotalSpace.mk _) hv)).symm

end LoopLimit

/-! ### The energy at capped orbits -/

section Capped

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {u : ℝ × ℝ → M}

section Class

variable {X : Puncture → ℝ → (x : M) → TangentSpace I x}
  {x : ∀ q, contractiblePeriodicSolutions (X q) 1}

/-- Along an input end, a Floer pair of pants converges to the loop of its orbit. -/
theorem IsFloerPairOfPants.tendsto_input
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) {q : Puncture}
    (hq : q ≠ .inf) (t : unitInterval) :
    Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)) := by
  have hq₁ : q.endSign = 1 := by cases q <;> simp_all
  simpa only [positiveEndChart_of_endSign_eq_one hq₁, hq₁, one_mul, orbitLoop_apply] using
    hu.tendsto q t

/-- Along the output end, a Floer pair of pants converges to the loop of its orbit. -/
theorem IsFloerPairOfPants.tendsto_output
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) (t : unitInterval) :
    Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)) := by
  have h := (hu.tendsto .inf (-t)).comp
    (tendsto_neg_atBot_atTop.prodMap (continuous_neg.tendsto (t : ℝ)))
  simp only [endSign_inf, neg_mul, one_mul, neg_neg] at h
  rw [orbitLoop_apply]
  exact h.congr fun z ↦ by simp [Prod.map, positiveEndChart_inf]

/-- **The class of a Floer pair of pants** relative to cap classes `κ_q` of its asymptotic orbits:
the class by which the cap class of `x_∞` glued from `κ_0` and `κ_1` along `u`
(`TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`) differs from `κ_∞`. The difference is taken in
the cap classes of loops, whose orientation is opposite to that of `OrbitCapClass`
(`TauCeti.Floer.OrbitCapClass.vsub_def`), so in the cap classes of orbits it is `κ_∞` minus the
glued class, as in `TauCeti.Floer.productClass`. -/
noncomputable def IsFloerPairOfPants.productClass
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) : SphericalPeriodGroup a c :=
  SphericalCapClass.pairOfPantsGlue hu.contMDiffOn_one.continuousOn
    (hu.tendsto_input (by decide)) (hu.tendsto_input (by decide)) hu.tendsto_output
    (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
      OrbitCapClass.toSphericalCapClass (κ .inf)

/-- The defining equation of `TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`. -/
theorem IsFloerPairOfPants.productClass_def
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = SphericalCapClass.pairOfPantsGlue hu.contMDiffOn_one.continuousOn
      (hu.tendsto_input (by decide)) (hu.tendsto_input (by decide)) hu.tendsto_output
      (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
        OrbitCapClass.toSphericalCapClass (κ .inf) :=
  (rfl)

/-- The class of a Floer pair of pants vanishes exactly when the cap class glued from `κ_0` and
`κ_1` along it is `κ_∞`. -/
theorem IsFloerPairOfPants.productClass_eq_zero_iff
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = 0 ↔ SphericalCapClass.pairOfPantsGlue hu.contMDiffOn_one.continuousOn
      (hu.tendsto_input (by decide)) (hu.tendsto_input (by decide)) hu.tendsto_output
      (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one)) =
        OrbitCapClass.toSphericalCapClass (κ .inf) :=
  SphericalCapClass.vsub_eq_zero_iff_eq

variable [PathConnectedSpace M]

/-- Recapping the first input orbit by a class `B` of the period group subtracts `B` from the class
of a Floer pair of pants. -/
@[simp]
theorem IsFloerPairOfPants.productClass_update_zero
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    hu.productClass (Function.update κ .zero (B +ᵥ κ .zero)) = hu.productClass κ - B := by
  simp [productClass_def, vadd_vsub_assoc, neg_add_eq_sub]

/-- Recapping the second input orbit by a class `B` of the period group subtracts `B` from the
class of a Floer pair of pants. -/
@[simp]
theorem IsFloerPairOfPants.productClass_update_one
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    hu.productClass (Function.update κ .one (B +ᵥ κ .one)) = hu.productClass κ - B := by
  simp [productClass_def, vadd_vsub_assoc, neg_add_eq_sub]

/-- Recapping the output orbit by a class `B` of the period group adds `B` to the class of a Floer
pair of pants. -/
@[simp]
theorem IsFloerPairOfPants.productClass_update_inf
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    hu.productClass (Function.update κ .inf (B +ᵥ κ .inf)) = hu.productClass κ + B := by
  simp [productClass_def, vsub_vadd_eq_vsub_sub]

end Class

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **The energy identity of a Floer pair of pants at capped orbits.** Let `σ` be a closed
nondegenerate two-form on a closed manifold `M`, whose integral over spheres is `a` of their
Hurewicz classes. Let `K` and `J` be smooth Floer data on the pair of pants, equal beyond the height
`T₀` on every end `q` to `H_q(t) dt` for smooth one-periodic Hamiltonians `H_q` and, in the positive
end chart, to `J_q(t)`, with `J` tamed by `σ`. Let `u` be a Floer pair of pants whose asymptotic
loops are contractible one-periodic orbits `x_q` of the `H_q`. Then for all cap classes `κ_q` of the
orbits the energy of `u` is `A(x_0, κ_0) + A(x_1, κ_1) - A(x_∞, κ_∞)`, plus the area of the class of
`u` relative to the `κ_q`, minus the integrated curvature of `K`. -/
theorem IsFloerPairOfPants.setIntegral_floerEnergyDensity_eq_action
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hσ : σ.IsNondegenerate) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    let A (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℝ :=
      CappedOrbit.action (hσ.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ₁ hdσ ha
        (H q) p
    ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      A .zero ⟨x .zero, κ .zero⟩ + A .one ⟨x .one, κ .one⟩ - A .inf ⟨x .inf, κ .inf⟩ +
        PeriodGroup.area _ _ (hu.productClass κ) -
        ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hL (q : Puncture) := hu.hasLoopLimit hσ hK hKH hH hHs hJ hJt hJe q
  simp only [endSign_mul_endSign_mul] at hL
  intro A
  simp only [A, CappedOrbit.action_def, hu.productClass_def]
  exact hσ.integral_floerEnergyDensity_eq_action_add_action_sub_action_of_hasLoopLimit
    (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKH hH (fun q ↦ (hHs q).of_le (by simp))
    (hu.contMDiffOn hσ hK hJ) hu.integrableOn (hu.tendsto_input (by decide))
    (hu.tendsto_input (by decide)) hu.tendsto_output (by simpa [comp_def] using hL .zero)
    (by simpa [comp_def] using hL .one) (by simpa using hL .inf) (ha _) (ha _) (ha _) _ _ _ _ _ _

end Capped

end TauCeti.SmoothTwoForm
