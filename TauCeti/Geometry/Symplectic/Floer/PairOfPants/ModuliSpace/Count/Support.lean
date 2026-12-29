/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Energy
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants.Finite
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The classes of Floer pairs of pants in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold, and let `K` and `J` be smooth Floer data on
the pair of pants `S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and `J_q(t)` far out on every end `q`, with
`J` tamed by `σ`. The Floer pairs of pants (`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) with fixed
contractible orbits `x_q` are sorted by their class in the period group, relative to cap classes
`κ_q` of the orbits (`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`). This file proves the
two properties of the set of these classes that make a count of solutions, class by class, a series
in the completed coefficient ring of Floer homology.

* The areas of the classes are bounded below, since the energy is nonnegative and the integrated
  curvature of `K` is bounded.
* If the one-periodic orbits of the `H_q` are nondegenerate, only finitely many classes have area
  less than a given `L`.

The second property does not follow from the first: the area may take infinitely many values in a
bounded interval on the spherical classes, even on those of a given first Chern number. It is a
compactness property of the solutions. Solutions of bounded energy have bounded integrals of every
closed two-form, not only of `σ`, so their classes lie in a bounded part of a finitely generated
group. No monotonicity is assumed, and nothing is assumed of the bubbling of spheres or of the
regularity of the data.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerPairOfPants.hamiltonianAction_le_add_add_area_productClass_add`: the lower bound for the
  area of the class of a Floer pair of pants, as a bound for the action of its output.
* `finite_setOf_productClass_eq_and_setIntegral_floerEnergyDensity_le`: solutions of bounded energy
  represent finitely many classes.
* `finite_setOf_productClass_eq_and_area_lt`: finitely many classes below every area level.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for the coefficients of
  Floer homology.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  pair-of-pants product over the Novikov ring.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

section Action

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)

include hK hKH hH hJ hJt hJe

/-- **The class of a Floer pair of pants bounds the action of its output.** Let `u` be a Floer pair
of pants with contractible orbits `x_q`, whose curvature integral is at least `-C`. For all cap
classes `κ_q` of the orbits,
`A(x_∞, κ_∞) ≤ A(x_0, κ_0) + A(x_1, κ_1) + σ(A_u) + C`, where `A_u` is the class of `u` relative to
the `κ_q`. This is the energy identity together with the positivity of the energy. -/
theorem IsFloerPairOfPants.hamiltonianAction_le_add_add_area_productClass_add
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    {u : ℝ × ℝ → M} (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) {C : ℝ}
    (hC : -C ≤ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    CappedOrbit.hamiltonianAction hσ ha (hHs .inf) ⟨x .inf, κ .inf⟩ ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs .zero) ⟨x .zero, κ .zero⟩ +
        CappedOrbit.hamiltonianAction hσ ha (hHs .one) ⟨x .one, κ .one⟩ +
        PeriodGroup.area _ _ (hu.productClass κ) + C := by
  have h := hu.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action hσ.isNondegenerate ha
    hK hKH hH hHs hJ hJt hJe κ
  have h₀ := hu.setIntegral_floerEnergyDensity_nonneg hσ.isNondegenerate hJt
  dsimp only at h
  rw [h] at h₀
  linarith

end Action

section Finite

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  (hσ : σ.IsSymplectic)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
  (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))

include hσ hK hKH hH hHs hJ hJt hJe hnd

/-- **Floer pairs of pants of bounded energy represent finitely many classes.** The homomorphisms
`a` and `c` that define the cap classes are arbitrary. -/
theorem finite_setOf_productClass_eq_and_setIntegral_floerEnergyDensity_le
    (κ : ∀ q, OrbitCapClass a c (x q)) (E₀ : ℝ) :
    {B : SphericalPeriodGroup a c | ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.productClass κ = B ∧ ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀}.Finite := by
  have hω := hσ.isNondegenerate
  obtain ⟨hJq, -, -⟩ := hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe
  have hX (v : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤)
    (fun z hz x ↦ hK z hz x v) α
  -- The data are constant in a parameter in `Unit`.
  have hf (α : M) : MapsTo (fun w : (Unit × ℝ × ℝ) × E ↦ (w.1.2, w.2))
      ((univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) := fun _ hw ↦ ⟨hw.1.2, hw.2⟩
  -- Every closed two-form has bounded integrals over the solutions of energy at most `E₀`.
  choose C hC using fun φ : closedForms I M 2 ↦
    hω.exists_forall_norm_setIntegral_truncation_le_of_floer (P := Unit) (K := fun _ ↦ K)
      (J := fun _ ↦ J) (T₀ := T₀) (φ.val.isSmoothForm.of_le (by simp))
      ((mem_closedForms I _).mp φ.property) isCompact_univ
      (fun α ↦ σ.continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const (hX 1 α).continuousOn
        (hf α))
      (fun α ↦ σ.continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const
        (hX Complex.I α).continuousOn (hf α))
      (fun α ↦ continuousOn_almostComplexInChartAt_uncurry_const (hJ α).continuousOn (hf α))
      (fun q α ↦ contDiffOn_almostComplexInChartAt_comp ((hJq q α).of_le (by norm_num))
        contDiff_snd fun w hw ↦ ⟨mem_univ _, hw.2⟩)
      (fun _ _ ↦ hJt) (fun _ _ ↦ hKH) hH
      (fun q ↦ (hHs q).of_le (by simp)) (fun _ _ ↦ hJe)
      (fun q y hy ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
        ((hHs q).of_le (by simp)) hy (hnd q y hy)) E₀
  -- The classes are determined by the glued cap classes, of which there are finitely many.
  let ι := {u : ℝ × ℝ → M // ∃ _ : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u,
    ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀}
  have hu (i : ι) := i.property.choose
  have hs (i : ι) := (hu i).contMDiffOn hω hK hJ
  have hL (i : ι) (q : Puncture) := (hu i).hasLoopLimit hω hK hKH hH hHs hJ hJt hJe q
  have hcap (q : Puncture) := exists_isSmoothBasedCap_orbitLoop
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) (x q)
  have hfin := SphericalCapClass.finite_range_pantsGlue_of_forall_norm_setIntegral_le
    (u := fun i : ι ↦ i.val) hs (fun i ↦ (hu i).tendsto_input (by decide))
    (fun i ↦ (hu i).tendsto_input (by decide)) (fun i ↦ (hu i).tendsto_output)
    (fun i q hq ↦ ⟨_, by simpa [comp_def, Puncture.endSign_eq_one hq] using hL i q⟩)
    (fun i ↦ ⟨_, by simpa using hL i .inf⟩) (hcap .zero) (hcap .one) (hcap .inf) C
    (fun φ i ↦ .of_forall (hC φ () (mem_univ _) ((hs i).of_le (by simp))
      (hu i).isComplexLinearMap (hω.floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le
        isOpen_thricePuncturedSphereReal.measurableSet (K := fun _ ↦ K) (J := fun _ ↦ J)
        (u := fun _ ↦ i.val) (fun _ ↦ hJt) (fun _ ↦ (hu i).isComplexLinearMap)
        (fun _ ↦ (hu i).integrableOn) (fun _ ↦ i.property.choose_spec) |>.2.2 0)))
    (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one))
  refine (hfin.image (· -ᵥ OrbitCapClass.toSphericalCapClass (κ .inf))).subset ?_
  rintro _ ⟨u, hu', rfl, hE⟩
  refine ⟨_, ⟨⟨u, hu', hE⟩, rfl⟩, ?_⟩
  rw [IsFloerPairOfPants.productClass_def, SphericalCapClass.pairOfPantsGlue_def]

/-- **Finitely many classes of Floer pairs of pants below every area level.** Let `a` be the
integral of `σ` on spherical classes, and let the one-periodic orbits of the `H_q` be nondegenerate.
For contractible orbits `x_q` with cap classes `κ_q` and every `L`, only finitely many classes of
area less than `L` in the period group are the class of a Floer pair of pants with the orbits `x_q`.
The areas of the spherical classes may be dense in `ℝ`. -/
theorem finite_setOf_productClass_eq_and_area_lt
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (κ : ∀ q, OrbitCapClass a c (x q)) (L : ℝ) :
    {B : SphericalPeriodGroup a c | (∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.productClass κ = B) ∧ PeriodGroup.area _ _ B < L}.Finite := by
  obtain ⟨C, -, hC⟩ := hσ.isNondegenerate
    |>.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm
      (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKH hH (fun q ↦ (hHs q).of_le (by simp))
      isCompact_univ
  -- By the energy identity a bound for the area is a bound for the energy.
  refine (finite_setOf_productClass_eq_and_setIntegral_floerEnergyDensity_le hσ hK hKH hH hHs hJ
    hJt hJe hnd κ (CappedOrbit.hamiltonianAction hσ ha (hHs .zero) ⟨x .zero, κ .zero⟩ +
      CappedOrbit.hamiltonianAction hσ ha (hHs .one) ⟨x .one, κ .one⟩ -
      CappedOrbit.hamiltonianAction hσ ha (hHs .inf) ⟨x .inf, κ .inf⟩ + L + C)).subset ?_
  rintro _ ⟨⟨u, hu, rfl⟩, hL⟩
  refine ⟨u, hu, rfl, ?_⟩
  have h := hu.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action hσ.isNondegenerate ha
    hK hKH hH hHs hJ hJt hJe κ
  dsimp only at h
  rw [h]
  linarith [(abs_le.1 (hC u (mapsTo_univ _ _))).1]

end Finite

end TauCeti.SmoothTwoForm
