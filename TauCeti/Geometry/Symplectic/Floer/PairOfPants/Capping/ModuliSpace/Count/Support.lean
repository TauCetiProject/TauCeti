/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.AlmostComplex
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants.Finite
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capping
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capping.FormIntegral
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.Instances.Real.Periodic

/-!
# The classes of the solutions of the capping family in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold and `H_r` Hamiltonians at the three ends of the pair of
pants, with nondegenerate one-periodic orbits. The capping family plumbs the negative plane with
Hamiltonian `H_1` into the input end `1`, along necks of length `L > 4`. This file proves that the
solutions of all its members together represent only finitely many classes
(`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.cappingClass`) of area less than a given `Λ`. This
makes the counts of rigid pairs `(L, u)` a series in the completed coefficient ring of Floer
homology.

The set `(4, ∞)` of neck lengths is not compact, and as `L → ∞` the solutions break along the neck.
The finiteness is nevertheless uniform in `L`: the integrated curvatures of the data are bounded by
a constant which does not depend on `L`, so a bound for the area of a class bounds the energy of the
solutions which represent it, and solutions of bounded energy have bounded integrals of all closed
two-forms, uniformly in `L`. No monotonicity is assumed.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `finite_setOf_cappingClass_eq_and_setIntegral_floerEnergyDensity_le`: solutions of bounded energy
  represent finitely many classes.
* `finite_setOf_cappingClass_eq_and_area_lt`: finitely many classes below every area level.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for the coefficients of
  Floer homology.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Ja Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jr : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H zero t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H inf t)) 1}

/-- Every closed two-form has bounded integrals over the solutions of the capping family of bounded
energy, uniformly in the neck length. -/
private theorem exists_forall_norm_setIntegral_capping_le (hω : σ.IsNondegenerate)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r)))
    (hJ : IsCappingStructure hω J Ja Jb Jr T₀)
    (hnd : ∀ r, ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H r t)) 0 1) (p 0))
    {φ : RoughForm I M ℝ 2} (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (E₀ : ℝ) :
    ∃ C, ∀ L, 4 < L → ∀ ⦃u : ℝ × ℝ → M⦄, ∀ _ : IsFloerPuncturedSphere σ
      (fun _ : Unit ↦ 0) (fun _ ↦ 1) (plumbedPerturbation (Pi.single inf (H one)) H one L) (J L)
      (fun _ ↦ x.val) y.val u,
      ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
          (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀ →
      ∀ R, ‖∫ z in equivRealProdCLM.symm ⁻¹' truncation R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have hS := thricePuncturedSphereReal_subset_movingEndsDomain_zero
  obtain ⟨C, hC⟩ :=
    hω.exists_forall_norm_setIntegral_plumbedPerturbation_single_inf_le_of_floer hφ hdφ
      (q := one) (by decide) hH (fun r ↦ (hHs r).of_le (by simp))
      (fun α ↦ (hJ.contDiffOn_plane α).continuousOn) hJ.tames_plane
      (fun α ↦ (hJ.contDiffOn_pants α).of_le (by simp))
      (fun _ hz ↦ hJ.tames_pants hz) hJ.eq_pants (fun _ hL w _ ↦ hJ.eq_plane hL w)
      (fun r s t x hs ↦ congrFun (hJ.apply_positiveEndChart r s t hs) x)
      (fun r p hp ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
        ((hHs r).of_le (by simp)) hp (hnd r p hp)) E₀
  refine ⟨C, fun L hL u hu hE ↦ hC L hL ?_ (fun z hz ↦ hu.isComplexLinearMap z (hS hz)) ?_⟩
  · exact ((hu.contMDiffOn hω (contMDiffAt_plumbedPerturbation_of_mem_movingEndsDomain_zero
      (n := ⊤) hH hHs hL) (hJ.contDiffOn hL)).mono hS).of_le (by simp)
  · rw [← setLIntegral_congr movingEndsDomain_zero_ae_eq_thricePuncturedSphereReal]
    exact hω.floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le
      (isOpen_movingEndsDomain _).measurableSet
      (K := fun _ ↦ plumbedPerturbation (Pi.single inf (H one)) H one L) (J := fun _ ↦ J L)
      (u := fun _ ↦ u) (fun _ ↦ hJ.tames hL) (fun _ ↦ hu.isComplexLinearMap)
      (fun _ ↦ hu.integrableOn) (fun _ ↦ hE) |>.2.2 0

/-- **Solutions of the capping family of bounded energy represent finitely many classes.** Let `σ`
be a nondegenerate two-form on a closed manifold, not necessarily closed, and let the one-periodic
orbits of the Hamiltonians `H r` be nondegenerate. For contractible orbits `x` and `y` with cap
classes `κ` and `κ'` and every `E₀`, only finitely many classes in the period group are the class of
a solution of the capping family with these orbits and energy at most `E₀`, for all neck lengths
`L > 4` together. The homomorphisms `a` and `ch` that define the cap classes are arbitrary. -/
theorem finite_setOf_cappingClass_eq_and_setIntegral_floerEnergyDensity_le
    (hω : σ.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r)))
    (hJ : IsCappingStructure hω J Ja Jb Jr T₀)
    (hnd : ∀ r, ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H r t)) 0 1) (p 0))
    (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) (E₀ : ℝ) :
    {A : SphericalPeriodGroup a ch | ∃ L, 4 < L ∧ ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1)
        (plumbedPerturbation (Pi.single inf (H one)) H one L) (J L) (fun _ ↦ x.val) y.val u),
      hu.cappingClass κ κ' = A ∧
        ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
            (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀}.Finite := by
  -- The classes are determined by the glued cap classes, of which there are finitely many.
  let ι := {p : ℝ × (ℝ × ℝ → M) // 4 < p.1 ∧ ∃ _ : IsFloerPuncturedSphere σ
      (fun _ : Unit ↦ 0) (fun _ ↦ 1) (plumbedPerturbation (Pi.single inf (H one)) H one p.1)
      (J p.1) (fun _ ↦ x.val) y.val p.2,
    ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one p.1
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one p.1
        (equivRealProdCLM.symm z) x Complex.I) p.2 z ≤ E₀}
  have hu (j : ι) := j.property.2.choose
  have hlim (j : ι) := (hu j).hasLoopLimit_of_capping (T₀ := max T₀ 1) j.property.1 hω hH hHs
    (hJ.contDiffOn j.property.1) (hJ.tames j.property.1)
    (fun s t x hs ↦ congrFun (hJ.apply_endChart_zero j.property.1 hs t) x)
    (Jinf := fun t ↦ Jr inf (-t))
    fun s t x hs ↦ congrFun (hJ.apply_endChart_inf j.property.1 hs t) x
  have hcap := exists_isSmoothBasedCap_orbitLoop
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs zero)) x
  have hcap' := exists_isSmoothBasedCap_orbitLoop
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs inf)) y
  choose C hC using fun φ : closedForms I M 2 ↦ exists_forall_norm_setIntegral_capping_le
    (x := x) (y := y) hω hH hHs hJ hnd (φ.val.isSmoothForm.of_le (by simp))
    ((mem_closedForms I _).mp φ.property) E₀
  obtain ⟨D, hD⟩ := SphericalCapClass.mk_surjective (OrbitCapClass.toSphericalCapClass κ)
  have hfin := SphericalCapClass.finite_range_pantsGlue_mk_of_forall_norm_setIntegral_le
    (a := a) (c := ch) (u := fun j : ι ↦ j.val.2)
    (fun j ↦ ((hu j).contMDiffOn hω (contMDiffAt_plumbedPerturbation_of_mem_movingEndsDomain_zero
      (n := ⊤) hH hHs j.property.1) (hJ.contDiffOn j.property.1)).mono
        thricePuncturedSphereReal_subset_movingEndsDomain_zero)
    (fun j ↦ (hu j).tendsto_endChart_zero_orbitLoop)
    (fun j ↦ tendsto_comp_endChart_of_continuousAt (hu j).contMDiffAt_endCenter_one.continuousAt)
    (fun j ↦ (hu j).tendsto_output_orbitLoop (x := fun _ ↦ x))
    (fun j ↦ ⟨_, (hlim j).1⟩) (fun j ↦ ⟨_, (hlim j).2.1⟩) (fun j ↦ ⟨_, (hlim j).2.2⟩)
    (fun _ ↦ hcap) (fun _ ↦ ⟨_, isSmoothBasedCap_refl (I := I) _⟩) hcap' C
    (fun φ ↦ |RawCap.area (φ.val : RoughForm I M ℝ 2) hcap D|) 0
    (fun φ j ↦ .of_forall (hC φ _ j.property.1 (hu j) j.property.2.choose_spec))
    (fun _ ↦ D) (fun _ ↦ (isSmoothBasedCap_refl (I := I) _).homotopyClass) (fun _ _ ↦ le_rfl)
    fun φ _ ↦ by
      rw [IsSmoothBasedCap.homotopyClass_refl, RawCap.area_id (φ.val.isSmoothForm.of_le (by simp))
        ((mem_closedForms I _).mp φ.property), abs_zero, Pi.zero_apply]
  refine (hfin.image (· -ᵥ OrbitCapClass.toSphericalCapClass κ')).subset ?_
  rintro _ ⟨L, hL, u, hu', rfl, hE⟩
  refine ⟨_, ⟨⟨(L, u), hL, hu', hE⟩, rfl⟩, ?_⟩
  simp only [hu'.cappingClass_def κ κ', SphericalCapClass.pairOfPantsGlue_def, hD]

/-- **Finitely many classes of the capping family below every area level.** Let `σ` be a symplectic
form on a closed manifold and `a` its integral on spherical classes, and let the one-periodic orbits
of the Hamiltonians `H r` be nondegenerate. For contractible orbits `x` and `y` with cap classes `κ`
and `κ'` and every `Λ`, only finitely many classes of area less than `Λ` in the period group are the
class of a solution of the capping family with these orbits, for all neck lengths `L > 4` together.
The areas of the spherical classes may be dense in `ℝ`. -/
theorem finite_setOf_cappingClass_eq_and_area_lt (hσ : σ.IsSymplectic)
    (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r)))
    (hJ : IsCappingStructure hσ.isNondegenerate J Ja Jb Jr T₀)
    (hnd : ∀ r, ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H r t)) 0 1) (p 0))
    (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) (Λ : ℝ) :
    {A : SphericalPeriodGroup a ch | (∃ L, 4 < L ∧ ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1)
        (plumbedPerturbation (Pi.single inf (H one)) H one L) (J L) (fun _ ↦ x.val) y.val u),
      hu.cappingClass κ κ' = A) ∧ PeriodGroup.area _ _ A < Λ}.Finite := by
  choose B hB using fun r ↦ (hH r).exists_bound_of_continuous_uncurry one_ne_zero (hHs r).continuous
  -- By the energy identity a bound for the area is a bound for the energy.
  refine (finite_setOf_cappingClass_eq_and_setIntegral_floerEnergyDensity_le
    hσ.isNondegenerate hH hHs hJ hnd κ κ'
    (CappedOrbit.hamiltonianAction hσ ha (hHs zero) ⟨x, κ⟩ -
      CappedOrbit.hamiltonianAction hσ ha (hHs inf) ⟨y, κ'⟩ + Λ + (B one + ∑ r, B r))).subset ?_
  rintro _ ⟨⟨L, hL, u, hu, rfl⟩, hΛ⟩
  refine ⟨L, hL, u, hu, rfl, ?_⟩
  have h := hu.setIntegral_floerEnergyDensity_eq_action_sub_action_of_capping (T₀ := max T₀ 1) hL hσ
    ha hH hHs (hJ.contDiffOn hL) (hJ.tames hL)
    (fun s t x hs ↦ congrFun (hJ.apply_endChart_zero hL hs t) x) (Jinf := fun t ↦ Jr inf (-t))
    (fun s t x hs ↦ congrFun (hJ.apply_endChart_inf hL hs t) x) κ κ'
  have hC := σ.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_le
    (q := one) (by decide) hH (fun r ↦ (hHs r).of_le (by simp)) hB hL u
    (movingEndsDomain fun _ : Unit ↦ 0)
  rw [h]
  linarith [(abs_le.1 hC).1]

end TauCeti.SmoothTwoForm
